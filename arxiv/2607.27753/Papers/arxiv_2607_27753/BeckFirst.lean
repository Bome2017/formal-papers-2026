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

public import Papers.arxiv_2607_27753.BeckFirstZero

/-!
# First $n$-Color Beck-Type Identity (Combinatorial Proof)

Combinatorial proof of the first $n$-color Beck-type identity under standard Lean axioms,
formalizing Section 3 of Cristina Ballantine and Roberto Tauraso, *Franklin's identity for
$n$-color partitions and companion Beck-type identities* (`arXiv:2607.27753v1`):
$$(j + 1)|\mathcal{O}_{j+1,r}(m)| - j|\mathcal{O}_{j,r}(m)|
  = \frac{1}{r - 1} \left(
    \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
    - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda)
  \right)$$
for all $r \ge 2$ and $m, j \ge 0$, by splitting $\mathcal{O}_{j,r}(m)$ along the pure
$r$-divisible families $\mathcal{A}_{j,r}(s)$, applying `first_beck_identity_zero` on each fiber,
and double counting the exact and augmented fiber sets $\mathcal{O}^\beta_{j,r}(m)$,
$\mathcal{O}^{\hat{\beta}}_{j,r}(m)$, and $\mathcal{O}^{\beta^*}_{j+1,r}(m)$.

## Main declarations

- **Exact and augmented $\mathcal{A}_{j,r}(s)$-fiber families** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.divisibleExactFiberSet`,
    `Papers.arxiv_2607_27753.divisibleAugmentedSameSet`,
    `Papers.arxiv_2607_27753.divisibleAugmentedNextSet`: fiber sets
    $\mathcal{O}^\beta_{j,r}(m)$, $\mathcal{O}^{\hat{\beta}}_{j,r}(m)$, and
    $\mathcal{O}^{\beta^*}_{j+1,r}(m)$, with fiberwise cardinalities
    `card_divisibleExactFiberSet` and
    `card_divisibleAugmentedSameSet_add_divisibleAugmentedNextSet`.
- **Fiberwise double-counting identities and discrepancy check** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.sum_card_parts_divisible_sub_repeated_eq`,
    `Papers.arxiv_2607_27753.sum_card_divisibleAugmentedNextSet_eq`,
    `Papers.arxiv_2607_27753.sum_mul_card_divisibleExactFiberSet_eq`,
    `Papers.arxiv_2607_27753.sum_card_divisibleAugmentedSameSet_eq`,
    `Papers.arxiv_2607_27753.sum_divisibleAugmentedSame_sub_exactFiber_eq`,
    `Papers.arxiv_2607_27753.unrepaired_bjr3_bjr4_counterexample`.
- **First $n$-color Beck-type identity and benchmarks** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.first_beck_identity_int`,
    `Papers.arxiv_2607_27753.first_beck_identity`,
    `Papers.arxiv_2607_27753.first_beck_benchmark_evaluations`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 3, Theorem 3.1 and Equation (3) (lines 164--170):
  `Papers.arxiv_2607_27753.first_beck_identity_int`,
  `Papers.arxiv_2607_27753.first_beck_identity`,
  `Papers.arxiv_2607_27753.first_beck_benchmark_evaluations`.
- Section 3, Combinatorial proof, general $j \ge 0$ (lines 228--287):
  `Papers.arxiv_2607_27753.divisibleExactFiberSet`,
  `Papers.arxiv_2607_27753.divisibleAugmentedSameSet`,
  `Papers.arxiv_2607_27753.divisibleAugmentedNextSet`,
  `Papers.arxiv_2607_27753.card_divisibleExactFiberSet`,
  `Papers.arxiv_2607_27753.card_divisibleAugmentedSameSet_add_divisibleAugmentedNextSet`,
  `Papers.arxiv_2607_27753.sum_card_parts_divisible_sub_repeated_eq` (Equation (6)),
  `Papers.arxiv_2607_27753.sum_card_divisibleAugmentedNextSet_eq` (Equation (7)),
  `Papers.arxiv_2607_27753.sum_mul_card_divisibleExactFiberSet_eq` (repaired Equation (8)),
  `Papers.arxiv_2607_27753.sum_card_divisibleAugmentedSameSet_eq`,
  `Papers.arxiv_2607_27753.sum_divisibleAugmentedSame_sub_exactFiber_eq` (repaired Equation (9)),
  `Papers.arxiv_2607_27753.unrepaired_bjr3_bjr4_counterexample` (see `README.md` under
  `Formalization Notes`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

private lemma sum_toFinset_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset, s.count x = s.card := by
  have h := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq s)
  simpa only [Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton, mul_one] using h

private lemma sum_map_fst_le_of_le {s₁ s₂ : Multiset (ℕ × ℕ)} (hle : s₁ ≤ s₂) :
    (s₁.map Prod.fst).sum ≤ (s₂.map Prod.fst).sum := by
  obtain ⟨d, hd⟩ := Multiset.le_iff_exists_add.mp hle
  rw [hd, Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

private lemma toFinset_divisiblePartsMultiset {r m : ℕ} (Λ : ColoredPartition id m) :
    (divisiblePartsMultiset r Λ).toFinset =
      Λ.parts.toFinset.filter (IsBothDivisibleBy r) := by
  ext p
  simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_divisiblePartsMultiset]

private lemma card_toFinset_divisiblePartsMultiset {j r m : ℕ} {Λ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorDivisibleSet j r m) :
    (divisiblePartsMultiset r Λ).toFinset.card = j := by
  rw [toFinset_divisiblePartsMultiset, ← numDivisibleParts_def]
  exact mem_nColorDivisibleSet.mp hΛ

private def subColoredPartition {r m : ℕ} (Λ : ColoredPartition id m)
    (M : Multiset (ℕ × ℕ)) (hM : M ≤ divisiblePartsMultiset r Λ) :
    ColoredPartition id (M.map Prod.fst).sum where
  parts := M
  parts_pos hp :=
    Λ.parts_pos (Multiset.mem_of_le (hM.trans (divisiblePartsMultiset_le r Λ)) hp)
  parts_color hp :=
    Λ.parts_color (Multiset.mem_of_le (hM.trans (divisiblePartsMultiset_le r Λ)) hp)
  parts_sum := rfl

private lemma sum_fst_le_of_le_divisible {r m : ℕ} {Λ : ColoredPartition id m}
    {M : Multiset (ℕ × ℕ)} (hM : M ≤ divisiblePartsMultiset r Λ) :
    (M.map Prod.fst).sum ≤ m :=
  (sum_map_fst_le_of_le (hM.trans (divisiblePartsMultiset_le r Λ))).trans Λ.parts_sum.le

private lemma subColoredPartition_mem_pure {j r m : ℕ} {Λ : ColoredPartition id m}
    {M : Multiset (ℕ × ℕ)} (hM : M ≤ divisiblePartsMultiset r Λ)
    (hcard : M.toFinset.card = j) :
    subColoredPartition Λ M hM ∈ pureDivisibleSet j r (M.map Prod.fst).sum := by
  rw [mem_pureDivisibleSet]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · exact (mem_divisiblePartsMultiset.mp (Multiset.mem_of_le hM hp)).2
  · rw [numDistinctParts_def]; exact hcard

private lemma sigma_coloredPartition_ext {s₁ s₂ : ℕ} {β₁ : ColoredPartition id s₁}
    {β₂ : ColoredPartition id s₂} (hs : s₁ = s₂) (hp : β₁.parts = β₂.parts) :
    (⟨s₁, β₁⟩ : Σ s : ℕ, ColoredPartition id s) = ⟨s₂, β₂⟩ := by
  subst hs; exact congrArg (Sigma.mk _) (ColoredPartition.ext hp)

private lemma parts_eq_of_sigma_eq {s₁ s₂ : ℕ} {β₁ : ColoredPartition id s₁}
    {β₂ : ColoredPartition id s₂}
    (h : (⟨s₁, β₁⟩ : Σ s : ℕ, ColoredPartition id s) = ⟨s₂, β₂⟩) :
    β₁.parts = β₂.parts := by
  obtain ⟨hs, hβ⟩ := Sigma.ext_iff.mp h
  dsimp only at hs hβ; subst hs; exact congrArg ColoredPartition.parts (eq_of_heq hβ)

private lemma count_le_of_sub_toFinset_eq_singleton {α : Type*} [DecidableEq α]
    {A B : Multiset α} {q p : α} (hq : (A - B).toFinset = {q}) (hp : p ≠ q) :
    A.count p ≤ B.count p := by
  have h : p ∉ (A - B).toFinset := by rw [hq, Finset.mem_singleton]; exact hp
  rwa [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_sub,
    not_lt, Nat.le_zero, Nat.sub_eq_zero_iff_le] at h

/-! ### General $j \ge 0$ combinatorial proof via $\mathcal{A}_{j,r}(s)$ fiber sets -/

/-- Exact fiber set $\mathcal{O}^\beta_{j,r}(m)$ of partitions `Λ ∈ nColorDivisibleSet j r m`
whose $r$-divisible submultiset `divisiblePartsMultiset r Λ` equals `β.parts`. -/
noncomputable def divisibleExactFiberSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) : Finset (ColoredPartition id m) :=
  (nColorDivisibleSet j r m).filter fun Λ ↦ divisiblePartsMultiset r Λ = β.parts

/-- Definitional unfolding of `divisibleExactFiberSet`. -/
theorem divisibleExactFiberSet_def (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleExactFiberSet j r m β =
      (nColorDivisibleSet j r m).filter fun Λ ↦ divisiblePartsMultiset r Λ = β.parts := by rfl

@[simp, grind =] theorem mem_divisibleExactFiberSet {j r m s : ℕ}
    {β : ColoredPartition id s} {Λ : ColoredPartition id m} :
    Λ ∈ divisibleExactFiberSet j r m β ↔
      numDivisibleParts r Λ = j ∧ divisiblePartsMultiset r Λ = β.parts := by
  simp [divisibleExactFiberSet_def]

/-- `divisibleExactFiberSet j r m β` is a subset of `nColorDivisibleSet j r m`. -/
theorem divisibleExactFiberSet_subset (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleExactFiberSet j r m β ⊆ nColorDivisibleSet j r m :=
  Finset.filter_subset _ _

/-- Same-stratum augmented fiber set $\mathcal{O}^{\hat{\beta}}_{j,r}(m)$ of partitions
`Λ ∈ nColorDivisibleSet j r m` such that `β.parts ≤ divisiblePartsMultiset r Λ` and
`divisiblePartsMultiset r Λ - β.parts` has a single distinct colored part. -/
noncomputable def divisibleAugmentedSameSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) : Finset (ColoredPartition id m) :=
  (nColorDivisibleSet j r m).filter fun Λ ↦
    β.parts ≤ divisiblePartsMultiset r Λ ∧
      (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1

/-- Definitional unfolding of `divisibleAugmentedSameSet`. -/
theorem divisibleAugmentedSameSet_def (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleAugmentedSameSet j r m β =
      (nColorDivisibleSet j r m).filter fun Λ ↦
        β.parts ≤ divisiblePartsMultiset r Λ ∧
          (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1 := by rfl

@[simp, grind =] theorem mem_divisibleAugmentedSameSet {j r m s : ℕ}
    {β : ColoredPartition id s} {Λ : ColoredPartition id m} :
    Λ ∈ divisibleAugmentedSameSet j r m β ↔
      numDivisibleParts r Λ = j ∧ β.parts ≤ divisiblePartsMultiset r Λ ∧
        (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1 := by
  simp [divisibleAugmentedSameSet_def]

/-- `divisibleAugmentedSameSet j r m β` is a subset of `nColorDivisibleSet j r m`. -/
theorem divisibleAugmentedSameSet_subset (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleAugmentedSameSet j r m β ⊆ nColorDivisibleSet j r m :=
  Finset.filter_subset _ _

/-- Next-stratum augmented fiber set $\mathcal{O}^{\beta^*}_{j+1,r}(m)$ of partitions
`Λ ∈ nColorDivisibleSet (j + 1) r m` such that `β.parts ≤ divisiblePartsMultiset r Λ` and
`divisiblePartsMultiset r Λ - β.parts` has a single distinct colored part. -/
noncomputable def divisibleAugmentedNextSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) : Finset (ColoredPartition id m) :=
  (nColorDivisibleSet (j + 1) r m).filter fun Λ ↦
    β.parts ≤ divisiblePartsMultiset r Λ ∧
      (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1

/-- Definitional unfolding of `divisibleAugmentedNextSet`. -/
theorem divisibleAugmentedNextSet_def (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleAugmentedNextSet j r m β =
      (nColorDivisibleSet (j + 1) r m).filter fun Λ ↦
        β.parts ≤ divisiblePartsMultiset r Λ ∧
          (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1 := by rfl

@[simp, grind =] theorem mem_divisibleAugmentedNextSet {j r m s : ℕ}
    {β : ColoredPartition id s} {Λ : ColoredPartition id m} :
    Λ ∈ divisibleAugmentedNextSet j r m β ↔
      numDivisibleParts r Λ = j + 1 ∧ β.parts ≤ divisiblePartsMultiset r Λ ∧
        (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1 := by
  simp [divisibleAugmentedNextSet_def]

/-- `divisibleAugmentedNextSet j r m β` is a subset of `nColorDivisibleSet (j + 1) r m`. -/
theorem divisibleAugmentedNextSet_subset (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    divisibleAugmentedNextSet j r m β ⊆ nColorDivisibleSet (j + 1) r m :=
  Finset.filter_subset _ _

/-- The augmented fiber sets `divisibleAugmentedSameSet j r m β` and
`divisibleAugmentedNextSet j r m β` are disjoint. -/
theorem disjoint_divisibleAugmentedSameSet_divisibleAugmentedNextSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) :
    Disjoint (divisibleAugmentedSameSet j r m β) (divisibleAugmentedNextSet j r m β) := by
  rw [Finset.disjoint_left]; intro Λ h₁ h₂
  have h1 := (mem_divisibleAugmentedSameSet.mp h₁).1
  have h2 := (mem_divisibleAugmentedNextSet.mp h₂).1; omega

private def addBetaPartition {m s : ℕ} (hs : s ≤ m) (μ : ColoredPartition id (m - s))
    (β : ColoredPartition id s) : ColoredPartition id m where
  parts := μ.parts + β.parts
  parts_pos hp := (Multiset.mem_add.mp hp).elim μ.parts_pos β.parts_pos
  parts_color hp := (Multiset.mem_add.mp hp).elim μ.parts_color β.parts_color
  parts_sum := by
    rw [Multiset.map_add, Multiset.sum_add, μ.parts_sum, β.parts_sum]; exact Nat.sub_add_cancel hs

private def subBetaPartition {m s : ℕ} (Λ : ColoredPartition id m) (β : ColoredPartition id s)
    (hsub : β.parts ≤ Λ.parts) : ColoredPartition id (m - s) where
  parts := Λ.parts - β.parts
  parts_pos hp := Λ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
  parts_color hp := Λ.parts_color (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
  parts_sum := by
    have hsum := congrArg (fun a : Multiset (ℕ × ℕ) ↦ (a.map Prod.fst).sum)
      (Multiset.sub_add_cancel hsub)
    simp only [Multiset.map_add, Multiset.sum_add, β.parts_sum, Λ.parts_sum] at hsum; omega

private lemma divisiblePartsMultiset_addBeta {r m s : ℕ} (hs : s ≤ m)
    (μ : ColoredPartition id (m - s)) {β : ColoredPartition id s}
    (hβ : ∀ p ∈ β.parts, IsBothDivisibleBy r p) :
    divisiblePartsMultiset r (addBetaPartition hs μ β) =
      divisiblePartsMultiset r μ + β.parts := by
  rw [divisiblePartsMultiset_def]
  change (μ.parts + β.parts).filter (IsBothDivisibleBy r) = _
  rw [Multiset.filter_add, divisiblePartsMultiset_def, Multiset.filter_eq_self.mpr hβ]

private lemma divisiblePartsMultiset_subBeta {r m s : ℕ} {Λ : ColoredPartition id m}
    {β : ColoredPartition id s} (hsub : β.parts ≤ Λ.parts)
    (hβ : ∀ p ∈ β.parts, IsBothDivisibleBy r p) :
    divisiblePartsMultiset r (subBetaPartition Λ β hsub) =
      divisiblePartsMultiset r Λ - β.parts := by
  rw [divisiblePartsMultiset_def, Multiset.ext]; intro p
  change ((Λ.parts - β.parts).filter (IsBothDivisibleBy r)).count p = _
  rw [Multiset.count_filter, Multiset.count_sub, Multiset.count_sub, count_divisiblePartsMultiset]
  split_ifs with hp
  · rfl
  · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hp (hβ p hm)), Nat.zero_sub]

/-- For `s ≤ m` and `β ∈ pureDivisibleSet j r s`, the union map $\zeta_\beta(\mu) = \mu \cup \beta$
gives a bijection between $\mathcal{O}_{0,r}(m - s)$ and $\mathcal{O}^\beta_{j,r}(m)$, so
`|(divisibleExactFiberSet j r m β)| = |(nColorDivisibleSet 0 r (m - s))|`. -/
theorem card_divisibleExactFiberSet {j r m s : ℕ} (hs : s ≤ m) {β : ColoredPartition id s}
    (hβ : β ∈ pureDivisibleSet j r s) :
    (divisibleExactFiberSet j r m β).card = (nColorDivisibleSet 0 r (m - s)).card := by
  symm
  have hβp := mem_pureDivisibleSet.mp hβ
  refine Finset.card_bij (fun μ _ ↦ addBetaPartition hs μ β)
    (fun μ hμ ↦ by
      have hμ0 := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp hμ)
      have hdiv : divisiblePartsMultiset r (addBetaPartition hs μ β) = β.parts := by
        rw [divisiblePartsMultiset_addBeta hs μ hβp.1, divisiblePartsMultiset_def,
          Multiset.filter_eq_nil.mpr hμ0, zero_add]
      rw [mem_divisibleExactFiberSet]
      refine ⟨?_, hdiv⟩
      rw [numDivisibleParts_def, ← toFinset_divisiblePartsMultiset, hdiv,
        ← numDistinctParts_def, hβp.2])
    (fun μ₁ _ μ₂ _ heq ↦
      ColoredPartition.ext (add_right_cancel (congrArg ColoredPartition.parts heq)))
    (fun Λ hΛ ↦ by
      have hΛm := mem_divisibleExactFiberSet.mp hΛ
      have hsub : β.parts ≤ Λ.parts := hΛm.2 ▸ divisiblePartsMultiset_le r Λ
      let μ := subBetaPartition Λ β hsub
      have hμ0 : μ ∈ nColorDivisibleSet 0 r (m - s) := by
        rw [mem_nColorDivisibleSet, numDivisibleParts_eq_zero_iff]
        intro p hp hp_div
        have hmem := mem_divisiblePartsMultiset.mpr ⟨hp, hp_div⟩
        rw [divisiblePartsMultiset_subBeta hsub hβp.1, hΛm.2, tsub_self] at hmem
        exact Multiset.notMem_zero p hmem
      exact ⟨μ, hμ0, ColoredPartition.ext (Multiset.sub_add_cancel hsub)⟩)

/-- For `s ≤ m` and `β ∈ pureDivisibleSet j r s`, the union map $\zeta_\beta(\mu) = \mu \cup \beta$
gives a bijection between $\mathcal{O}_{1,r}(m - s)$ and
$\mathcal{O}^{\hat{\beta}}_{j,r}(m) \sqcup \mathcal{O}^{\beta^*}_{j+1,r}(m)$, so
`|(nColorDivisibleSet 1 r (m - s))| = |(divisibleAugmentedSameSet j r m β)| +
|(divisibleAugmentedNextSet j r m β)|`. -/
theorem card_divisibleAugmentedSameSet_add_divisibleAugmentedNextSet {j r m s : ℕ} (hs : s ≤ m)
    {β : ColoredPartition id s} (hβ : β ∈ pureDivisibleSet j r s) :
    (nColorDivisibleSet 1 r (m - s)).card =
      (divisibleAugmentedSameSet j r m β).card + (divisibleAugmentedNextSet j r m β).card := by
  rw [← Finset.card_union_of_disjoint
    (disjoint_divisibleAugmentedSameSet_divisibleAugmentedNextSet j r m β)]
  have hβp := mem_pureDivisibleSet.mp hβ
  refine Finset.card_bij (fun μ _ ↦ addBetaPartition hs μ β)
    (fun μ hμ ↦ by
      have hμ1 := card_toFinset_divisiblePartsMultiset hμ
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hμ1
      let Λ := addBetaPartition hs μ β
      have hdiv : divisiblePartsMultiset r Λ = divisiblePartsMultiset r μ + β.parts :=
        divisiblePartsMultiset_addBeta hs μ hβp.1
      have hsub_le : β.parts ≤ divisiblePartsMultiset r Λ := hdiv ▸ le_add_left le_rfl
      have hsub_card : (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1 := by
        rw [hdiv, Multiset.add_sub_cancel_right]; exact hμ1
      have hnum : numDivisibleParts r Λ = (insert b β.parts.toFinset).card := by
        rw [numDivisibleParts_def, ← toFinset_divisiblePartsMultiset, hdiv,
          Multiset.toFinset_add, hb_eq, Finset.singleton_union]
      rw [Finset.mem_union, mem_divisibleAugmentedSameSet, mem_divisibleAugmentedNextSet]
      by_cases hb : b ∈ β.parts.toFinset
      · left; rw [hnum, Finset.insert_eq_of_mem hb, ← numDistinctParts_def, hβp.2]
        exact ⟨rfl, hsub_le, hsub_card⟩
      · right; rw [hnum, Finset.card_insert_of_notMem hb, ← numDistinctParts_def, hβp.2]
        exact ⟨rfl, hsub_le, hsub_card⟩)
    (fun μ₁ _ μ₂ _ heq ↦
      ColoredPartition.ext (add_right_cancel (congrArg ColoredPartition.parts heq)))
    (fun Λ hΛ ↦ by
      rw [Finset.mem_union, mem_divisibleAugmentedSameSet, mem_divisibleAugmentedNextSet] at hΛ
      have hsub_div := hΛ.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
      have hcard1 := hΛ.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
      have hsub_parts := hsub_div.trans (divisiblePartsMultiset_le r Λ)
      let μ := subBetaPartition Λ β hsub_parts
      have hμ1 : μ ∈ nColorDivisibleSet 1 r (m - s) := by
        rw [mem_nColorDivisibleSet, numDivisibleParts_def, ← toFinset_divisiblePartsMultiset,
          divisiblePartsMultiset_subBeta hsub_parts hβp.1]
        exact hcard1
      exact ⟨μ, hμ1, ColoredPartition.ext (Multiset.sub_add_cancel hsub_parts)⟩)

/-- Fiberwise expansion of the part-count difference across $\mathcal{O}_{j,r}(m)$ and
$\mathcal{D}_{j,r}(m)$ for `2 ≤ r` and `m, j ≥ 0`:
$$\sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda)
  = (r - 1) \sum_{s=0}^m \sum_{\beta \in \mathcal{A}_{j,r}(s)}
    \Bigl(|\mathcal{O}^{\hat{\beta}}_{j,r}(m)| + |\mathcal{O}^{\beta^*}_{j+1,r}(m)|
      - \ell(\beta)|\mathcal{O}^\beta_{j,r}(m)|\Bigr).$$ -/
theorem sum_card_parts_divisible_sub_repeated_eq {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
      ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) =
      ((r : ℤ) - 1) * ∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        (((divisibleAugmentedSameSet j r m β).card : ℤ) +
          ((divisibleAugmentedNextSet j r m β).card : ℤ) -
          (β.parts.card : ℤ) * ((divisibleExactFiberSet j r m β).card : ℤ)) := by
  have h1 :
      (∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
        ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) =
      ∑ Λ : nColorDivisibleSet j r m,
        ((Λ.1.parts.card : ℤ) - ((nColorFranklinEquiv hr j m Λ).1.parts.card : ℤ)) := by
    rw [← Finset.sum_coe_sort (nColorDivisibleSet j r m),
      ← Finset.sum_coe_sort (nColorRepeatedSet j r m),
      ← Equiv.sum_comp (nColorFranklinEquiv hr j m) (fun μ ↦ (μ.1.parts.card : ℤ)),
      ← Finset.sum_sub_distrib]
  rw [h1]
  have h2 :
      (∑ Λ : nColorDivisibleSet j r m,
        ((Λ.1.parts.card : ℤ) - ((nColorFranklinEquiv hr j m Λ).1.parts.card : ℤ))) =
      ∑ x : Σ s : Fin (m + 1), pureDivisibleSet j r s.val × nColorDivisibleSet 0 r (m - s.val),
        (((x.2.2.1.parts.card : ℤ) -
          ((nColorFranklinZeroEquiv hr (m - x.1.val) x.2.2).1.parts.card : ℤ)) -
          ((r : ℤ) - 1) * (x.2.1.1.parts.card : ℤ)) := by
    rw [← Equiv.sum_comp (nColorDivisibleSplitEquiv j r m)]
    exact Finset.sum_congr rfl fun Λ _ ↦ sub_card_parts_nColorFranklinEquiv_eq hr Λ
  rw [h2, Fintype.sum_sigma]
  have hfin :
      (∑ s : Fin (m + 1),
        ∑ p : pureDivisibleSet j r s.val × nColorDivisibleSet 0 r (m - s.val),
          (((p.2.1.parts.card : ℤ) -
            ((nColorFranklinZeroEquiv hr (m - s.val) p.2).1.parts.card : ℤ)) -
            ((r : ℤ) - 1) * (p.1.1.parts.card : ℤ))) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ p : pureDivisibleSet j r s × nColorDivisibleSet 0 r (m - s),
          (((p.2.1.parts.card : ℤ) -
            ((nColorFranklinZeroEquiv hr (m - s) p.2).1.parts.card : ℤ)) -
            ((r : ℤ) - 1) * (p.1.1.parts.card : ℤ)) :=
    Fin.sum_univ_eq_sum_range (fun s ↦
      ∑ p : pureDivisibleSet j r s × nColorDivisibleSet 0 r (m - s),
        (((p.2.1.parts.card : ℤ) -
          ((nColorFranklinZeroEquiv hr (m - s) p.2).1.parts.card : ℤ)) -
          ((r : ℤ) - 1) * (p.1.1.parts.card : ℤ))) (m + 1)
  rw [hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Fintype.sum_prod_type, Finset.sum_coe_sort (pureDivisibleSet j r s) (fun β ↦
    ∑ α : nColorDivisibleSet 0 r (m - s),
      (((α.1.parts.card : ℤ) -
        ((nColorFranklinZeroEquiv hr (m - s) α).1.parts.card : ℤ)) -
        ((r : ℤ) - 1) * (β.parts.card : ℤ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hsub0 :
      (∑ α : nColorDivisibleSet 0 r (m - s),
        (((α.1.parts.card : ℤ) -
          ((nColorFranklinZeroEquiv hr (m - s) α).1.parts.card : ℤ)) -
          ((r : ℤ) - 1) * (β.parts.card : ℤ))) =
      ((∑ α : nColorDivisibleSet 0 r (m - s), (α.1.parts.card : ℤ)) -
        ∑ α : nColorDivisibleSet 0 r (m - s),
          ((nColorFranklinZeroEquiv hr (m - s) α).1.parts.card : ℤ)) -
        ∑ _α : nColorDivisibleSet 0 r (m - s), ((r : ℤ) - 1) * (β.parts.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hsub0, Equiv.sum_comp (nColorFranklinZeroEquiv hr (m - s)) (fun μ ↦ (μ.1.parts.card : ℤ)),
    Finset.sum_coe_sort (nColorDivisibleSet 0 r (m - s)) (fun α ↦ (α.parts.card : ℤ)),
    Finset.sum_coe_sort (nColorRepeatedSet 0 r (m - s)) (fun μ ↦ (μ.parts.card : ℤ)),
    ← first_beck_identity_zero hr (m - s), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul,
    card_divisibleExactFiberSet hs_le hβ,
    card_divisibleAugmentedSameSet_add_divisibleAugmentedNextSet hs_le hβ]
  push_cast; ring

private lemma sum_swap_pureDivisible {α : Type*} (j r m : ℕ) (S : Finset α)
    (f : ∀ {s : ℕ}, ColoredPartition id s → α → ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s, ∑ x ∈ S, f β x) =
      ∑ x ∈ S, ∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s, f β x := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap_pureDivisible_filter_card (j r m : ℕ)
    (S : Finset (ColoredPartition id m))
    (P : ∀ {s : ℕ}, ColoredPartition id s → ColoredPartition id m → Prop)
    [∀ s (β : ColoredPartition id s) (Λ : ColoredPartition id m), Decidable (P β Λ)] :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
      (S.filter fun Λ ↦ P β Λ).card) =
      ∑ Λ ∈ S, ((Finset.range (m + 1)).sigma fun s ↦
        (pureDivisibleSet j r s).filter fun β ↦ P β Λ).card := by
  simp_rw [Finset.card_filter]; rw [sum_swap_pureDivisible]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [Finset.card_sigma]
  exact Finset.sum_congr rfl fun s _ ↦ (Finset.card_filter _ _).symm

private lemma toFinset_sub_filter_ne {α : Type*} [DecidableEq α] (s : Multiset α) {q : α}
    (hq : q ∈ s) : (s - s.filter (· ≠ q)).toFinset = {q} := by
  ext p; simp only [Multiset.mem_toFinset, Finset.mem_singleton, ← Multiset.count_pos,
    Multiset.count_sub, Multiset.count_filter]
  by_cases hp : p = q
  · subst hp; have hcnt := Multiset.count_pos.mpr hq; simp [hcnt]
  · simp [hp]

/-- Double counting `divisibleAugmentedNextSet j r m β` across `0 ≤ s ≤ m` and
`β ∈ pureDivisibleSet j r s` yields `(j + 1) * |(nColorDivisibleSet (j + 1) r m)|`. -/
theorem sum_card_divisibleAugmentedNextSet_eq {r : ℕ} (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
      (divisibleAugmentedNextSet j r m β).card) =
      (j + 1) * (nColorDivisibleSet (j + 1) r m).card := by
  classical
  simp_rw [divisibleAugmentedNextSet_def]
  rw [sum_swap_pureDivisible_filter_card]
  have hsum :
      (∑ Λ ∈ nColorDivisibleSet (j + 1) r m,
        ((Finset.range (m + 1)).sigma fun s ↦ (pureDivisibleSet j r s).filter fun β ↦
          β.parts ≤ divisiblePartsMultiset r Λ ∧
            (divisiblePartsMultiset r Λ - β.parts).toFinset.card = 1).card) =
      ∑ _Λ ∈ nColorDivisibleSet (j + 1) r m, (j + 1) := by
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    let D := (divisiblePartsMultiset r Λ).toFinset
    have hD_card : D.card = j + 1 := card_toFinset_divisiblePartsMultiset hΛ
    rw [← hD_card]; symm
    refine Finset.card_bij
      (fun q _ ↦
        ⟨((divisiblePartsMultiset r Λ).filter (· ≠ q) |>.map Prod.fst).sum,
          subColoredPartition Λ ((divisiblePartsMultiset r Λ).filter (· ≠ q))
            (Multiset.filter_le _ _)⟩)
      (fun q hq ↦ by
        let M := (divisiblePartsMultiset r Λ).filter (· ≠ q)
        have hM_le : M ≤ divisiblePartsMultiset r Λ := Multiset.filter_le _ _
        have htoFin : M.toFinset = D.erase q := by
          ext p; simp [D, M, Multiset.mem_toFinset, Finset.mem_erase, and_comm]
        have hM_card : M.toFinset.card = j := by
          rw [htoFin, Finset.card_erase_of_mem hq, hD_card, Nat.add_sub_cancel]
        have hsub_eq : divisiblePartsMultiset r Λ - M =
            Multiset.replicate ((divisiblePartsMultiset r Λ).count q) q := by
          rw [Multiset.ext]; intro p
          rw [Multiset.count_sub, Multiset.count_filter, Multiset.count_replicate]
          by_cases hp : p = q
          · subst hp; simp
          · have hp' : q ≠ p := fun h ↦ hp h.symm; simp [hp, hp']
        have hcnt_pos : (divisiblePartsMultiset r Λ).count q ≠ 0 :=
          (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
        have hcard1 : (divisiblePartsMultiset r Λ - M).toFinset.card = 1 := by
          rw [hsub_eq, Multiset.toFinset_replicate, ite_eq_right hcnt_pos, Finset.card_singleton]
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
        exact ⟨Nat.lt_succ_of_le (sum_fst_le_of_le_divisible hM_le),
          subColoredPartition_mem_pure hM_le hM_card, hM_le, hcard1⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have hparts := parts_eq_of_sigma_eq heq
        dsimp only [subColoredPartition] at hparts
        have h1 :=
          toFinset_sub_filter_ne (divisiblePartsMultiset r Λ) (Multiset.mem_toFinset.mp hq₁)
        have h2 :=
          toFinset_sub_filter_ne (divisiblePartsMultiset r Λ) (Multiset.mem_toFinset.mp hq₂)
        rw [hparts, h2] at h1
        exact Finset.singleton_inj.mp h1.symm)
      (fun x hx ↦ by
        rcases x with ⟨s, β⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
        obtain ⟨_, hβ_mem, hle_div, hcard1⟩ := hx
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
        have hq_sub : q ∈ divisiblePartsMultiset r Λ - β.parts := by
          rw [← Multiset.mem_toFinset, hq_eq]; exact Finset.mem_singleton_self q
        have hq_D : q ∈ D :=
          Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq_sub)
        have hq_not_β : q ∉ β.parts := by
          intro hq_mem
          have hsub_fin : D ⊆ β.parts.toFinset := fun p hp ↦ Multiset.mem_toFinset.mpr (by
            by_cases hpq : p = q
            · exact hpq ▸ hq_mem
            · exact Multiset.count_pos.mp (lt_of_lt_of_le
                (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
                (count_le_of_sub_toFinset_eq_singleton hq_eq hpq)))
          have hle_card := Finset.card_le_card hsub_fin
          rw [hD_card, ← numDistinctParts_def, (mem_pureDivisibleSet.mp hβ_mem).2] at hle_card
          omega
        have hparts_eq : β.parts = (divisiblePartsMultiset r Λ).filter (· ≠ q) := by
          rw [Multiset.ext]; intro p; rw [Multiset.count_filter]
          split_ifs with hp
          · exact le_antisymm ((Multiset.le_iff_count.mp hle_div) p)
              (count_le_of_sub_toFinset_eq_singleton hq_eq hp)
          · rw [not_not] at hp; subst hp; exact Multiset.count_eq_zero.mpr hq_not_β
        have hs_eq : ((divisiblePartsMultiset r Λ).filter (· ≠ q) |>.map Prod.fst).sum = s := by
          rw [← hparts_eq, β.parts_sum]
        exact ⟨q, hq_D, sigma_coloredPartition_ext hs_eq hparts_eq.symm⟩)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double counting `β.parts.card` over `β ∈ pureDivisibleSet j r s` and exact fibers
`divisibleExactFiberSet j r m β` yields the sum of `(divisiblePartsMultiset r Λ).card` across
`Λ ∈ nColorDivisibleSet j r m`. -/
theorem sum_mul_card_divisibleExactFiberSet_eq {r : ℕ} (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
      β.parts.card * (divisibleExactFiberSet j r m β).card) =
      ∑ Λ ∈ nColorDivisibleSet j r m, (divisiblePartsMultiset r Λ).card := by
  have h1 :
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        β.parts.card * (divisibleExactFiberSet j r m β).card) =
      ∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        ∑ Λ ∈ nColorDivisibleSet j r m,
          if divisiblePartsMultiset r Λ = β.parts then
            (divisiblePartsMultiset r Λ).card else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [divisibleExactFiberSet_def, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    split_ifs with h <;> simp [h]
  rw [h1, sum_swap_pureDivisible]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hD_card := card_toFinset_divisiblePartsMultiset hΛ
  set s₀ := ((divisiblePartsMultiset r Λ).map Prod.fst).sum
  let β₀ := subColoredPartition Λ (divisiblePartsMultiset r Λ) le_rfl
  have hβ₀_parts : β₀.parts = divisiblePartsMultiset r Λ := rfl
  have hs₀ : s₀ ≤ m := sum_fst_le_of_le_divisible le_rfl
  have hβ₀_mem : β₀ ∈ pureDivisibleSet j r s₀ := subColoredPartition_mem_pure le_rfl hD_card
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single β₀]
    · rw [ite_eq_left hβ₀_parts.symm]
    · intro β _ hne; exact ite_eq_right fun heq ↦ hne (ColoredPartition.ext heq.symm)
    · intro hnot; exact absurd hβ₀_mem hnot
  · intro s _ hs_ne; refine Finset.sum_eq_zero fun β _ ↦ ?_
    exact ite_eq_right fun heq ↦ hs_ne (by rw [← β.parts_sum, ← heq])
  · intro hs_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs₀)) hs_not

/-- Total cardinality of the same-stratum augmented fiber sets across `0 ≤ s ≤ m` and
`β ∈ pureDivisibleSet j r s`:
$$\sum_{s=0}^m \sum_{\beta \in \mathcal{A}_{j,r}(s)}
    |\mathcal{O}^{\hat{\beta}}_{j,r}(m)|
  = \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bigl(\ell(\lambda^{r\mid}) - j\bigr).$$ -/
theorem sum_card_divisibleAugmentedSameSet_eq {r : ℕ} (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
      (divisibleAugmentedSameSet j r m β).card) =
      ∑ Λ ∈ nColorDivisibleSet j r m, ((divisiblePartsMultiset r Λ).card - j) := by
  classical
  simp_rw [divisibleAugmentedSameSet_def]
  rw [sum_swap_pureDivisible_filter_card]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  let Dmult := divisiblePartsMultiset r Λ
  let D := Dmult.toFinset
  have hD_card : D.card = j := card_toFinset_divisiblePartsMultiset hΛ
  let T : Finset ((_ : ℕ × ℕ) × ℕ) := D.sigma fun q ↦ Finset.Icc 1 (Dmult.count q - 1)
  have hT_card : T.card = Dmult.card - j := by
    have hadd : T.card + j = Dmult.card := by
      rw [Finset.card_sigma, ← hD_card]
      calc (∑ q ∈ D, (Finset.Icc 1 (Dmult.count q - 1)).card) + D.card
          = ∑ q ∈ D, ((Dmult.count q - 1) + 1) := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun q _ ↦ by rw [Nat.card_Icc, Nat.add_sub_cancel]
        _ = ∑ q ∈ D, Dmult.count q := Finset.sum_congr rfl fun q hq ↦ by
              have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq); omega
        _ = Dmult.card := sum_toFinset_count_eq_card Dmult
    exact (Nat.sub_eq_of_eq_add hadd.symm).symm
  have hsub_rep : ∀ q ∈ D, ∀ u ∈ Finset.Icc 1 (Dmult.count q - 1),
      Dmult - (Dmult - Multiset.replicate u q) = Multiset.replicate u q := by
    intro q hq u hu; rw [Finset.mem_Icc] at hu
    have hcnt := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
    rw [Multiset.ext]; intro p
    rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_replicate]
    split_ifs with hp
    · subst hp; have := hu.2; omega
    · simp
  rw [← hT_card]; symm
  refine Finset.card_bij
    (fun x _ ↦
      ⟨((Dmult - Multiset.replicate x.2 x.1).map Prod.fst).sum,
        subColoredPartition Λ (Dmult - Multiset.replicate x.2 x.1) (Multiset.sub_le_self _ _)⟩)
    (fun x hx ↦ by
      rw [Finset.mem_sigma, Finset.mem_Icc] at hx
      obtain ⟨hxD, hx1, hx_le⟩ := hx
      have hcnt_pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hxD)
      let M := Dmult - Multiset.replicate x.2 x.1
      have hM_le : M ≤ Dmult := Multiset.sub_le_self _ _
      have htoFin : M.toFinset = D := by
        ext p; simp only [Multiset.mem_toFinset, D, ← Multiset.count_pos, M, Multiset.count_sub,
          Multiset.count_replicate]
        by_cases hp : x.1 = p
        · subst hp; simp only [ite_true]; omega
        · simp only [hp, ite_false, Nat.sub_zero]
      have hM_card : M.toFinset.card = j := by rw [htoFin, hD_card]
      have hsub_eq := hsub_rep x.1 hxD x.2 (Finset.mem_Icc.mpr ⟨hx1, hx_le⟩)
      have hcard1 : (Dmult - M).toFinset.card = 1 := by
        rw [hsub_eq, Multiset.toFinset_replicate, ite_eq_right (by omega), Finset.card_singleton]
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      exact ⟨Nat.lt_succ_of_le (sum_fst_le_of_le_divisible hM_le),
        subColoredPartition_mem_pure hM_le hM_card, hM_le, hcard1⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      rw [Finset.mem_sigma] at hx₁ hx₂
      have hparts := parts_eq_of_sigma_eq heq
      dsimp only [subColoredPartition] at hparts
      have hmult : Multiset.replicate x₁.2 x₁.1 = Multiset.replicate x₂.2 x₂.1 := by
        rw [← hsub_rep x₁.1 hx₁.1 x₁.2 hx₁.2, hparts, hsub_rep x₂.1 hx₂.1 x₂.2 hx₂.2]
      have hu : x₁.2 = x₂.2 := by simpa using congrArg Multiset.card hmult
      have hto : (Multiset.replicate x₁.2 x₁.1).toFinset =
          (Multiset.replicate x₂.2 x₂.1).toFinset := congrArg Multiset.toFinset hmult
      have hx1_1 := (Finset.mem_Icc.mp hx₁.2).1
      have hx2_1 := (Finset.mem_Icc.mp hx₂.2).1
      rw [Multiset.toFinset_replicate, Multiset.toFinset_replicate,
        ite_eq_right (by omega), ite_eq_right (by omega)] at hto
      have hq := Finset.singleton_inj.mp hto
      rcases x₁ with ⟨q₁, u₁⟩; rcases x₂ with ⟨q₂, u₂⟩
      dsimp only at hq hu; subst hq hu; rfl)
    (fun y hy ↦ by
      rcases y with ⟨s, β⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy
      obtain ⟨_, hβ_mem, hle_div, hcard1⟩ := hy
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
      have hq_sub : q ∈ Dmult - β.parts := by
        rw [← Multiset.mem_toFinset, hq_eq]; exact Finset.mem_singleton_self q
      have hq_D : q ∈ D :=
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq_sub)
      let u := (Dmult - β.parts).count q
      have hu_pos : 1 ≤ u := Multiset.count_pos.mpr hq_sub
      have hfin_sub : β.parts.toFinset ⊆ D := fun p hp ↦
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle_div (Multiset.mem_toFinset.mp hp))
      have hfin_eq : β.parts.toFinset = D := Finset.eq_of_subset_of_card_le hfin_sub (by
        rw [hD_card, ← numDistinctParts_def, (mem_pureDivisibleSet.mp hβ_mem).2])
      have hq_β : 1 ≤ β.parts.count q :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hfin_eq.symm ▸ hq_D))
      have hq_le_cnt := Multiset.le_iff_count.mp hle_div q
      have hu_eq : u = Dmult.count q - β.parts.count q := Multiset.count_sub q _ _
      have hu_le : u ≤ Dmult.count q - 1 := by omega
      have hparts_eq : β.parts = Dmult - Multiset.replicate u q := by
        rw [Multiset.ext]; intro p; rw [Multiset.count_sub, Multiset.count_replicate]
        by_cases hp : q = p
        · subst hp; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hp, Nat.sub_zero]
          exact le_antisymm (Multiset.le_iff_count.mp hle_div p)
            (count_le_of_sub_toFinset_eq_singleton hq_eq (fun h ↦ hp h.symm))
      have hs_eq : ((Dmult - Multiset.replicate u q).map Prod.fst).sum = s := by
        rw [← hparts_eq, β.parts_sum]
      exact ⟨⟨q, u⟩, Finset.mem_sigma.mpr ⟨hq_D, Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩⟩,
        sigma_coloredPartition_ext hs_eq hparts_eq.symm⟩)

/-- Difference between the total same-stratum augmented fiber cardinality and the
part-count-weighted exact fiber cardinality across `0 ≤ s ≤ m` and `β ∈ pureDivisibleSet j r s`:
$$\sum_{s=0}^m \sum_{\beta \in \mathcal{A}_{j,r}(s)}
    \Bigl(|\mathcal{O}^{\hat{\beta}}_{j,r}(m)| - \ell(\beta)|\mathcal{O}^\beta_{j,r}(m)|\Bigr)
  = -j |\mathcal{O}_{j,r}(m)|.$$ -/
theorem sum_divisibleAugmentedSame_sub_exactFiber_eq {r : ℕ} (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
      (((divisibleAugmentedSameSet j r m β).card : ℤ) -
        (β.parts.card : ℤ) * ((divisibleExactFiberSet j r m β).card : ℤ))) =
      -(j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) := by
  simp_rw [Finset.sum_sub_distrib]
  have h1 := congrArg (Nat.cast (R := ℤ)) (sum_card_divisibleAugmentedSameSet_eq (r := r) j m)
  have h2 := congrArg (Nat.cast (R := ℤ)) (sum_mul_card_divisibleExactFiberSet_eq (r := r) j m)
  push_cast at h1 h2; rw [h1, h2, ← Finset.sum_sub_distrib]
  calc
    (∑ Λ ∈ nColorDivisibleSet j r m,
      ((((divisiblePartsMultiset r Λ).card - j : ℕ) : ℤ) -
        ((divisiblePartsMultiset r Λ).card : ℤ)))
      = ∑ Λ ∈ nColorDivisibleSet j r m, -(j : ℤ) := by
          refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
          have hle : j ≤ (divisiblePartsMultiset r Λ).card := by
            rw [← card_toFinset_divisiblePartsMultiset hΛ]; exact Multiset.toFinset_card_le _
          rw [Nat.cast_sub hle]; ring
    _ = -(j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Separation of exact vs. fiber-cardinality-weighted reindexing at `(r, j, m) = (2, 1, 4)` -/

private def cp2_20 : ColoredPartition id 2 :=
  ⟨{(2, 0)}, by decide, by decide, by decide⟩
private def cp2_21 : ColoredPartition id 2 :=
  ⟨{(2, 1)}, by decide, by decide, by decide⟩
private def cp2_11 : ColoredPartition id 2 :=
  ⟨{(1, 0), (1, 0)}, by decide, by decide, by decide⟩

private lemma univ_coloredPartition_two :
    (Finset.univ : Finset (ColoredPartition id 2)) = {cp2_20, cp2_21, cp2_11} := by
  let S : Finset (ColoredPartition id 2) := {cp2_20, cp2_21, cp2_11}
  have hcard : S.card = 3 := by decide
  symm; refine Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ?_
  rw [Finset.card_univ, nColorPartition_initial_counts.2.2.1, hcard]

private def cp4_40 : ColoredPartition id 4 := ⟨{(4, 0)}, by decide, by decide, by decide⟩
private def cp4_41 : ColoredPartition id 4 := ⟨{(4, 1)}, by decide, by decide, by decide⟩
private def cp4_42 : ColoredPartition id 4 := ⟨{(4, 2)}, by decide, by decide, by decide⟩
private def cp4_43 : ColoredPartition id 4 := ⟨{(4, 3)}, by decide, by decide, by decide⟩
private def cp4_301 : ColoredPartition id 4 := ⟨{(3, 0), (1, 0)}, by decide, by decide, by decide⟩
private def cp4_311 : ColoredPartition id 4 := ⟨{(3, 1), (1, 0)}, by decide, by decide, by decide⟩
private def cp4_321 : ColoredPartition id 4 := ⟨{(3, 2), (1, 0)}, by decide, by decide, by decide⟩
private def cp4_2020 : ColoredPartition id 4 := ⟨{(2, 0), (2, 0)}, by decide, by decide, by decide⟩
private def cp4_2120 : ColoredPartition id 4 := ⟨{(2, 1), (2, 0)}, by decide, by decide, by decide⟩
private def cp4_2121 : ColoredPartition id 4 := ⟨{(2, 1), (2, 1)}, by decide, by decide, by decide⟩
private def cp4_2011 : ColoredPartition id 4 :=
  ⟨{(2, 0), (1, 0), (1, 0)}, by decide, by decide, by decide⟩
private def cp4_2111 : ColoredPartition id 4 :=
  ⟨{(2, 1), (1, 0), (1, 0)}, by decide, by decide, by decide⟩
private def cp4_1111 : ColoredPartition id 4 :=
  ⟨{(1, 0), (1, 0), (1, 0), (1, 0)}, by decide, by decide, by decide⟩

private lemma univ_coloredPartition_four :
    (Finset.univ : Finset (ColoredPartition id 4)) =
      {cp4_40, cp4_41, cp4_42, cp4_43, cp4_301, cp4_311, cp4_321,
       cp4_2020, cp4_2120, cp4_2121, cp4_2011, cp4_2111, cp4_1111} := by
  let S : Finset (ColoredPartition id 4) :=
    {cp4_40, cp4_41, cp4_42, cp4_43, cp4_301, cp4_311, cp4_321,
     cp4_2020, cp4_2120, cp4_2121, cp4_2011, cp4_2111, cp4_1111}
  have hcard : S.card = 13 := by decide
  symm; refine Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ?_
  rw [Finset.card_univ, nColorPartition_initial_counts.2.2.2.2.1, hcard]

private lemma mem_pureDivisibleSet_two_one_iff {s : ℕ} (β : ColoredPartition id s) :
    ((∀ p ∈ β.parts, IsBothDivisibleBy 2 p) ∧ numDistinctParts β = 1) ↔
      ((∀ p ∈ β.parts, 2 ∣ p.1 ∧ 2 ∣ p.2 + 1) ∧ β.parts.toFinset.card = 1) := by
  simp [numDistinctParts_def]

private lemma pureDivisibleSet_one_two_le_four :
    pureDivisibleSet 1 2 0 = ∅ ∧ pureDivisibleSet 1 2 1 = ∅ ∧
      pureDivisibleSet 1 2 2 = {cp2_21} ∧ pureDivisibleSet 1 2 3 = ∅ ∧
      pureDivisibleSet 1 2 4 = {cp4_41, cp4_43, cp4_2121} := by
  have h0 : pureDivisibleSet 1 2 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro β hβ
    have h1 := (mem_pureDivisibleSet.mp hβ).2
    rw [β.eq_empty, numDistinctParts_empty] at h1; omega
  have h1 : pureDivisibleSet 1 2 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro β hβ
    have hc := (mem_pureDivisibleSet.mp hβ).2
    rw [numDistinctParts_def] at hc
    have hne : β.parts ≠ 0 := fun h ↦ by
      rw [h, Multiset.toFinset_zero, Finset.card_empty] at hc; omega
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := β.parts_pos hp; have hle := β.le_of_mem_parts hp
    have hd := (mem_pureDivisibleSet.mp hβ).1 p hp
    rw [isBothDivisibleBy_iff] at hd; omega
  have h2 : pureDivisibleSet 1 2 2 = {cp2_21} := by
    rw [pureDivisibleSet_def, univ_coloredPartition_two]
    simp_rw [mem_pureDivisibleSet_two_one_iff]; decide
  have h3 : pureDivisibleSet 1 2 3 = ∅ := by
    rw [pureDivisibleSet_def, ← nColorPartitions_three_enumeration.2]
    simp_rw [mem_pureDivisibleSet_two_one_iff]; decide
  have h4 : pureDivisibleSet 1 2 4 = {cp4_41, cp4_43, cp4_2121} := by
    rw [pureDivisibleSet_def, univ_coloredPartition_four]
    simp_rw [mem_pureDivisibleSet_two_one_iff]; decide
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma nColorDivisibleSet_one_two_four_eq :
    nColorDivisibleSet 1 2 4 = {cp4_41, cp4_43, cp4_2121, cp4_2120, cp4_2111} := by
  rw [nColorDivisibleSet_def, univ_coloredPartition_four]
  have hnum : ∀ Λ : ColoredPartition id 4, numDivisibleParts 2 Λ = 1 ↔
      (Λ.parts.toFinset.filter fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1).card = 1 :=
    fun Λ ↦ by rw [numDivisibleParts_def]; simp
  simp_rw [hnum]; decide

private lemma card_nColorDivisibleSet_zero_two_two : (nColorDivisibleSet 0 2 2).card = 2 := by
  have heq : nColorDivisibleSet 0 2 2 = {cp2_20, cp2_11} := by
    rw [nColorDivisibleSet_def, univ_coloredPartition_two]
    have hnum : ∀ Λ : ColoredPartition id 2, numDivisibleParts 2 Λ = 0 ↔
        (Λ.parts.toFinset.filter fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1).card = 0 :=
      fun Λ ↦ by rw [numDivisibleParts_def]; simp
    simp_rw [hnum]; decide
  rw [heq]; decide

/-- Concrete evaluation at `(r, j, m) = (2, 1, 4)` separating the exact-fiber-weighted sum (`6`)
from the sum over `Λ ∈ nColorDivisibleSet 1 2 4` weighted by the fiber cardinality
`|{η ∈ nColorDivisibleSet 1 2 4 | divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ}|` (`8`),
and separating the negative fiber-cardinality sum (`-7`) from
`-(1 : ℤ) * |(nColorDivisibleSet 1 2 4)| = -5`. -/
theorem unrepaired_bjr3_bjr4_counterexample :
    (∑ s ∈ Finset.range 5, ∑ β ∈ pureDivisibleSet 1 2 s,
        β.parts.card * (divisibleExactFiberSet 1 2 4 β).card) = 6 ∧
      (∑ Λ ∈ nColorDivisibleSet 1 2 4, (divisiblePartsMultiset 2 Λ).card *
        (Finset.univ.filter fun η : ColoredPartition id 4 ↦
          η ∈ nColorDivisibleSet 1 2 4 ∧
            divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card) = 8 ∧
      -(1 : ℤ) * (∑ Λ ∈ nColorDivisibleSet 1 2 4,
        ((Finset.univ.filter fun η : ColoredPartition id 4 ↦
          η ∈ nColorDivisibleSet 1 2 4 ∧
            divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card : ℤ)) = -7 ∧
      -(1 : ℤ) * ((nColorDivisibleSet 1 2 4).card : ℤ) = -5 := by
  have hps := pureDivisibleSet_one_two_le_four
  have h020 : (nColorDivisibleSet 0 2 0).card = 1 := by simp
  have h022 : (nColorDivisibleSet 0 2 2).card = 2 := card_nColorDivisibleSet_zero_two_two
  have hc22 : (divisibleExactFiberSet 1 2 4 cp2_21).card = 2 := by
    rw [card_divisibleExactFiberSet (by omega)
      (by rw [hps.2.2.1]; exact Finset.mem_singleton_self _), h022]
  have hc41 : (divisibleExactFiberSet 1 2 4 cp4_41).card = 1 := by
    rw [card_divisibleExactFiberSet (by omega) (by rw [hps.2.2.2.2]; simp), h020]
  have hc43 : (divisibleExactFiberSet 1 2 4 cp4_43).card = 1 := by
    rw [card_divisibleExactFiberSet (by omega) (by rw [hps.2.2.2.2]; simp), h020]
  have hc2121 : (divisibleExactFiberSet 1 2 4 cp4_2121).card = 1 := by
    rw [card_divisibleExactFiberSet (by omega) (by rw [hps.2.2.2.2]; simp), h020]
  have hpart1 :
      (∑ s ∈ Finset.range 5, ∑ β ∈ pureDivisibleSet 1 2 s,
        β.parts.card * (divisibleExactFiberSet 1 2 4 β).card) = 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2]
    simp only [Finset.sum_empty, add_zero, zero_add, Finset.sum_singleton]
    have hd1 : cp4_41 ∉ ({cp4_43, cp4_2121} : Finset (ColoredPartition id 4)) := by decide
    have hd2 : cp4_43 ∉ ({cp4_2121} : Finset (ColoredPartition id 4)) := by decide
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton,
      hc22, hc41, hc43, hc2121]
    decide
  have hfilt : ∀ Λ : ColoredPartition id 4,
      (Finset.univ.filter fun η : ColoredPartition id 4 ↦
        η ∈ nColorDivisibleSet 1 2 4 ∧
          divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ) =
      ({cp4_41, cp4_43, cp4_2121, cp4_2120, cp4_2111} : Finset (ColoredPartition id 4)).filter
        fun η ↦ η.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1) =
          Λ.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1) := by
    intro Λ; ext η
    rw [Finset.mem_filter, Finset.mem_filter, ← nColorDivisibleSet_one_two_four_eq]
    simp only [Finset.mem_univ, true_and, divisiblePartsMultiset_def, isBothDivisibleBy_iff]
  have hdiv_card : ∀ Λ : ColoredPartition id 4,
      (divisiblePartsMultiset 2 Λ).card =
        (Λ.parts.filter fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1).card := fun Λ ↦ by
    rw [divisiblePartsMultiset_def]
    simp only [isBothDivisibleBy_iff]
  have hpart2 :
      (∑ Λ ∈ nColorDivisibleSet 1 2 4, (divisiblePartsMultiset 2 Λ).card *
        (Finset.univ.filter fun η : ColoredPartition id 4 ↦
          η ∈ nColorDivisibleSet 1 2 4 ∧
            divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card) = 8 := by
    let S4 : Finset (ColoredPartition id 4) := {cp4_41, cp4_43, cp4_2121, cp4_2120, cp4_2111}
    have hcongr :
        (∑ Λ ∈ nColorDivisibleSet 1 2 4, (divisiblePartsMultiset 2 Λ).card *
          (Finset.univ.filter fun η : ColoredPartition id 4 ↦
            η ∈ nColorDivisibleSet 1 2 4 ∧
              divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card) =
        ∑ Λ ∈ nColorDivisibleSet 1 2 4,
          (Λ.parts.filter fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1).card *
            (S4.filter fun η ↦ η.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1) =
              Λ.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1)).card :=
      Finset.sum_congr rfl fun Λ _ ↦ by rw [hfilt Λ, hdiv_card Λ]
    rw [hcongr, nColorDivisibleSet_one_two_four_eq]; decide
  have hpart3 :
      -(1 : ℤ) * (∑ Λ ∈ nColorDivisibleSet 1 2 4,
        ((Finset.univ.filter fun η : ColoredPartition id 4 ↦
          η ∈ nColorDivisibleSet 1 2 4 ∧
            divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card : ℤ)) = -7 := by
    have hnat :
        (∑ Λ ∈ nColorDivisibleSet 1 2 4,
          (Finset.univ.filter fun η : ColoredPartition id 4 ↦
            η ∈ nColorDivisibleSet 1 2 4 ∧
              divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card) = 7 := by
      let S4 : Finset (ColoredPartition id 4) := {cp4_41, cp4_43, cp4_2121, cp4_2120, cp4_2111}
      have hcongr :
          (∑ Λ ∈ nColorDivisibleSet 1 2 4,
            (Finset.univ.filter fun η : ColoredPartition id 4 ↦
              η ∈ nColorDivisibleSet 1 2 4 ∧
                divisiblePartsMultiset 2 η = divisiblePartsMultiset 2 Λ).card) =
          ∑ Λ ∈ nColorDivisibleSet 1 2 4,
            (S4.filter fun η ↦ η.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1) =
              Λ.parts.filter (fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1)).card :=
        Finset.sum_congr rfl fun Λ _ ↦ by rw [hfilt Λ]
      rw [hcongr, nColorDivisibleSet_one_two_four_eq]; decide
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz; linarith
  have hpart4 : -(1 : ℤ) * ((nColorDivisibleSet 1 2 4).card : ℤ) = -5 := by
    have hS5 : (nColorDivisibleSet 1 2 4).card = 5 := by
      rw [nColorDivisibleSet_one_two_four_eq]; decide
    rw [hS5]; norm_num
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### First $n$-color Beck-type identity and intended-domain benchmarks -/

/-- **First $n$-color Beck-type identity (cleared-denominator integer form)**: for all `r ≥ 2` and
`m, j ≥ 0`,
$$(r - 1)\Bigl((j + 1)|\mathcal{O}_{j+1,r}(m)| - j|\mathcal{O}_{j,r}(m)|\Bigr)
  = \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda).$$ -/
theorem first_beck_identity_int {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    ((r : ℤ) - 1) *
      (((j : ℤ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℤ) -
        (j : ℤ) * ((nColorDivisibleSet j r m).card : ℤ)) =
      (∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℤ)) -
        ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℤ) := by
  rw [sum_card_parts_divisible_sub_repeated_eq hr m j]
  congr 1
  have hsplit :
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        (((divisibleAugmentedSameSet j r m β).card : ℤ) +
          ((divisibleAugmentedNextSet j r m β).card : ℤ) -
          (β.parts.card : ℤ) * ((divisibleExactFiberSet j r m β).card : ℤ))) =
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        ((divisibleAugmentedNextSet j r m β).card : ℤ)) +
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureDivisibleSet j r s,
        (((divisibleAugmentedSameSet j r m β).card : ℤ) -
          (β.parts.card : ℤ) * ((divisibleExactFiberSet j r m β).card : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have h5 := congrArg (Nat.cast (R := ℤ)) (sum_card_divisibleAugmentedNextSet_eq (r := r) j m)
  push_cast at h5; rw [hsplit, h5, sum_divisibleAugmentedSame_sub_exactFiber_eq]; ring

/-- **First $n$-color Beck-type identity (rational form)**: for all `r ≥ 2` and `m, j ≥ 0`,
$$(j + 1)|\mathcal{O}_{j+1,r}(m)| - j|\mathcal{O}_{j,r}(m)|
  = \frac{1}{r - 1}\Bigl(
      \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \ell(\lambda)
      - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \ell(\lambda)
    \Bigr).$$ -/
theorem first_beck_identity {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    ((j : ℚ) + 1) * ((nColorDivisibleSet (j + 1) r m).card : ℚ) -
      (j : ℚ) * ((nColorDivisibleSet j r m).card : ℚ) =
      1 / ((r : ℚ) - 1) *
        ((∑ Λ ∈ nColorDivisibleSet j r m, (Λ.parts.card : ℚ)) -
          ∑ Λ ∈ nColorRepeatedSet j r m, (Λ.parts.card : ℚ)) := by
  have hz := congrArg (Int.cast (R := ℚ)) (first_beck_identity_int hr m j)
  push_cast at hz
  have hr1 : (r : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  rw [← hz]; field_simp

/-- Intended-domain benchmark evaluations of `first_beck_identity` at positive (`r = 2, m = 4,
j = 0`, value `5`), negative (`r = 2, m = 2, j = 1`, value `-1`), and odd-modulus (`r = 3, m = 3,
j = 0`, value `1`) parameters. -/
theorem first_beck_benchmark_evaluations :
    ((0 : ℚ) + 1) * ((nColorDivisibleSet 1 2 4).card : ℚ) -
        (0 : ℚ) * ((nColorDivisibleSet 0 2 4).card : ℚ) = 5 ∧
      1 / ((2 : ℚ) - 1) *
        ((∑ Λ ∈ nColorDivisibleSet 0 2 4, (Λ.parts.card : ℚ)) -
          ∑ Λ ∈ nColorRepeatedSet 0 2 4, (Λ.parts.card : ℚ)) = 5 ∧
      ((1 : ℚ) + 1) * ((nColorDivisibleSet 2 2 2).card : ℚ) -
        (1 : ℚ) * ((nColorDivisibleSet 1 2 2).card : ℚ) = -1 ∧
      1 / ((2 : ℚ) - 1) *
        ((∑ Λ ∈ nColorDivisibleSet 1 2 2, (Λ.parts.card : ℚ)) -
          ∑ Λ ∈ nColorRepeatedSet 1 2 2, (Λ.parts.card : ℚ)) = -1 ∧
      ((0 : ℚ) + 1) * ((nColorDivisibleSet 1 3 3).card : ℚ) -
        (0 : ℚ) * ((nColorDivisibleSet 0 3 3).card : ℚ) = 1 ∧
      1 / ((3 : ℚ) - 1) *
        ((∑ Λ ∈ nColorDivisibleSet 0 3 3, (Λ.parts.card : ℚ)) -
          ∑ Λ ∈ nColorRepeatedSet 0 3 3, (Λ.parts.card : ℚ)) = 1 := by
  have hid240 := first_beck_identity (by omega : 2 ≤ 2) 4 0
  have hid221 := first_beck_identity (by omega : 2 ≤ 2) 2 1
  have hid330 := first_beck_identity (by omega : 2 ≤ 3) 3 0
  have h5 : (nColorDivisibleSet 1 2 4).card = 5 := by
    rw [nColorDivisibleSet_one_two_four_eq]; decide
  have hlhs240 : ((0 : ℚ) + 1) * ((nColorDivisibleSet 1 2 4).card : ℚ) -
      (0 : ℚ) * ((nColorDivisibleSet 0 2 4).card : ℚ) = 5 := by rw [h5]; norm_num
  have hnum2 : ∀ Λ : ColoredPartition id 2, numDivisibleParts 2 Λ =
      (Λ.parts.toFinset.filter fun p ↦ 2 ∣ p.1 ∧ 2 ∣ p.2 + 1).card :=
    fun Λ ↦ by rw [numDivisibleParts_def]; simp
  have hc222 : (nColorDivisibleSet 2 2 2).card = 0 := by
    rw [nColorDivisibleSet_def, univ_coloredPartition_two]; simp_rw [hnum2]; decide
  have hc122 : (nColorDivisibleSet 1 2 2).card = 1 := by
    rw [nColorDivisibleSet_def, univ_coloredPartition_two]; simp_rw [hnum2]; decide
  have hlhs221 : ((1 : ℚ) + 1) * ((nColorDivisibleSet 2 2 2).card : ℚ) -
      (1 : ℚ) * ((nColorDivisibleSet 1 2 2).card : ℚ) = -1 := by
    rw [hc222, hc122]; norm_num
  have hc133 := nColorFranklin_benchmark_counts.2.2.2.2.2.2.2.1
  have hlhs330 : ((0 : ℚ) + 1) * ((nColorDivisibleSet 1 3 3).card : ℚ) -
      (0 : ℚ) * ((nColorDivisibleSet 0 3 3).card : ℚ) = 1 := by rw [hc133]; norm_num
  exact ⟨hlhs240, hid240.symm.trans hlhs240, hlhs221, hid221.symm.trans hlhs221,
    hlhs330, hid330.symm.trans hlhs330⟩

end Papers.arxiv_2607_27753
