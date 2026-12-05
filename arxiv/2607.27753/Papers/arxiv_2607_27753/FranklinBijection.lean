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

public import Papers.arxiv_2607_27753.GlaisherBijection

/-!
# $n$-Color Franklin Bijection and Combinatorial Decomposition

Submultiset projections, pure $r$-divisible and $r$-multiple families, the part-scaling bijection
$\psi$, product-fiber splittings, and the full $n$-color Franklin bijection
$\varphi_j : \mathcal{O}_{j,r}(m) \simeq \mathcal{D}_{j,r}(m)$ proving
$|\mathcal{O}_{j,r}(m)| = |\mathcal{D}_{j,r}(m)|$ under standard Lean axioms, formalizing the
combinatorial proof of Cristina Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color
partitions and companion Beck-type identities* (`arXiv:2607.27753v1`).

## Main declarations

- **Submultiset projections** (`Papers.arxiv_2607_27753.ColoredPartition`):
  - `Papers.arxiv_2607_27753.ColoredPartition.divisiblePartsMultiset`,
    `Papers.arxiv_2607_27753.ColoredPartition.nonDivisiblePartsMultiset`: the $r$-divisible and
    $r$-nondivisible submultisets $\lambda^{r\mid}$ and $\lambda^{r\nmid}$.
  - `Papers.arxiv_2607_27753.ColoredPartition.repeatedMultipleMultiset`,
    `Papers.arxiv_2607_27753.ColoredPartition.ltRepeatedMultiset`: the $r$-multiple and
    $< r$-multiplicity submultisets $\mu^r$ and $\mu^{<r}$.
- **Pure families, scaling $\psi$, and product-fiber splittings** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.pureDivisibleSet`,
    `Papers.arxiv_2607_27753.pureRepeatedMultipleSet`: pure families $\mathcal{A}_{j,r}(s)$ and
    $\mathcal{B}_{j,r}(s)$.
  - `Papers.arxiv_2607_27753.pureDivisibleEquiv`: scaling equivalence
    $\psi : \mathcal{A}_{j,r}(s) \simeq \mathcal{B}_{j,r}(s)$ for $r \ge 1$.
  - `Papers.arxiv_2607_27753.nColorDivisibleSplitEquiv`,
    `Papers.arxiv_2607_27753.nColorRepeatedSplitEquiv`: fiber decompositions of
    $\mathcal{O}_{j,r}(m)$ and $\mathcal{D}_{j,r}(m)$.
- **Full Franklin bijection $\varphi_j$ and equinumerosity** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.nColorFranklinEquiv`: full bijection
    $\varphi_j : \mathcal{O}_{j,r}(m) \simeq \mathcal{D}_{j,r}(m)$ for $r \ge 2$, together with
    `sub_card_parts_nColorFranklinEquiv`, `sub_card_parts_nColorFranklinEquiv_eq`, and
    `numDistinctParts_nColorFranklinEquiv_symm`.
  - `Papers.arxiv_2607_27753.card_nColorDivisibleSet_eq_card_nColorRepeatedSet`: the $n$-color
    Franklin identity $|\mathcal{O}_{j,r}(m)| = |\mathcal{D}_{j,r}(m)|$ for $r \ge 2$.
  - `Papers.arxiv_2607_27753.nColorFranklin_benchmark_counts`: intended-domain benchmark checks
    at $(r, m) = (2, 4)$ and $(r, m) = (3, 3)$.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 2, Theorem 2.1 and Equation (2) (lines 110--114):
  `Papers.arxiv_2607_27753.card_nColorDivisibleSet_eq_card_nColorRepeatedSet`,
  `Papers.arxiv_2607_27753.nColorFranklin_benchmark_counts`.
- Section 2, Combinatorial proof, general $j \ge 1$ (lines 148--156):
  `Papers.arxiv_2607_27753.ColoredPartition.divisiblePartsMultiset`,
  `Papers.arxiv_2607_27753.ColoredPartition.nonDivisiblePartsMultiset`,
  `Papers.arxiv_2607_27753.ColoredPartition.repeatedMultipleMultiset`,
  `Papers.arxiv_2607_27753.ColoredPartition.ltRepeatedMultiset`,
  `Papers.arxiv_2607_27753.pureDivisibleSet`,
  `Papers.arxiv_2607_27753.pureRepeatedMultipleSet`,
  `Papers.arxiv_2607_27753.pureDivisibleEquiv`,
  `Papers.arxiv_2607_27753.nColorDivisibleSplitEquiv`,
  `Papers.arxiv_2607_27753.nColorRepeatedSplitEquiv`,
  `Papers.arxiv_2607_27753.nColorFranklinEquiv`.
- Section 3, Combinatorial proof primitives (lines 228--238):
  `Papers.arxiv_2607_27753.card_parts_pureDivisibleEquiv`,
  `Papers.arxiv_2607_27753.card_parts_nColorFranklinEquiv`,
  `Papers.arxiv_2607_27753.sub_card_parts_nColorFranklinEquiv`,
  `Papers.arxiv_2607_27753.sub_card_parts_nColorFranklinEquiv_eq`.
- Section 4, Combinatorial proof primitives (lines 422--436):
  `Papers.arxiv_2607_27753.numDistinctParts_pureDivisibleEquiv`,
  `Papers.arxiv_2607_27753.numDistinctParts_nColorFranklinEquiv_symm`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### Submultiset projections $\lambda^{r\mid}$, $\lambda^{r\nmid}$, $\mu^r$, $\mu^{<r}$ -/

namespace ColoredPartition

open Combinatorics.ColoredPartition

/-- The submultiset $\lambda^{r\mid}$ of parts of `Λ` whose size and 1-based subscript are both
divisible by `r`. -/
def divisiblePartsMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    Multiset (ℕ × ℕ) :=
  Λ.parts.filter (IsBothDivisibleBy r)

/-- Definitional unfolding of `divisiblePartsMultiset`. -/
theorem divisiblePartsMultiset_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    divisiblePartsMultiset r Λ = Λ.parts.filter (IsBothDivisibleBy r) := by rfl

@[simp] theorem count_divisiblePartsMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) :
    (divisiblePartsMultiset r Λ).count p =
      if IsBothDivisibleBy r p then Λ.parts.count p else 0 := by
  rw [divisiblePartsMultiset_def, Multiset.count_filter]

@[simp] theorem mem_divisiblePartsMultiset {r m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ} :
    p ∈ divisiblePartsMultiset r Λ ↔ p ∈ Λ.parts ∧ IsBothDivisibleBy r p := by
  rw [divisiblePartsMultiset_def, Multiset.mem_filter]

/-- `divisiblePartsMultiset r Λ` is a submultiset of `Λ.parts`. -/
theorem divisiblePartsMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    divisiblePartsMultiset r Λ ≤ Λ.parts := Multiset.filter_le _ _

/-- The submultiset $\lambda^{r\nmid}$ of parts of `Λ` not jointly divisible by `r`. -/
def nonDivisiblePartsMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    Multiset (ℕ × ℕ) :=
  Λ.parts.filter fun p ↦ ¬ IsBothDivisibleBy r p

/-- Definitional unfolding of `nonDivisiblePartsMultiset`. -/
theorem nonDivisiblePartsMultiset_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    nonDivisiblePartsMultiset r Λ = Λ.parts.filter fun p ↦ ¬ IsBothDivisibleBy r p := by rfl

@[simp] theorem count_nonDivisiblePartsMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) :
    (nonDivisiblePartsMultiset r Λ).count p =
      if IsBothDivisibleBy r p then 0 else Λ.parts.count p := by
  rw [nonDivisiblePartsMultiset_def, Multiset.count_filter]; split_ifs <;> rfl

@[simp] theorem mem_nonDivisiblePartsMultiset {r m : ℕ} {Λ : ColoredPartition id m}
    {p : ℕ × ℕ} :
    p ∈ nonDivisiblePartsMultiset r Λ ↔ p ∈ Λ.parts ∧ ¬ IsBothDivisibleBy r p := by
  rw [nonDivisiblePartsMultiset_def, Multiset.mem_filter]

/-- `nonDivisiblePartsMultiset r Λ` is a submultiset of `Λ.parts`. -/
theorem nonDivisiblePartsMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    nonDivisiblePartsMultiset r Λ ≤ Λ.parts := Multiset.filter_le _ _

/-- Splitting `Λ.parts` into its $r$-nondivisible and $r$-divisible submultisets. -/
theorem nonDivisiblePartsMultiset_add_divisiblePartsMultiset (r : ℕ) {m : ℕ}
    (Λ : ColoredPartition id m) :
    nonDivisiblePartsMultiset r Λ + divisiblePartsMultiset r Λ = Λ.parts := by
  rw [Multiset.ext]; intro p
  rw [Multiset.count_add, count_nonDivisiblePartsMultiset, count_divisiblePartsMultiset]
  split_ifs <;> omega

/-- Part-size sum decomposition for `nonDivisiblePartsMultiset` and `divisiblePartsMultiset`. -/
theorem sum_map_fst_nonDivisiblePartsMultiset_add_divisiblePartsMultiset (r : ℕ) {m : ℕ}
    (Λ : ColoredPartition id m) :
    ((nonDivisiblePartsMultiset r Λ).map Prod.fst).sum +
      ((divisiblePartsMultiset r Λ).map Prod.fst).sum = m := by
  rw [← Multiset.sum_add, ← Multiset.map_add,
    nonDivisiblePartsMultiset_add_divisiblePartsMultiset, Λ.parts_sum]

/-- The size sum of `divisiblePartsMultiset r Λ` is at most `m`. -/
theorem sum_map_fst_divisiblePartsMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    ((divisiblePartsMultiset r Λ).map Prod.fst).sum ≤ m := by
  have h := sum_map_fst_nonDivisiblePartsMultiset_add_divisiblePartsMultiset r Λ; omega

/-- The submultiset $\mu^r$ obtained by replicating each part `p ∈ Λ.parts.toFinset`
`r * (Λ.parts.count p / r)` times. -/
def repeatedMultipleMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    Multiset (ℕ × ℕ) :=
  ∑ p ∈ Λ.parts.toFinset, Multiset.replicate (r * (Λ.parts.count p / r)) p

/-- Definitional unfolding of `repeatedMultipleMultiset`. -/
theorem repeatedMultipleMultiset_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    repeatedMultipleMultiset r Λ =
      ∑ p ∈ Λ.parts.toFinset, Multiset.replicate (r * (Λ.parts.count p / r)) p := by rfl

@[simp] theorem count_repeatedMultipleMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) :
    (repeatedMultipleMultiset r Λ).count p = r * (Λ.parts.count p / r) := by
  rw [repeatedMultipleMultiset_def, Multiset.count_sum']; simp_rw [Multiset.count_replicate]
  by_cases hp : p ∈ Λ.parts
  · rw [Finset.sum_eq_single p
      (fun q _ hne ↦ by rw [ite_eq_right]; exact fun h ↦ absurd h hne)
      (fun h ↦ absurd (Multiset.mem_toFinset.mpr hp) h)]; simp
  · rw [Multiset.count_eq_zero.mpr hp, Nat.zero_div, mul_zero]
    exact Finset.sum_eq_zero fun q hq ↦ by
      rw [ite_eq_right]; exact fun heq ↦ absurd (heq ▸ Multiset.mem_toFinset.mp hq) hp

@[simp] theorem mem_repeatedMultipleMultiset {r m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ} :
    p ∈ repeatedMultipleMultiset r Λ ↔ 0 < r ∧ r ≤ Λ.parts.count p := by
  rw [← Multiset.count_pos, count_repeatedMultipleMultiset]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [Nat.mul_pos_iff_of_pos_left hr, Nat.div_pos_iff, hr]

/-- `repeatedMultipleMultiset r Λ` is a submultiset of `Λ.parts`. -/
theorem repeatedMultipleMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    repeatedMultipleMultiset r Λ ≤ Λ.parts := by
  rw [Multiset.le_iff_count]; intro p; rw [count_repeatedMultipleMultiset]
  exact Nat.mul_div_le (Λ.parts.count p) r

/-- The submultiset $\mu^{<r}$ obtained by replicating each part `p ∈ Λ.parts.toFinset`
`Λ.parts.count p % r` times. -/
def ltRepeatedMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) : Multiset (ℕ × ℕ) :=
  ∑ p ∈ Λ.parts.toFinset, Multiset.replicate (Λ.parts.count p % r) p

/-- Definitional unfolding of `ltRepeatedMultiset`. -/
theorem ltRepeatedMultiset_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    ltRepeatedMultiset r Λ =
      ∑ p ∈ Λ.parts.toFinset, Multiset.replicate (Λ.parts.count p % r) p := by rfl

@[simp] theorem count_ltRepeatedMultiset (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) :
    (ltRepeatedMultiset r Λ).count p = Λ.parts.count p % r := by
  rw [ltRepeatedMultiset_def, Multiset.count_sum']; simp_rw [Multiset.count_replicate]
  by_cases hp : p ∈ Λ.parts
  · rw [Finset.sum_eq_single p
      (fun q _ hne ↦ by rw [ite_eq_right]; exact fun h ↦ absurd h hne)
      (fun h ↦ absurd (Multiset.mem_toFinset.mpr hp) h)]; simp
  · rw [Multiset.count_eq_zero.mpr hp, Nat.zero_mod]
    exact Finset.sum_eq_zero fun q hq ↦ by
      rw [ite_eq_right]; exact fun heq ↦ absurd (heq ▸ Multiset.mem_toFinset.mp hq) hp

@[simp] theorem mem_ltRepeatedMultiset {r m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ} :
    p ∈ ltRepeatedMultiset r Λ ↔ 0 < Λ.parts.count p % r := by
  rw [← Multiset.count_pos, count_ltRepeatedMultiset]

/-- `ltRepeatedMultiset r Λ` is a submultiset of `Λ.parts`. -/
theorem ltRepeatedMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    ltRepeatedMultiset r Λ ≤ Λ.parts := by
  rw [Multiset.le_iff_count]; intro p; rw [count_ltRepeatedMultiset]
  exact Nat.mod_le (Λ.parts.count p) r

/-- Splitting `Λ.parts` into its `< r`-multiplicity and `r`-multiple submultisets. -/
theorem ltRepeatedMultiset_add_repeatedMultipleMultiset (r : ℕ) {m : ℕ}
    (Λ : ColoredPartition id m) :
    ltRepeatedMultiset r Λ + repeatedMultipleMultiset r Λ = Λ.parts := by
  rw [Multiset.ext]; intro p
  rw [Multiset.count_add, count_ltRepeatedMultiset, count_repeatedMultipleMultiset, Nat.mod_add_div]

/-- Part-size sum decomposition for `ltRepeatedMultiset` and `repeatedMultipleMultiset`. -/
theorem sum_map_fst_ltRepeatedMultiset_add_repeatedMultipleMultiset (r : ℕ) {m : ℕ}
    (Λ : ColoredPartition id m) :
    ((ltRepeatedMultiset r Λ).map Prod.fst).sum +
      ((repeatedMultipleMultiset r Λ).map Prod.fst).sum = m := by
  rw [← Multiset.sum_add, ← Multiset.map_add,
    ltRepeatedMultiset_add_repeatedMultipleMultiset, Λ.parts_sum]

/-- The size sum of `repeatedMultipleMultiset r Λ` is at most `m`. -/
theorem sum_map_fst_repeatedMultipleMultiset_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    ((repeatedMultipleMultiset r Λ).map Prod.fst).sum ≤ m := by
  have h := sum_map_fst_ltRepeatedMultiset_add_repeatedMultipleMultiset r Λ; omega

end ColoredPartition

open ColoredPartition

/-! ### Pure families $\mathcal{A}_{j,r}(s)$ & $\mathcal{B}_{j,r}(s)$, scaling $\psi$, and splits -/

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma card_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

private lemma sum_toFinset_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset, s.count x = s.card := by
  have h := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [card_finset_sum_multiset] at h
  simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one] at h
  exact h

/-- The pure $r$-divisible family $\mathcal{A}_{j,r}(s)$ of $n$-color partitions of `s` with
exactly `j` distinct parts, all jointly divisible by `r`. -/
noncomputable def pureDivisibleSet (j r s : ℕ) : Finset (ColoredPartition id s) :=
  Finset.univ.filter fun β ↦
    (∀ p ∈ β.parts, IsBothDivisibleBy r p) ∧ numDistinctParts β = j

/-- Definitional unfolding of `pureDivisibleSet`. -/
theorem pureDivisibleSet_def (j r s : ℕ) :
    pureDivisibleSet j r s =
      Finset.univ.filter fun β ↦
        (∀ p ∈ β.parts, IsBothDivisibleBy r p) ∧ numDistinctParts β = j := by rfl

@[simp, grind =] theorem mem_pureDivisibleSet {j r s : ℕ} {β : ColoredPartition id s} :
    β ∈ pureDivisibleSet j r s ↔
      (∀ p ∈ β.parts, IsBothDivisibleBy r p) ∧ numDistinctParts β = j := by
  simp [pureDivisibleSet_def]

/-- Every partition in `pureDivisibleSet j r s` belongs to `nColorDivisibleSet j r s`. -/
theorem pureDivisibleSet_subset_nColorDivisibleSet (j r s : ℕ) :
    pureDivisibleSet j r s ⊆ nColorDivisibleSet j r s := by
  intro β hβ; rw [mem_pureDivisibleSet] at hβ
  rw [mem_nColorDivisibleSet, numDivisibleParts_def,
    Finset.filter_true_of_mem (fun p hp ↦ hβ.1 p (Multiset.mem_toFinset.mp hp)),
    ← numDistinctParts_def, hβ.2]

/-- The pure $r$-multiple family $\mathcal{B}_{j,r}(s)$ of $n$-color partitions of `s` with
exactly `j` distinct parts, all occurring with multiplicity divisible by `r`. -/
noncomputable def pureRepeatedMultipleSet (j r s : ℕ) :
    Finset (ColoredPartition id s) :=
  Finset.univ.filter fun β ↦
    (∀ p ∈ β.parts, r ∣ β.parts.count p) ∧ numDistinctParts β = j

/-- Definitional unfolding of `pureRepeatedMultipleSet`. -/
theorem pureRepeatedMultipleSet_def (j r s : ℕ) :
    pureRepeatedMultipleSet j r s =
      Finset.univ.filter fun β ↦
        (∀ p ∈ β.parts, r ∣ β.parts.count p) ∧ numDistinctParts β = j := by rfl

@[simp, grind =] theorem mem_pureRepeatedMultipleSet {j r s : ℕ} {β : ColoredPartition id s} :
    β ∈ pureRepeatedMultipleSet j r s ↔
      (∀ p ∈ β.parts, r ∣ β.parts.count p) ∧ numDistinctParts β = j := by
  simp [pureRepeatedMultipleSet_def]

/-- Every partition in `pureRepeatedMultipleSet j r s` belongs to `nColorRepeatedSet j r s`. -/
theorem pureRepeatedMultipleSet_subset_nColorRepeatedSet (j r s : ℕ) :
    pureRepeatedMultipleSet j r s ⊆ nColorRepeatedSet j r s := by
  intro β hβ; rw [mem_pureRepeatedMultipleSet] at hβ
  rw [mem_nColorRepeatedSet, numRepeatedParts_def,
    Finset.filter_true_of_mem (fun p hp ↦
      Nat.le_of_dvd (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
        (hβ.1 p (Multiset.mem_toFinset.mp hp))),
    ← numDistinctParts_def, hβ.2]

private noncomputable def pureDivisibleToMultiset {r j s : ℕ} (β : pureDivisibleSet j r s) :
    Multiset (ℕ × ℕ) :=
  ∑ p ∈ β.1.parts.toFinset,
    Multiset.replicate (r * β.1.parts.count p) (unscalePart r p)

private lemma isNColorPart_of_mem_pureDivisibleToMultiset {r j s : ℕ} (hr : 1 ≤ r)
    (β : pureDivisibleSet j r s) {q : ℕ × ℕ} (hq : q ∈ pureDivisibleToMultiset β) :
    IsNColorPart q := by
  rw [pureDivisibleToMultiset, Multiset.mem_sum] at hq; obtain ⟨p, hp, hq⟩ := hq
  rw [(Multiset.mem_replicate.mp hq).2]; have hpm := Multiset.mem_toFinset.mp hp
  exact isNColorPart_unscalePart hr
    (isNColorPart_of_mem_parts hpm) ((mem_pureDivisibleSet.mp β.2).1 p hpm)

private lemma count_pureDivisibleToMultiset {r j s : ℕ} (hr : 1 ≤ r) (β : pureDivisibleSet j r s)
    (q : ℕ × ℕ) :
    (pureDivisibleToMultiset β).count q = r * β.1.parts.count (scalePart r q) := by
  rw [pureDivisibleToMultiset, Multiset.count_sum']; simp_rw [Multiset.count_replicate]
  have hβ := (mem_pureDivisibleSet.mp β.2).1
  by_cases hmem : scalePart r q ∈ β.1.parts
  · rw [Finset.sum_eq_single (scalePart r q)]
    · rw [ite_eq_left (unscalePart_scalePart hr q)]
    · intro p hp hne; rw [ite_eq_right]; intro heq
      exact absurd (by rw [← scalePart_unscalePart hr
        (hβ p (Multiset.mem_toFinset.mp hp)), heq]) hne
    · intro h; exact absurd (Multiset.mem_toFinset.mpr hmem) h
  · rw [Multiset.count_eq_zero.mpr hmem, mul_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [ite_eq_right]; intro heq
    have hpm := Multiset.mem_toFinset.mp hp
    exact hmem ((by rw [← heq, scalePart_unscalePart hr (hβ p hpm)] :
      scalePart r q = p) ▸ hpm)

private noncomputable def pureDivisibleInvMultiset {r j s : ℕ}
    (μ : pureRepeatedMultipleSet j r s) : Multiset (ℕ × ℕ) :=
  ∑ q ∈ μ.1.parts.toFinset,
    Multiset.replicate (μ.1.parts.count q / r) (scalePart r q)

private lemma isNColorPart_of_mem_pureDivisibleInvMultiset {r j s : ℕ} (hr : 1 ≤ r)
    (μ : pureRepeatedMultipleSet j r s) {p : ℕ × ℕ} (hp : p ∈ pureDivisibleInvMultiset μ) :
    IsNColorPart p ∧ IsBothDivisibleBy r p := by
  rw [pureDivisibleInvMultiset, Multiset.mem_sum] at hp; obtain ⟨q, hq, hp⟩ := hp
  rw [(Multiset.mem_replicate.mp hp).2]
  exact ⟨(isNColorPart_of_mem_parts (Multiset.mem_toFinset.mp hq)).scalePart hr,
    isBothDivisibleBy_scalePart hr dvd_rfl q⟩

private lemma count_pureDivisibleInvMultiset {r j s : ℕ} (hr : 1 ≤ r)
    (μ : pureRepeatedMultipleSet j r s) (p : ℕ × ℕ) :
    (pureDivisibleInvMultiset μ).count p =
      if IsBothDivisibleBy r p then
        μ.1.parts.count (unscalePart r p) / r
      else 0 := by
  rw [pureDivisibleInvMultiset, Multiset.count_sum']; simp_rw [Multiset.count_replicate]
  by_cases hdiv : IsBothDivisibleBy r p
  · rw [ite_eq_left hdiv]
    by_cases hmem : unscalePart r p ∈ μ.1.parts
    · rw [Finset.sum_eq_single (unscalePart r p)]
      · rw [ite_eq_left (scalePart_unscalePart hr hdiv)]
      · intro q _ hne; rw [ite_eq_right]; intro heq
        exact hne (by rw [← unscalePart_scalePart hr q, heq])
      · intro h; exact absurd (Multiset.mem_toFinset.mpr hmem) h
    · rw [Multiset.count_eq_zero.mpr hmem, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [ite_eq_right]; intro heq
      exact hmem ((by rw [← heq, unscalePart_scalePart hr q] :
        unscalePart r p = q) ▸ Multiset.mem_toFinset.mp hq)
  · rw [ite_eq_right hdiv]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [ite_eq_right]; intro heq
      exact hdiv (heq ▸ isBothDivisibleBy_scalePart hr dvd_rfl q)

private noncomputable def pureDivisibleToFun {r : ℕ} (hr : 1 ≤ r) {j s : ℕ}
    (β : pureDivisibleSet j r s) : pureRepeatedMultipleSet j r s :=
  ⟨{ parts := pureDivisibleToMultiset β
     parts_pos := fun hq ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_pureDivisibleToMultiset hr β hq)).1
     parts_color := fun hq ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_pureDivisibleToMultiset hr β hq)).2
     parts_sum := by
       rw [pureDivisibleToMultiset, sum_map_fst_finset_sum]
       simp_rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, unscalePart_fst]
       have hβ := (mem_pureDivisibleSet.mp β.2).1
       have h1 : ∀ p ∈ β.1.parts.toFinset,
           r * β.1.parts.count p * (p.1 / r) = β.1.parts.count p * p.1 := fun p hp ↦ by
         have hdvd := ((isBothDivisibleBy_def r p).mp (hβ p (Multiset.mem_toFinset.mp hp))).1
         calc r * β.1.parts.count p * (p.1 / r) = β.1.parts.count p * (r * (p.1 / r)) := by ring
           _ = β.1.parts.count p * p.1 := by rw [Nat.mul_div_cancel' hdvd]
       rw [Finset.sum_congr rfl h1]; simp_rw [← smul_eq_mul]
       rw [← Finset.sum_multiset_map_count β.1.parts Prod.fst]; exact β.1.parts_sum },
   by
     rw [mem_pureRepeatedMultipleSet]
     refine ⟨fun q _ ↦ ?_, ?_⟩
     · dsimp only; rw [count_pureDivisibleToMultiset hr β q]; exact dvd_mul_right r _
     · rw [numDistinctParts_def]
       have htoFin : (pureDivisibleToMultiset β).toFinset =
           β.1.parts.toFinset.image (unscalePart r) := by
         ext q; simp only [pureDivisibleToMultiset, Multiset.mem_toFinset, Multiset.mem_sum,
           Finset.mem_image]
         constructor
         · rintro ⟨p, hp, hq⟩; exact ⟨p, hp, (Multiset.mem_replicate.mp hq).2.symm⟩
         · rintro ⟨p, hp, rfl⟩
           exact ⟨p, hp, Multiset.mem_replicate.mpr ⟨Nat.mul_ne_zero (by omega)
             (Multiset.count_pos.mpr hp).ne', rfl⟩⟩
       change (pureDivisibleToMultiset β).toFinset.card = j
       rw [htoFin, Finset.card_image_of_injOn]
       · rw [← numDistinctParts_def]; exact (mem_pureDivisibleSet.mp β.2).2
       · intro p₁ hp₁ p₂ hp₂ heq
         have h1 := scalePart_unscalePart hr
           ((mem_pureDivisibleSet.mp β.2).1 p₁ (Multiset.mem_toFinset.mp hp₁))
         have h2 := scalePart_unscalePart hr
           ((mem_pureDivisibleSet.mp β.2).1 p₂ (Multiset.mem_toFinset.mp hp₂))
         rw [← h1, ← h2, heq]⟩

private noncomputable def pureDivisibleInvFun {r : ℕ} (hr : 1 ≤ r) {j s : ℕ}
    (μ : pureRepeatedMultipleSet j r s) : pureDivisibleSet j r s :=
  ⟨{ parts := pureDivisibleInvMultiset μ
     parts_pos := fun hp ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_pureDivisibleInvMultiset hr μ hp).1).1
     parts_color := fun hp ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_pureDivisibleInvMultiset hr μ hp).1).2
     parts_sum := by
       rw [pureDivisibleInvMultiset, sum_map_fst_finset_sum]
       simp_rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, scalePart_fst]
       have hμ := (mem_pureRepeatedMultipleSet.mp μ.2).1
       have h1 : ∀ q ∈ μ.1.parts.toFinset,
           (μ.1.parts.count q / r) * (r * q.1) = μ.1.parts.count q * q.1 := fun q hq ↦ by
         have hdvd := hμ q (Multiset.mem_toFinset.mp hq)
         calc (μ.1.parts.count q / r) * (r * q.1) = (r * (μ.1.parts.count q / r)) * q.1 := by ring
           _ = μ.1.parts.count q * q.1 := by rw [Nat.mul_div_cancel' hdvd]
       rw [Finset.sum_congr rfl h1]; simp_rw [← smul_eq_mul]
       rw [← Finset.sum_multiset_map_count μ.1.parts Prod.fst]; exact μ.1.parts_sum },
   by
     rw [mem_pureDivisibleSet]
     refine ⟨fun p hp ↦ (isNColorPart_of_mem_pureDivisibleInvMultiset hr μ hp).2, ?_⟩
     rw [numDistinctParts_def]
     have htoFin : (pureDivisibleInvMultiset μ).toFinset =
         μ.1.parts.toFinset.image (scalePart r) := by
       ext p; simp only [pureDivisibleInvMultiset, Multiset.mem_toFinset, Multiset.mem_sum,
         Finset.mem_image]
       constructor
       · rintro ⟨q, hq, hp⟩; exact ⟨q, hq, (Multiset.mem_replicate.mp hp).2.symm⟩
       · rintro ⟨q, hq, rfl⟩
         have hdvd := (mem_pureRepeatedMultipleSet.mp μ.2).1 q hq
         exact ⟨q, hq, Multiset.mem_replicate.mpr
           ⟨(Nat.div_pos (Nat.le_of_dvd (Multiset.count_pos.mpr hq) hdvd) hr).ne', rfl⟩⟩
     change (pureDivisibleInvMultiset μ).toFinset.card = j
     rw [htoFin, Finset.card_image_of_injective _ (scalePart_injective hr), ← numDistinctParts_def]
     exact (mem_pureRepeatedMultipleSet.mp μ.2).2⟩

/-- Scaling equivalence $\psi : \mathcal{A}_{j,r}(s) \simeq \mathcal{B}_{j,r}(s)$ for `1 ≤ r`,
replacing each jointly divisible part $p$ by $r$ copies of `unscalePart r p`. -/
noncomputable def pureDivisibleEquiv {r : ℕ} (hr : 1 ≤ r) (j s : ℕ) :
    pureDivisibleSet j r s ≃ pureRepeatedMultipleSet j r s where
  toFun := pureDivisibleToFun hr
  invFun := pureDivisibleInvFun hr
  left_inv β := by
    ext1; ext1; rw [Multiset.ext]; intro p
    change (pureDivisibleInvMultiset (pureDivisibleToFun hr β)).count p = β.1.parts.count p
    rw [count_pureDivisibleInvMultiset hr]
    split_ifs with hdiv
    · change (pureDivisibleToMultiset β).count _ / r = _
      rw [count_pureDivisibleToMultiset hr β, scalePart_unscalePart hr hdiv, Nat.mul_div_right _ hr]
    · exact (Multiset.count_eq_zero.mpr fun hm ↦ hdiv ((mem_pureDivisibleSet.mp β.2).1 p hm)).symm
  right_inv μ := by
    ext1; ext1; rw [Multiset.ext]; intro q
    change (pureDivisibleToMultiset (pureDivisibleInvFun hr μ)).count q = μ.1.parts.count q
    rw [count_pureDivisibleToMultiset hr]
    change r * (pureDivisibleInvMultiset μ).count (scalePart r q) = _
    rw [count_pureDivisibleInvMultiset hr,
      ite_eq_left (isBothDivisibleBy_scalePart hr dvd_rfl q), unscalePart_scalePart hr q]
    by_cases hq : q ∈ μ.1.parts
    · exact Nat.mul_div_cancel' ((mem_pureRepeatedMultipleSet.mp μ.2).1 q hq)
    · simp [Multiset.count_eq_zero.mpr hq]

/-- Multiplicity of `p` under `pureDivisibleEquiv` (`1 ≤ r`). -/
theorem count_pureDivisibleEquiv {r : ℕ} (hr : 1 ≤ r) (j s : ℕ)
    (β : pureDivisibleSet j r s) (p : ℕ × ℕ) :
    ((pureDivisibleEquiv hr j s β).1).parts.count p =
      r * β.1.parts.count (scalePart r p) :=
  count_pureDivisibleToMultiset hr β p

/-- Multiplicity of `p` under `(pureDivisibleEquiv hr j s).symm` (`1 ≤ r`). -/
theorem count_pureDivisibleEquiv_symm {r : ℕ} (hr : 1 ≤ r) (j s : ℕ)
    (μ : pureRepeatedMultipleSet j r s) (p : ℕ × ℕ) :
    (((pureDivisibleEquiv hr j s).symm μ).1).parts.count p =
      if IsBothDivisibleBy r p then
        μ.1.parts.count (unscalePart r p) / r
      else 0 :=
  count_pureDivisibleInvMultiset hr μ p

/-- Total part count of `pureDivisibleEquiv hr j s β` (`1 ≤ r`) equals `r * β.1.parts.card`. -/
theorem card_parts_pureDivisibleEquiv {r : ℕ} (hr : 1 ≤ r) (j s : ℕ)
    (β : pureDivisibleSet j r s) :
    ((pureDivisibleEquiv hr j s β).1).parts.card = r * β.1.parts.card := by
  change (pureDivisibleToMultiset β).card = _
  rw [pureDivisibleToMultiset, card_finset_sum_multiset]
  simp_rw [Multiset.card_replicate, ← Finset.mul_sum, sum_toFinset_count_eq_card]

/-- Distinct part count is preserved by `pureDivisibleEquiv` (`1 ≤ r`). -/
theorem numDistinctParts_pureDivisibleEquiv {r : ℕ} (hr : 1 ≤ r) (j s : ℕ)
    (β : pureDivisibleSet j r s) :
    numDistinctParts (pureDivisibleEquiv hr j s β).1 = numDistinctParts β.1 := by
  have h1 := (mem_pureRepeatedMultipleSet.mp (pureDivisibleEquiv hr j s β).2).2
  have h2 := (mem_pureDivisibleSet.mp β.2).2; omega

private lemma sigma_prod_colored_ext {m : ℕ}
    {A B : (s : ℕ) → Finset (ColoredPartition id s)}
    {s₁ s₂ : ℕ} (hs₁ : s₁ < m + 1) (hs₂ : s₂ < m + 1) (hs : s₁ = s₂)
    {β₁ : A s₁} {β₂ : A s₂} {α₁ : B (m - s₁)} {α₂ : B (m - s₂)}
    (hβ : β₁.1.parts = β₂.1.parts) (hα : α₁.1.parts = α₂.1.parts) :
    (⟨⟨s₁, hs₁⟩, (β₁, α₁)⟩ : Σ s : Fin (m + 1), A s.val × B (m - s.val)) =
      ⟨⟨s₂, hs₂⟩, (β₂, α₂)⟩ := by
  subst hs
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (ColoredPartition.ext hβ))
    (Subtype.ext (ColoredPartition.ext hα))))

/-- Product-fiber splitting equivalence
$\mathcal{O}_{j,r}(m) \simeq \bigsqcup_{s=0}^m \mathcal{A}_{j,r}(s) \times
\mathcal{O}_{0,r}(m-s)$. -/
noncomputable def nColorDivisibleSplitEquiv (j r m : ℕ) :
    nColorDivisibleSet j r m ≃
      Σ s : Fin (m + 1), pureDivisibleSet j r s.val × nColorDivisibleSet 0 r (m - s.val) where
  toFun Λ :=
    let s := ((divisiblePartsMultiset r Λ.1).map Prod.fst).sum
    ⟨⟨s, Nat.lt_succ_of_le (sum_map_fst_divisiblePartsMultiset_le r Λ.1)⟩,
      ⟨{ parts := divisiblePartsMultiset r Λ.1
         parts_pos := fun hp ↦
           Λ.1.parts_pos (Multiset.mem_of_le (divisiblePartsMultiset_le r Λ.1) hp)
         parts_color := fun hp ↦
           Λ.1.parts_color (Multiset.mem_of_le (divisiblePartsMultiset_le r Λ.1) hp)
         parts_sum := rfl },
       by
         rw [mem_pureDivisibleSet]
         refine ⟨fun p hp ↦ (mem_divisiblePartsMultiset.mp hp).2, ?_⟩
         rw [numDistinctParts_def]
         have htoFin : (divisiblePartsMultiset r Λ.1).toFinset =
             Λ.1.parts.toFinset.filter (IsBothDivisibleBy r) := by
           ext p; simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_divisiblePartsMultiset]
         rw [htoFin, ← numDivisibleParts_def]
         exact mem_nColorDivisibleSet.mp Λ.2⟩,
      ⟨{ parts := nonDivisiblePartsMultiset r Λ.1
         parts_pos := fun hp ↦
           Λ.1.parts_pos (Multiset.mem_of_le (nonDivisiblePartsMultiset_le r Λ.1) hp)
         parts_color := fun hp ↦
           Λ.1.parts_color (Multiset.mem_of_le (nonDivisiblePartsMultiset_le r Λ.1) hp)
         parts_sum := by
           have hadd := sum_map_fst_nonDivisiblePartsMultiset_add_divisiblePartsMultiset r Λ.1
           dsimp only [s]; omega },
       by
         rw [mem_nColorDivisibleSet, numDivisibleParts_eq_zero_iff]
         intro p hp; exact (mem_nonDivisiblePartsMultiset.mp hp).2⟩⟩
  invFun x :=
    ⟨{ parts := x.2.2.1.parts + x.2.1.1.parts
       parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim x.2.2.1.parts_pos x.2.1.1.parts_pos
       parts_color := fun hp ↦
         (Multiset.mem_add.mp hp).elim x.2.2.1.parts_color x.2.1.1.parts_color
       parts_sum := by
         rw [Multiset.map_add, Multiset.sum_add, x.2.2.1.parts_sum, x.2.1.1.parts_sum]
         exact Nat.sub_add_cancel (Nat.le_of_lt_succ x.1.isLt) },
     by
       rw [mem_nColorDivisibleSet, numDivisibleParts_def]
       have hα := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp x.2.2.2)
       have hβ := mem_pureDivisibleSet.mp x.2.1.2
       have hfilt : (x.2.2.1.parts + x.2.1.1.parts).toFinset.filter
           (IsBothDivisibleBy r) = x.2.1.1.parts.toFinset := by
         ext p; simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add]
         exact ⟨fun ⟨hp, hd⟩ ↦ hp.elim (fun h ↦ absurd hd (hα p h)) id,
           fun hp ↦ ⟨Or.inr hp, hβ.1 p hp⟩⟩
       change ((x.2.2.1.parts + x.2.1.1.parts).toFinset.filter (IsBothDivisibleBy r)).card = j
       rw [hfilt, ← numDistinctParts_def, hβ.2]⟩
  left_inv Λ := by
    ext1; ext1; exact nonDivisiblePartsMultiset_add_divisiblePartsMultiset r Λ.1
  right_inv x := by
    rcases x with ⟨⟨s, hs⟩, ⟨β, α⟩⟩
    have hα := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp α.2)
    have hβ := (mem_pureDivisibleSet.mp β.2).1
    let comb : ColoredPartition id m :=
      { parts := α.1.parts + β.1.parts
        parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim α.1.parts_pos β.1.parts_pos
        parts_color := fun hp ↦ (Multiset.mem_add.mp hp).elim α.1.parts_color β.1.parts_color
        parts_sum := by
          rw [Multiset.map_add, Multiset.sum_add, α.1.parts_sum, β.1.parts_sum]
          exact Nat.sub_add_cancel (Nat.le_of_lt_succ hs) }
    have hdiv : divisiblePartsMultiset r comb = β.1.parts := by
      rw [divisiblePartsMultiset_def]; dsimp only [comb]
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun p hp ↦ hα p hp),
        Multiset.filter_eq_self.mpr (fun p hp ↦ hβ p hp), zero_add]
    have hndiv : nonDivisiblePartsMultiset r comb = α.1.parts := by
      rw [nonDivisiblePartsMultiset_def]; dsimp only [comb]
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun p hp ↦ hα p hp),
        Multiset.filter_eq_nil.mpr (fun p hp ↦ not_not.mpr (hβ p hp)), add_zero]
    exact sigma_prod_colored_ext _ hs (by rw [hdiv, β.1.parts_sum]) hdiv hndiv

@[simp] theorem nColorDivisibleSplitEquiv_apply_fst_val (j r m : ℕ)
    (Λ : nColorDivisibleSet j r m) :
    (nColorDivisibleSplitEquiv j r m Λ).1.val =
      ((divisiblePartsMultiset r Λ.1).map Prod.fst).sum := by rfl

@[simp] theorem nColorDivisibleSplitEquiv_apply_fst_parts (j r m : ℕ)
    (Λ : nColorDivisibleSet j r m) :
    ((nColorDivisibleSplitEquiv j r m Λ).2.1.1).parts = divisiblePartsMultiset r Λ.1 := by rfl

@[simp] theorem nColorDivisibleSplitEquiv_apply_snd_parts (j r m : ℕ)
    (Λ : nColorDivisibleSet j r m) :
    ((nColorDivisibleSplitEquiv j r m Λ).2.2.1).parts = nonDivisiblePartsMultiset r Λ.1 := by rfl

@[simp] theorem nColorDivisibleSplitEquiv_symm_apply_parts (j r m : ℕ)
    (x : Σ s : Fin (m + 1), pureDivisibleSet j r s.val × nColorDivisibleSet 0 r (m - s.val)) :
    (((nColorDivisibleSplitEquiv j r m).symm x).1).parts = x.2.2.1.parts + x.2.1.1.parts := by rfl

/-- Product-fiber splitting equivalence
$\mathcal{D}_{j,r}(m) \simeq \bigsqcup_{s=0}^m \mathcal{B}_{j,r}(s) \times \mathcal{D}_{0,r}(m-s)$
for `1 ≤ r`. -/
noncomputable def nColorRepeatedSplitEquiv {r : ℕ} (hr : 1 ≤ r) (j m : ℕ) :
    nColorRepeatedSet j r m ≃
      Σ s : Fin (m + 1),
        pureRepeatedMultipleSet j r s.val × nColorRepeatedSet 0 r (m - s.val) where
  toFun μ :=
    let s := ((repeatedMultipleMultiset r μ.1).map Prod.fst).sum
    ⟨⟨s, Nat.lt_succ_of_le (sum_map_fst_repeatedMultipleMultiset_le r μ.1)⟩,
      ⟨{ parts := repeatedMultipleMultiset r μ.1
         parts_pos := fun hp ↦
           μ.1.parts_pos (Multiset.mem_of_le (repeatedMultipleMultiset_le r μ.1) hp)
         parts_color := fun hp ↦
           μ.1.parts_color (Multiset.mem_of_le (repeatedMultipleMultiset_le r μ.1) hp)
         parts_sum := rfl },
       by
         rw [mem_pureRepeatedMultipleSet]
         refine ⟨fun p _ ↦ ?_, ?_⟩
         · rw [count_repeatedMultipleMultiset]; exact dvd_mul_right r _
         · rw [numDistinctParts_def]
           have htoFin : (repeatedMultipleMultiset r μ.1).toFinset =
               μ.1.parts.toFinset.filter (fun p ↦ r ≤ μ.1.parts.count p) := by
             ext p; simp only [Multiset.mem_toFinset, Finset.mem_filter,
               mem_repeatedMultipleMultiset]
             exact ⟨fun h ↦ ⟨Multiset.count_pos.mp (by omega), h.2⟩, fun h ↦ ⟨hr, h.2⟩⟩
           rw [htoFin, ← numRepeatedParts_def]
           exact mem_nColorRepeatedSet.mp μ.2⟩,
      ⟨{ parts := ltRepeatedMultiset r μ.1
         parts_pos := fun hp ↦
           μ.1.parts_pos (Multiset.mem_of_le (ltRepeatedMultiset_le r μ.1) hp)
         parts_color := fun hp ↦
           μ.1.parts_color (Multiset.mem_of_le (ltRepeatedMultiset_le r μ.1) hp)
         parts_sum := by
           have hadd := sum_map_fst_ltRepeatedMultiset_add_repeatedMultipleMultiset r μ.1
           dsimp only [s]; omega },
       by
         rw [mem_nColorRepeatedSet, numRepeatedParts_eq_zero_iff hr]
         intro p; rw [count_ltRepeatedMultiset]; exact Nat.mod_lt _ hr⟩⟩
  invFun x :=
    ⟨{ parts := x.2.2.1.parts + x.2.1.1.parts
       parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim x.2.2.1.parts_pos x.2.1.1.parts_pos
       parts_color := fun hp ↦
         (Multiset.mem_add.mp hp).elim x.2.2.1.parts_color x.2.1.1.parts_color
       parts_sum := by
         rw [Multiset.map_add, Multiset.sum_add, x.2.2.1.parts_sum, x.2.1.1.parts_sum]
         exact Nat.sub_add_cancel (Nat.le_of_lt_succ x.1.isLt) },
     by
       rw [mem_nColorRepeatedSet, numRepeatedParts_def]
       have hα := (numRepeatedParts_eq_zero_iff hr).mp (mem_nColorRepeatedSet.mp x.2.2.2)
       have hβ := mem_pureRepeatedMultipleSet.mp x.2.1.2
       have hfilt : (x.2.2.1.parts + x.2.1.1.parts).toFinset.filter
           (fun p ↦ r ≤ (x.2.2.1.parts + x.2.1.1.parts).count p) = x.2.1.1.parts.toFinset := by
         ext p; simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add,
           Multiset.count_add]
         constructor
         · rintro ⟨hp | hp, hle⟩
           · by_contra hpn; rw [Multiset.count_eq_zero.mpr hpn, add_zero] at hle
             have := hα p; omega
           · exact hp
         · intro hp
           exact ⟨Or.inr hp, (Nat.le_of_dvd (Multiset.count_pos.mpr hp) (hβ.1 p hp)).trans
             (Nat.le_add_left _ _)⟩
       change ((x.2.2.1.parts + x.2.1.1.parts).toFinset.filter
         (fun p ↦ r ≤ (x.2.2.1.parts + x.2.1.1.parts).count p)).card = j
       rw [hfilt, ← numDistinctParts_def, hβ.2]⟩
  left_inv μ := by
    ext1; ext1; exact ltRepeatedMultiset_add_repeatedMultipleMultiset r μ.1
  right_inv x := by
    rcases x with ⟨⟨s, hs⟩, ⟨β, α⟩⟩
    have hα := (numRepeatedParts_eq_zero_iff hr).mp (mem_nColorRepeatedSet.mp α.2)
    have hβ := (mem_pureRepeatedMultipleSet.mp β.2).1
    let comb : ColoredPartition id m :=
      { parts := α.1.parts + β.1.parts
        parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim α.1.parts_pos β.1.parts_pos
        parts_color := fun hp ↦ (Multiset.mem_add.mp hp).elim α.1.parts_color β.1.parts_color
        parts_sum := by
          rw [Multiset.map_add, Multiset.sum_add, α.1.parts_sum, β.1.parts_sum]
          exact Nat.sub_add_cancel (Nat.le_of_lt_succ hs) }
    have hrep : repeatedMultipleMultiset r comb = β.1.parts := by
      rw [Multiset.ext]; intro p; rw [count_repeatedMultipleMultiset]
      dsimp only [comb]; rw [Multiset.count_add]
      by_cases hp : p ∈ β.1.parts
      · obtain ⟨k, hk⟩ := hβ p hp
        rw [hk, mul_comm r k, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (hα p), zero_add,
          mul_comm]
      · rw [Multiset.count_eq_zero.mpr hp, add_zero, Nat.div_eq_of_lt (hα p), mul_zero]
    have hlt : ltRepeatedMultiset r comb = α.1.parts := by
      rw [Multiset.ext]; intro p; rw [count_ltRepeatedMultiset]
      dsimp only [comb]; rw [Multiset.count_add]
      by_cases hp : p ∈ β.1.parts
      · obtain ⟨k, hk⟩ := hβ p hp
        rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hα p)]
      · rw [Multiset.count_eq_zero.mpr hp, add_zero, Nat.mod_eq_of_lt (hα p)]
    exact sigma_prod_colored_ext _ hs (by rw [hrep, β.1.parts_sum]) hrep hlt

@[simp] theorem nColorRepeatedSplitEquiv_apply_fst_val {r : ℕ} (hr : 1 ≤ r) (j m : ℕ)
    (μ : nColorRepeatedSet j r m) :
    (nColorRepeatedSplitEquiv hr j m μ).1.val =
      ((repeatedMultipleMultiset r μ.1).map Prod.fst).sum := by rfl

@[simp] theorem nColorRepeatedSplitEquiv_apply_fst_parts {r : ℕ} (hr : 1 ≤ r) (j m : ℕ)
    (μ : nColorRepeatedSet j r m) :
    ((nColorRepeatedSplitEquiv hr j m μ).2.1.1).parts = repeatedMultipleMultiset r μ.1 := by rfl

@[simp] theorem nColorRepeatedSplitEquiv_apply_snd_parts {r : ℕ} (hr : 1 ≤ r) (j m : ℕ)
    (μ : nColorRepeatedSet j r m) :
    ((nColorRepeatedSplitEquiv hr j m μ).2.2.1).parts = ltRepeatedMultiset r μ.1 := by rfl

@[simp] theorem nColorRepeatedSplitEquiv_symm_apply_parts {r : ℕ} (hr : 1 ≤ r) (j m : ℕ)
    (x : Σ s : Fin (m + 1),
      pureRepeatedMultipleSet j r s.val × nColorRepeatedSet 0 r (m - s.val)) :
    (((nColorRepeatedSplitEquiv hr j m).symm x).1).parts = x.2.2.1.parts + x.2.1.1.parts := by rfl

/-! ### Full Franklin bijection $\varphi_j : \mathcal{O}_{j,r}(m) \simeq \mathcal{D}_{j,r}(m)$ -/

/-- **Full $n$-color Franklin bijection
$\varphi_j : \mathcal{O}_{j,r}(m) \simeq \mathcal{D}_{j,r}(m)$**
for `2 ≤ r`, combining the splitting equivalences with `pureDivisibleEquiv` and
`nColorFranklinZeroEquiv`. -/
noncomputable def nColorFranklinEquiv {r : ℕ} (hr : 2 ≤ r) (j m : ℕ) :
    nColorDivisibleSet j r m ≃ nColorRepeatedSet j r m :=
  (nColorDivisibleSplitEquiv j r m).trans
    ((Equiv.sigmaCongrRight fun s : Fin (m + 1) ↦
      Equiv.prodCongr (pureDivisibleEquiv (by omega) j s.val)
        (nColorFranklinZeroEquiv hr (m - s.val))).trans
      (nColorRepeatedSplitEquiv (by omega) j m).symm)

/-- Multiset of parts of `nColorFranklinEquiv hr j m Λ` (`2 ≤ r`). -/
theorem nColorFranklinEquiv_apply_parts {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (Λ : nColorDivisibleSet j r m) :
    ((nColorFranklinEquiv hr j m Λ).1).parts =
      ((nColorFranklinZeroEquiv hr (m - (nColorDivisibleSplitEquiv j r m Λ).1.val)
        (nColorDivisibleSplitEquiv j r m Λ).2.2).1).parts +
        ((pureDivisibleEquiv (by omega) j (nColorDivisibleSplitEquiv j r m Λ).1.val
          (nColorDivisibleSplitEquiv j r m Λ).2.1).1).parts := by rfl

/-- Multiset of parts of `(nColorFranklinEquiv hr j m).symm μ` (`2 ≤ r`). -/
theorem nColorFranklinEquiv_symm_apply_parts {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (μ : nColorRepeatedSet j r m) :
    (((nColorFranklinEquiv hr j m).symm μ).1).parts =
      (((nColorFranklinZeroEquiv hr
        (m - (nColorRepeatedSplitEquiv (by omega) j m μ).1.val)).symm
          (nColorRepeatedSplitEquiv (by omega) j m μ).2.2).1).parts +
        (((pureDivisibleEquiv (by omega) j
          (nColorRepeatedSplitEquiv (by omega) j m μ).1.val).symm
            (nColorRepeatedSplitEquiv (by omega) j m μ).2.1).1).parts := by rfl

/-- Total part count of `nColorFranklinEquiv hr j m Λ` (`2 ≤ r`). -/
theorem card_parts_nColorFranklinEquiv {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (Λ : nColorDivisibleSet j r m) :
    ((nColorFranklinEquiv hr j m Λ).1).parts.card =
      ((nColorFranklinZeroEquiv hr (m - (nColorDivisibleSplitEquiv j r m Λ).1.val)
        (nColorDivisibleSplitEquiv j r m Λ).2.2).1).parts.card +
        r * (nColorDivisibleSplitEquiv j r m Λ).2.1.1.parts.card := by
  rw [nColorFranklinEquiv_apply_parts, Multiset.card_add,
    card_parts_pureDivisibleEquiv (by omega)]

/-- Part-count difference $\ell(\Lambda) - \ell(\varphi_j(\Lambda))$ (`2 ≤ r`) decomposed into
the nondivisible and pure-divisible contributions. -/
theorem sub_card_parts_nColorFranklinEquiv {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (Λ : nColorDivisibleSet j r m) :
    (Λ.1.parts.card : ℤ) - ((nColorFranklinEquiv hr j m Λ).1).parts.card =
      (((nColorDivisibleSplitEquiv j r m Λ).2.2.1.parts.card : ℤ) -
        ((nColorFranklinZeroEquiv hr (m - (nColorDivisibleSplitEquiv j r m Λ).1.val)
          (nColorDivisibleSplitEquiv j r m Λ).2.2).1.parts.card : ℤ)) +
        (((nColorDivisibleSplitEquiv j r m Λ).2.1.1.parts.card : ℤ) -
          ((pureDivisibleEquiv (by omega) j (nColorDivisibleSplitEquiv j r m Λ).1.val
            (nColorDivisibleSplitEquiv j r m Λ).2.1).1.parts.card : ℤ)) := by
  have hΛ : Λ.1.parts.card =
      (nColorDivisibleSplitEquiv j r m Λ).2.2.1.parts.card +
        (nColorDivisibleSplitEquiv j r m Λ).2.1.1.parts.card := by
    rw [nColorDivisibleSplitEquiv_apply_snd_parts, nColorDivisibleSplitEquiv_apply_fst_parts,
      ← Multiset.card_add, nonDivisiblePartsMultiset_add_divisiblePartsMultiset]
  rw [hΛ, nColorFranklinEquiv_apply_parts, Multiset.card_add]; push_cast; ring

/-- Simplified part-count difference $\ell(\Lambda) - \ell(\varphi_j(\Lambda))$ (`2 ≤ r`) using
$\ell(\lambda^{r\mid}) - \ell(\psi(\lambda^{r\mid})) = -(r - 1)\ell(\lambda^{r\mid})$. -/
theorem sub_card_parts_nColorFranklinEquiv_eq {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (Λ : nColorDivisibleSet j r m) :
    (Λ.1.parts.card : ℤ) - ((nColorFranklinEquiv hr j m Λ).1).parts.card =
      (((nColorDivisibleSplitEquiv j r m Λ).2.2.1.parts.card : ℤ) -
        ((nColorFranklinZeroEquiv hr (m - (nColorDivisibleSplitEquiv j r m Λ).1.val)
          (nColorDivisibleSplitEquiv j r m Λ).2.2).1.parts.card : ℤ)) -
        ((r : ℤ) - 1) * ((nColorDivisibleSplitEquiv j r m Λ).2.1.1.parts.card : ℤ) := by
  rw [sub_card_parts_nColorFranklinEquiv hr Λ, card_parts_pureDivisibleEquiv (by omega)]
  push_cast; ring

/-- Distinct-part formula for the inverse Franklin bijection (`2 ≤ r`):
$\bar{\ell}(\varphi_j^{-1}(\mu)) = \bar{\ell}(\varphi_0^{-1}(\mu^{<r})) + \bar{\ell}(\mu^r)$. -/
theorem numDistinctParts_nColorFranklinEquiv_symm {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (μ : nColorRepeatedSet j r m) :
    numDistinctParts ((nColorFranklinEquiv hr j m).symm μ).1 =
      numDistinctParts ((nColorFranklinZeroEquiv hr
        (m - (nColorRepeatedSplitEquiv (by omega) j m μ).1.val)).symm
          (nColorRepeatedSplitEquiv (by omega) j m μ).2.2).1 +
        numDistinctParts (nColorRepeatedSplitEquiv (by omega) j m μ).2.1.1 := by
  rw [numDistinctParts_def, nColorFranklinEquiv_symm_apply_parts,
    Multiset.toFinset_add, Finset.card_union_of_disjoint,
    ← numDistinctParts_def, ← numDistinctParts_def]
  · congr 1
    set sp := nColorRepeatedSplitEquiv (by omega) j m μ
    have h := numDistinctParts_pureDivisibleEquiv (by omega) j sp.1.val
      ((pureDivisibleEquiv (by omega) j sp.1.val).symm sp.2.1)
    rw [Equiv.apply_symm_apply] at h; exact h.symm
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [Multiset.mem_toFinset] at hp1 hp2
    set sp := nColorRepeatedSplitEquiv (by omega) j m μ
    have hnd := numDivisibleParts_eq_zero_iff.mp
      (mem_nColorDivisibleSet.mp ((nColorFranklinZeroEquiv hr (m - sp.1.val)).symm sp.2.2).2) p hp1
    have hd := (mem_pureDivisibleSet.mp
      ((pureDivisibleEquiv (by omega) j sp.1.val).symm sp.2.1).2).1 p hp2
    exact hnd hd

/-- **$n$-color Franklin identity**: for all `r ≥ 2` and `m, j ≥ 0`,
`|(nColorDivisibleSet j r m)| = |(nColorRepeatedSet j r m)|`. -/
theorem card_nColorDivisibleSet_eq_card_nColorRepeatedSet {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (nColorDivisibleSet j r m).card = (nColorRepeatedSet j r m).card := by
  rw [← Fintype.card_coe (nColorDivisibleSet j r m),
    ← Fintype.card_coe (nColorRepeatedSet j r m)]
  exact Fintype.card_congr (nColorFranklinEquiv hr j m)

/-- Non-vacuity benchmark checks for the $n$-color Franklin identity at `(r = 2, m = 4)` for
`j = 0, 1, 2` (with nonzero counts at `j = 0, 1`) and at `(r = 3, m = 3)` (`5` and `1`). -/
theorem nColorFranklin_benchmark_counts :
    (nColorDivisibleSet 0 2 4).card = (nColorRepeatedSet 0 2 4).card ∧
      (nColorDivisibleSet 1 2 4).card = (nColorRepeatedSet 1 2 4).card ∧
      (nColorDivisibleSet 2 2 4).card = (nColorRepeatedSet 2 2 4).card ∧
      0 < (nColorDivisibleSet 0 2 4).card ∧
      0 < (nColorDivisibleSet 1 2 4).card ∧
      (nColorDivisibleSet 0 3 3).card = 5 ∧
      (nColorRepeatedSet 0 3 3).card = 5 ∧
      (nColorDivisibleSet 1 3 3).card = 1 ∧
      (nColorRepeatedSet 1 3 3).card = 1 := by
  have heq0 := card_nColorDivisibleSet_eq_card_nColorRepeatedSet (by omega : 2 ≤ 2) 4 0
  have heq1 := card_nColorDivisibleSet_eq_card_nColorRepeatedSet (by omega : 2 ≤ 2) 4 1
  have heq2 := card_nColorDivisibleSet_eq_card_nColorRepeatedSet (by omega : 2 ≤ 2) 4 2
  let p41 : ColoredPartition id 4 :=
    { parts := {(4, 0)}, parts_pos := by decide, parts_color := by decide, parts_sum := by decide }
  let p42 : ColoredPartition id 4 :=
    { parts := {(4, 1)}, parts_pos := by decide, parts_color := by decide, parts_sum := by decide }
  have hp41 : p41 ∈ nColorDivisibleSet 0 2 4 := by
    rw [mem_nColorDivisibleSet, numDivisibleParts_def]; decide
  have hp42 : p42 ∈ nColorDivisibleSet 1 2 4 := by
    rw [mem_nColorDivisibleSet, numDivisibleParts_def]; decide
  have h111 : numDivisibleParts 3 nColorPartThree111 = 0 := by
    simp only [numDivisibleParts_def, nColorPartThree111_parts]; decide
  have h2111 : numDivisibleParts 3 nColorPartThree2111 = 0 := by
    simp only [numDivisibleParts_def, nColorPartThree2111_parts]; decide
  have h2211 : numDivisibleParts 3 nColorPartThree2211 = 0 := by
    simp only [numDivisibleParts_def, nColorPartThree2211_parts]; decide
  have h31 : numDivisibleParts 3 nColorPartThree31 = 0 := by
    simp only [numDivisibleParts_def, nColorPartThree31_parts]; decide
  have h32 : numDivisibleParts 3 nColorPartThree32 = 0 := by
    simp only [numDivisibleParts_def, nColorPartThree32_parts]; decide
  have h33 : numDivisibleParts 3 nColorPartThree33 = 1 := by
    simp only [numDivisibleParts_def, nColorPartThree33_parts]; decide
  have hc13 : (nColorDivisibleSet 1 3 3).card = 1 := by
    rw [nColorDivisibleSet_def, ← nColorPartitions_three_enumeration.2]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.filter_singleton, ite_eq_left h33, Finset.card_singleton]
  have hc03 : (nColorDivisibleSet 0 3 3).card = 5 := by
    rw [nColorDivisibleSet_def, ← nColorPartitions_three_enumeration.2]
    rw [Finset.filter_insert, ite_eq_left h111]
    rw [Finset.filter_insert, ite_eq_left h2111]
    rw [Finset.filter_insert, ite_eq_left h2211]
    rw [Finset.filter_insert, ite_eq_left h31]
    rw [Finset.filter_insert, ite_eq_left h32]
    rw [Finset.filter_singleton, ite_eq_right_iff.mpr (by omega)]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_empty]
    all_goals simp only [insert_empty_eq, Finset.notMem_empty, Finset.mem_insert,
      Finset.mem_singleton, not_or, _root_.Combinatorics.ColoredPartition.ext_iff,
      not_false_eq_true]
    all_goals decide
  exact ⟨heq0, heq1, heq2, Finset.card_pos.mpr ⟨p41, hp41⟩, Finset.card_pos.mpr ⟨p42, hp42⟩,
    hc03,
    (card_nColorDivisibleSet_eq_card_nColorRepeatedSet (by omega : 2 ≤ 3) 3 0).symm.trans hc03,
    hc13,
    (card_nColorDivisibleSet_eq_card_nColorRepeatedSet (by omega : 2 ≤ 3) 3 1).symm.trans hc13⟩

end Papers.arxiv_2607_27753
