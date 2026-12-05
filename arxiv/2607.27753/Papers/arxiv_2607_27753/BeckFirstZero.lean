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

public import Papers.arxiv_2607_27753.FranklinBijection

/-!
# First $n$-Color Beck-Type Identity: Case $j = 0$ via Yang's Replacement Blocks

Combinatorial proof of the $j = 0$ case of the first $n$-color Beck-type identity
$$(r - 1)|\mathcal{O}_{1,r}(m)|
  = \sum_{\lambda \in \mathcal{O}_{0,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{0,r}(m)} \ell(\lambda)$$
for $r \ge 2$ and $m \ge 0$ under standard Lean axioms, formalizing the Yang replacement-block
partition of $\mathcal{O}_{1,r}(m)$ in Section 3 of Cristina Ballantine and Roberto Tauraso,
*Franklin's identity for $n$-color partitions and companion Beck-type identities*
(`arXiv:2607.27753v1`).

## Main declarations

- **Base-$r$ digit-sum part-count difference** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.sum_card_parts_repeatedZero_eq_sum_baseDigitSum`,
    `Papers.arxiv_2607_27753.sum_card_parts_repeatedZero_le_divisibleZero`,
    `Papers.arxiv_2607_27753.sum_card_parts_divisibleZero_sub_repeatedZero`: expressing
    $\sum_{\lambda \in \mathcal{O}_{0,r}(m)} \ell(\lambda) -
     \sum_{\lambda \in \mathcal{D}_{0,r}(m)} \ell(\lambda)$ via `baseDigitSum` under
    `nColorFranklinZeroEquiv`.
- **Yang's replacement blocks and covering of $\mathcal{O}_{1,r}(m)$**
  (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.yangReplacementPartition`,
    `Papers.arxiv_2607_27753.yangDivisibleBlockSet`: Yang's replacement partitions
    $\lambda^{(p, s, t)}$ and blocks $\mathcal{O}_{\lambda, r, p}(m)$.
  - `Papers.arxiv_2607_27753.sub_one_mul_card_yangDivisibleBlockSet`,
    `Papers.arxiv_2607_27753.card_yangDivisibleBlockSet`,
    `Papers.arxiv_2607_27753.disjoint_yangDivisibleBlockSet`,
    `Papers.arxiv_2607_27753.biUnion_yangDivisibleBlockSet`,
    `Papers.arxiv_2607_27753.card_nColorDivisibleSet_one`: exact block cardinality, pairwise
    disjointness, and covering of $\mathcal{O}_{1,r}(m)$.
  - `Papers.arxiv_2607_27753.first_beck_identity_zero`: the $j = 0$ first $n$-color Beck-type
    identity.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 3, Combinatorial proof, case $j = 0$ (lines 213--227):
  `Papers.arxiv_2607_27753.sum_card_parts_repeatedZero_eq_sum_baseDigitSum`,
  `Papers.arxiv_2607_27753.sum_card_parts_divisibleZero_sub_repeatedZero`,
  `Papers.arxiv_2607_27753.yangReplacementPartition`,
  `Papers.arxiv_2607_27753.yangDivisibleBlockSet`,
  `Papers.arxiv_2607_27753.sub_one_mul_card_yangDivisibleBlockSet`,
  `Papers.arxiv_2607_27753.card_yangDivisibleBlockSet`,
  `Papers.arxiv_2607_27753.disjoint_yangDivisibleBlockSet`,
  `Papers.arxiv_2607_27753.biUnion_yangDivisibleBlockSet`,
  `Papers.arxiv_2607_27753.card_nColorDivisibleSet_one`,
  `Papers.arxiv_2607_27753.first_beck_identity_zero`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

private lemma sum_toFinset_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset, s.count x = s.card := by
  have h := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq s)
  simpa only [Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton, mul_one] using h

private lemma toFinset_divisiblePartsMultiset {r m : ℕ} (Λ : ColoredPartition id m) :
    (divisiblePartsMultiset r Λ).toFinset =
      Λ.parts.toFinset.filter (IsBothDivisibleBy r) := by
  ext p
  simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_divisiblePartsMultiset]

/-! ### Case $j = 0$ combinatorial proof via Yang's replacement sets -/

/-- Under the $n$-color Glaisher bijection $\varphi_0$ (`2 ≤ r`), the total number of parts across
$\mathcal{D}_{0,r}(m)$ equals the sum of base-`r` digit sums of part multiplicities across
$\mathcal{O}_{0,r}(m)$. -/
theorem sum_card_parts_repeatedZero_eq_sum_baseDigitSum {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet 0 r m, Λ.parts.card) =
      ∑ Λ ∈ nColorDivisibleSet 0 r m,
        ∑ p ∈ Λ.parts.toFinset, baseDigitSum r (Λ.parts.count p) := by
  rw [← Finset.sum_coe_sort (nColorRepeatedSet 0 r m),
    ← Equiv.sum_comp (nColorFranklinZeroEquiv hr m) (fun μ ↦ μ.1.parts.card)]
  have hcongr :
      (∑ Λ : nColorDivisibleSet 0 r m, ((nColorFranklinZeroEquiv hr m Λ).1).parts.card) =
        ∑ Λ : nColorDivisibleSet 0 r m,
          ∑ p ∈ Λ.1.parts.toFinset, baseDigitSum r (Λ.1.parts.count p) :=
    Finset.sum_congr rfl fun Λ _ ↦ card_parts_nColorFranklinZeroEquiv hr Λ
  rw [hcongr, Finset.sum_coe_sort (nColorDivisibleSet 0 r m)
    (fun Λ ↦ ∑ p ∈ Λ.parts.toFinset, baseDigitSum r (Λ.parts.count p))]

/-- Total part count across $\mathcal{D}_{0,r}(m)$ is at most total part count across
$\mathcal{O}_{0,r}(m)$ for `2 ≤ r`. -/
theorem sum_card_parts_repeatedZero_le_divisibleZero {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet 0 r m, Λ.parts.card) ≤
      ∑ Λ ∈ nColorDivisibleSet 0 r m, Λ.parts.card := by
  rw [sum_card_parts_repeatedZero_eq_sum_baseDigitSum hr m]
  refine Finset.sum_le_sum fun Λ _ ↦ ?_
  calc ∑ p ∈ Λ.parts.toFinset, baseDigitSum r (Λ.parts.count p)
      ≤ ∑ p ∈ Λ.parts.toFinset, Λ.parts.count p :=
        Finset.sum_le_sum fun p _ ↦ baseDigitSum_le hr (Λ.parts.count p)
    _ = Λ.parts.card := sum_toFinset_count_eq_card Λ.parts

/-- Part-count difference identity for $j = 0$ and `2 ≤ r`:
$$\sum_{\lambda \in \mathcal{O}_{0,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{0,r}(m)} \ell(\lambda)
  = \sum_{\lambda \in \mathcal{O}_{0,r}(m)} \sum_{p \in \lambda}
    \bigl(m_\lambda(p) - p_r(m_\lambda(p))\bigr).$$ -/
theorem sum_card_parts_divisibleZero_sub_repeatedZero {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ Λ ∈ nColorDivisibleSet 0 r m, Λ.parts.card) -
      ∑ Λ ∈ nColorRepeatedSet 0 r m, Λ.parts.card =
      ∑ Λ ∈ nColorDivisibleSet 0 r m,
        ∑ p ∈ Λ.parts.toFinset, (Λ.parts.count p - baseDigitSum r (Λ.parts.count p)) := by
  have hsub :
      (∑ Λ ∈ nColorRepeatedSet 0 r m, Λ.parts.card) +
        (∑ Λ ∈ nColorDivisibleSet 0 r m,
          ∑ p ∈ Λ.parts.toFinset, (Λ.parts.count p - baseDigitSum r (Λ.parts.count p))) =
      ∑ Λ ∈ nColorDivisibleSet 0 r m, Λ.parts.card := by
    rw [sum_card_parts_repeatedZero_eq_sum_baseDigitSum hr m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    calc ∑ p ∈ Λ.parts.toFinset,
          (baseDigitSum r (Λ.parts.count p) + (Λ.parts.count p - baseDigitSum r (Λ.parts.count p)))
        = ∑ p ∈ Λ.parts.toFinset, Λ.parts.count p :=
          Finset.sum_congr rfl fun p _ ↦ Nat.add_sub_of_le (baseDigitSum_le hr _)
      _ = Λ.parts.card := sum_toFinset_count_eq_card Λ.parts
  exact Nat.sub_eq_of_eq_add (hsub.symm.trans (add_comm _ _))

/-- Yang's replacement partition $\lambda^{(p, s, t)}$ (`1 ≤ r`) obtained from
`Λ : ColoredPartition id m` by replacing `t * r ^ s` copies of `p` with `t` copies of
`scalePart (r ^ s) p`. -/
def yangReplacementPartition (r : ℕ) (hr : 1 ≤ r) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) (s t : ℕ) (hle : t * r ^ s ≤ Λ.parts.count p) : ColoredPartition id m where
  parts := Multiset.replicate t (scalePart (r ^ s) p) +
    (Λ.parts - Multiset.replicate (t * r ^ s) p)
  parts_pos := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · obtain ⟨ht0, rfl⟩ := Multiset.mem_replicate.mp hq
      have hp : p ∈ Λ.parts :=
        Multiset.count_pos.mp (lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero ht0) (pow_pos hr s))
          hle)
      exact ((isNColorPart_def _).mp ((isNColorPart_of_mem_parts hp).scalePart (pow_pos hr s))).1
    · exact Λ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
  parts_color := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · obtain ⟨ht0, rfl⟩ := Multiset.mem_replicate.mp hq
      have hp : p ∈ Λ.parts :=
        Multiset.count_pos.mp (lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero ht0) (pow_pos hr s))
          hle)
      exact ((isNColorPart_def _).mp ((isNColorPart_of_mem_parts hp).scalePart (pow_pos hr s))).2
    · exact Λ.parts_color (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
  parts_sum := by
    have hrep_le : Multiset.replicate (t * r ^ s) p ≤ Λ.parts := by
      rw [Multiset.le_iff_count]; intro q; rw [Multiset.count_replicate]
      split_ifs with hq
      · subst hq; exact hle
      · exact Nat.zero_le _
    have hsub := congrArg (fun a : Multiset (ℕ × ℕ) ↦ (a.map Prod.fst).sum)
      (Multiset.sub_add_cancel hrep_le)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul, Λ.parts_sum, scalePart_fst] at hsub ⊢
    linarith

/-- Part multiset of `yangReplacementPartition`. -/
theorem yangReplacementPartition_parts (r : ℕ) (hr : 1 ≤ r) {m : ℕ}
    (Λ : ColoredPartition id m) (p : ℕ × ℕ) (s t : ℕ) (hle : t * r ^ s ≤ Λ.parts.count p) :
    (yangReplacementPartition r hr Λ p s t hle).parts =
      Multiset.replicate t (scalePart (r ^ s) p) +
        (Λ.parts - Multiset.replicate (t * r ^ s) p) := by rfl

/-- Yang's replacement block $\mathcal{O}_{\lambda, r, p}(m)$ consisting of all partitions
$\lambda^{(p, s, t)}$ with `1 ≤ s`, `1 ≤ t`, and `t * r ^ s ≤ Λ.parts.count p` when `2 ≤ r`, and
empty otherwise. -/
noncomputable def yangDivisibleBlockSet (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (p : ℕ × ℕ) : Finset (ColoredPartition id m) :=
  Finset.univ.filter fun η ↦
    2 ≤ r ∧ ∃ s < Λ.parts.count p + 1, ∃ t < Λ.parts.count p + 1,
      1 ≤ s ∧ 1 ≤ t ∧ t * r ^ s ≤ Λ.parts.count p ∧
        η.parts = Multiset.replicate t (scalePart (r ^ s) p) +
          (Λ.parts - Multiset.replicate (t * r ^ s) p)

/-- Definitional unfolding of `yangDivisibleBlockSet`. -/
theorem yangDivisibleBlockSet_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) (p : ℕ × ℕ) :
    yangDivisibleBlockSet r Λ p =
      Finset.univ.filter fun η ↦
        2 ≤ r ∧ ∃ s < Λ.parts.count p + 1, ∃ t < Λ.parts.count p + 1,
          1 ≤ s ∧ 1 ≤ t ∧ t * r ^ s ≤ Λ.parts.count p ∧
            η.parts = Multiset.replicate t (scalePart (r ^ s) p) +
              (Λ.parts - Multiset.replicate (t * r ^ s) p) := by rfl

@[simp, grind =] theorem mem_yangDivisibleBlockSet {r m : ℕ} {Λ η : ColoredPartition id m}
    {p : ℕ × ℕ} :
    η ∈ yangDivisibleBlockSet r Λ p ↔
      2 ≤ r ∧ ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ t * r ^ s ≤ Λ.parts.count p ∧
        η.parts = Multiset.replicate t (scalePart (r ^ s) p) +
          (Λ.parts - Multiset.replicate (t * r ^ s) p) := by
  rw [yangDivisibleBlockSet_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, s, _, t, _, hs, ht, hle, hparts⟩; exact ⟨hr, s, t, hs, ht, hle, hparts⟩
  · rintro ⟨hr, s, t, hs, ht, hle, hparts⟩
    have hs_lt : s < 2 ^ s := Nat.lt_two_pow_self
    have hpow : 2 ^ s ≤ r ^ s := Nat.pow_le_pow_left hr s
    have h1 : r ^ s ≤ t * r ^ s := Nat.le_mul_of_pos_left (r ^ s) ht
    have h2 : t ≤ t * r ^ s := Nat.le_mul_of_pos_right t (pow_pos (by omega) s)
    exact ⟨hr, s, by omega, t, by omega, hs, ht, hle, hparts⟩

/-- Every `yangReplacementPartition` with `2 ≤ r`, `1 ≤ s`, `1 ≤ t` belongs to
`yangDivisibleBlockSet r Λ p`. -/
theorem yangReplacementPartition_mem_blockSet {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : ColoredPartition id m) (p : ℕ × ℕ) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hle : t * r ^ s ≤ Λ.parts.count p) :
    yangReplacementPartition r (by omega) Λ p s t hle ∈ yangDivisibleBlockSet r Λ p :=
  mem_yangDivisibleBlockSet.mpr
    ⟨hr, s, t, hs, ht, hle, yangReplacementPartition_parts r (by omega) Λ p s t hle⟩

private lemma yangReplacement_structure {r m : ℕ} (hr : 2 ≤ r) {Λ η : ColoredPartition id m}
    (hΛ : Λ ∈ nColorDivisibleSet 0 r m) {p : ℕ × ℕ} (hp_mem : p ∈ Λ.parts) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hle : t * r ^ s ≤ Λ.parts.count p)
    (hη : η.parts = Multiset.replicate t (scalePart (r ^ s) p) +
      (Λ.parts - Multiset.replicate (t * r ^ s) p)) :
    IsNColorPart p ∧ ¬ IsBothDivisibleBy r p ∧
      divisiblePartsMultiset r η = Multiset.replicate t (scalePart (r ^ s) p) ∧
      numDivisibleParts r η = 1 ∧
      Λ.parts = Multiset.replicate (t * r ^ s) p +
        (η.parts - Multiset.replicate t (scalePart (r ^ s) p)) := by
  have hpv := isNColorPart_of_mem_parts hp_mem
  have hΛ0 := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp hΛ)
  have hpnd := hΛ0 p hp_mem
  have hrs_div : IsBothDivisibleBy r (scalePart (r ^ s) p) :=
    isBothDivisibleBy_scalePart (pow_pos (by omega) s) (dvd_pow_self r (by omega)) p
  have hsub_nd : ∀ q ∈ Λ.parts - Multiset.replicate (t * r ^ s) p,
      ¬ IsBothDivisibleBy r q := fun q hq ↦
    hΛ0 q (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
  have hdiv_mult :
      divisiblePartsMultiset r η = Multiset.replicate t (scalePart (r ^ s) p) := by
    rw [divisiblePartsMultiset_def, hη, Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun q hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hrs_div),
      Multiset.filter_eq_nil.mpr hsub_nd, add_zero]
  have hnum : numDivisibleParts r η = 1 := by
    rw [numDivisibleParts_def, ← toFinset_divisiblePartsMultiset, hdiv_mult,
      Multiset.toFinset_replicate, ite_eq_right (by omega), Finset.card_singleton]
  have hrep_le : Multiset.replicate (t * r ^ s) p ≤ Λ.parts := by
    rw [Multiset.le_iff_count]; intro q; rw [Multiset.count_replicate]
    split_ifs with hq
    · subst hq; exact hle
    · exact Nat.zero_le _
  have hrec : Λ.parts = Multiset.replicate (t * r ^ s) p +
      (η.parts - Multiset.replicate t (scalePart (r ^ s) p)) := by
    rw [hη, add_tsub_cancel_left]; exact (add_tsub_cancel_of_le hrep_le).symm
  exact ⟨hpv, hpnd, hdiv_mult, hnum, hrec⟩

/-- For `Λ ∈ nColorDivisibleSet 0 r m` and `p ∈ Λ.parts`, every partition in
`yangDivisibleBlockSet r Λ p` lies in `nColorDivisibleSet 1 r m`. -/
theorem yangDivisibleBlockSet_subset_one {r m : ℕ} {Λ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorDivisibleSet 0 r m) {p : ℕ × ℕ} (hp : p ∈ Λ.parts) :
    yangDivisibleBlockSet r Λ p ⊆ nColorDivisibleSet 1 r m := by
  intro η hη
  obtain ⟨hr, s, t, hs, ht, hle, hparts⟩ := mem_yangDivisibleBlockSet.mp hη
  rw [mem_nColorDivisibleSet]
  exact (yangReplacement_structure hr hΛ hp hs ht hle hparts).2.2.2.1

/-- If `Λ.parts.count p < r`, then `yangDivisibleBlockSet r Λ p = ∅`. -/
theorem yangDivisibleBlockSet_eq_empty_of_lt {r m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ}
    (hlt : Λ.parts.count p < r) : yangDivisibleBlockSet r Λ p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro η hη
  obtain ⟨hr, s, t, hs, ht, hle, _⟩ := mem_yangDivisibleBlockSet.mp hη
  have h1 : r ≤ r ^ s := Nat.le_self_pow (by omega) r
  have h2 : r ≤ t * r ^ s := Nat.le_trans h1 (Nat.le_mul_of_pos_left _ ht)
  omega

/-- Exact identity `(r - 1) * |(yangDivisibleBlockSet r Λ p)| =
Λ.parts.count p - baseDigitSum r (Λ.parts.count p)` for `2 ≤ r`, `Λ ∈ nColorDivisibleSet 0 r m`,
and `p ∈ Λ.parts`. -/
theorem sub_one_mul_card_yangDivisibleBlockSet {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    {Λ : ColoredPartition id m} (hΛ : Λ ∈ nColorDivisibleSet 0 r m) {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts) :
    (r - 1) * (yangDivisibleBlockSet r Λ p).card =
      Λ.parts.count p - baseDigitSum r (Λ.parts.count p) := by
  let c := Λ.parts.count p
  let S : Finset ((_ : ℕ) × ℕ) := (Finset.range c).sigma fun k ↦ Finset.Icc 1 (c / r ^ (k + 1))
  have hpv := isNColorPart_of_mem_parts hp
  have hpnd := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp hΛ) p hp
  have hcard : S.card = (yangDivisibleBlockSet r Λ p).card := by
    refine Finset.card_bij
      (fun x hx ↦
        yangReplacementPartition r (by omega) Λ p (x.1 + 1) x.2 (by
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
          exact (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mp hx.2.2))
      (fun x hx ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
        exact yangReplacementPartition_mem_blockSet hr Λ p (Nat.succ_pos x.1) hx.2.1 _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx₁ hx₂
        have hle1 : x₁.2 * r ^ (x₁.1 + 1) ≤ c :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mp hx₁.2.2
        have hle2 : x₂.2 * r ^ (x₂.1 + 1) ≤ c :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mp hx₂.2.2
        have h1 := yangReplacement_structure hr hΛ hp (Nat.succ_pos x₁.1) hx₁.2.1 hle1
          (yangReplacementPartition_parts r (by omega) Λ p (x₁.1 + 1) x₁.2 hle1)
        have h2 := yangReplacement_structure hr hΛ hp (Nat.succ_pos x₂.1) hx₂.2.1 hle2
          (yangReplacementPartition_parts r (by omega) Λ p (x₂.1 + 1) x₂.2 hle2)
        have hmult : Multiset.replicate x₁.2 (scalePart (r ^ (x₁.1 + 1)) p) =
            Multiset.replicate x₂.2 (scalePart (r ^ (x₂.1 + 1)) p) := by
          rw [← h1.2.2.1, heq, h2.2.2.1]
        have ht : x₁.2 = x₂.2 := by simpa using congrArg Multiset.card hmult
        have hmem : scalePart (r ^ (x₁.1 + 1)) p ∈
            Multiset.replicate x₂.2 (scalePart (r ^ (x₂.1 + 1)) p) := by
          rw [← hmult]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
        have hk : x₁.1 + 1 = x₂.1 + 1 :=
          ((scalePart_pow_eq_iff hr hpv hpnd hpv hpnd).mp (Multiset.mem_replicate.mp hmem).2).2
        rcases x₁ with ⟨k₁, t₁⟩; rcases x₂ with ⟨k₂, t₂⟩
        dsimp only at hk ht; have hk' : k₁ = k₂ := by omega
        subst hk' ht; rfl)
      (fun η hη ↦ by
        obtain ⟨_, s, t, hs, ht, hle, hparts⟩ := mem_yangDivisibleBlockSet.mp hη
        have hs_lt_c : s < c := Nat.lt_two_pow_self.trans_le
          ((Nat.pow_le_pow_left hr s).trans ((Nat.le_mul_of_pos_left _ ht).trans hle))
        have hdiv : t ≤ c / r ^ ((s - 1) + 1) := by
          rw [Nat.sub_add_cancel hs]; exact (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr hle
        refine ⟨⟨s - 1, t⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_Icc.mpr ⟨ht, hdiv⟩⟩, ?_⟩
        ext1; rw [yangReplacementPartition_parts]; dsimp only
        rw [Nat.sub_add_cancel hs, hparts])
  rw [← hcard]
  have hS : S.card = ∑ k ∈ Finset.range c, c / r ^ (k + 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
  rw [hS]
  have hlt : c < r ^ (c + 1) := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by omega) (Nat.le_succ c)).trans (Nat.pow_le_pow_left hr (c + 1)))
  exact sub_one_mul_sum_div_pow_eq_sub_baseDigitSum hr hlt

/-- Exact cardinality formula
`|(yangDivisibleBlockSet r Λ p)| = (Λ.parts.count p - baseDigitSum r (Λ.parts.count p)) / (r - 1)`
for `2 ≤ r`, `Λ ∈ nColorDivisibleSet 0 r m`, and `p ∈ Λ.parts`. -/
theorem card_yangDivisibleBlockSet {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    {Λ : ColoredPartition id m} (hΛ : Λ ∈ nColorDivisibleSet 0 r m) {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts) :
    (yangDivisibleBlockSet r Λ p).card =
      (Λ.parts.count p - baseDigitSum r (Λ.parts.count p)) / (r - 1) :=
  Nat.eq_div_of_mul_eq_right (by omega) (sub_one_mul_card_yangDivisibleBlockSet hr hΛ hp)

/-- Yang's replacement blocks `yangDivisibleBlockSet r Λ₁ p₁` and `yangDivisibleBlockSet r Λ₂ p₂`
are pairwise disjoint across distinct `(Λ₁, p₁) ≠ (Λ₂, p₂)` for `2 ≤ r` and
`Λ₁, Λ₂ ∈ nColorDivisibleSet 0 r m`. -/
theorem disjoint_yangDivisibleBlockSet {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    {Λ₁ Λ₂ : ColoredPartition id m} (hΛ₁ : Λ₁ ∈ nColorDivisibleSet 0 r m)
    (hΛ₂ : Λ₂ ∈ nColorDivisibleSet 0 r m) {p₁ p₂ : ℕ × ℕ} (hne : (Λ₁, p₁) ≠ (Λ₂, p₂)) :
    Disjoint (yangDivisibleBlockSet r Λ₁ p₁) (yangDivisibleBlockSet r Λ₂ p₂) := by
  rw [Finset.disjoint_left]
  intro η h₁ h₂
  obtain ⟨_, s₁, t₁, hs₁, ht₁, hle₁, hp₁_parts⟩ := mem_yangDivisibleBlockSet.mp h₁
  obtain ⟨_, s₂, t₂, hs₂, ht₂, hle₂, hp₂_parts⟩ := mem_yangDivisibleBlockSet.mp h₂
  have hp₁ : p₁ ∈ Λ₁.parts :=
    Multiset.count_pos.mp (lt_of_lt_of_le (Nat.mul_pos ht₁ (pow_pos (by omega) s₁)) hle₁)
  have hp₂ : p₂ ∈ Λ₂.parts :=
    Multiset.count_pos.mp (lt_of_lt_of_le (Nat.mul_pos ht₂ (pow_pos (by omega) s₂)) hle₂)
  have st₁ := yangReplacement_structure hr hΛ₁ hp₁ hs₁ ht₁ hle₁ hp₁_parts
  have st₂ := yangReplacement_structure hr hΛ₂ hp₂ hs₂ ht₂ hle₂ hp₂_parts
  have hmult : Multiset.replicate t₁ (scalePart (r ^ s₁) p₁) =
      Multiset.replicate t₂ (scalePart (r ^ s₂) p₂) := by
    rw [← st₁.2.2.1, st₂.2.2.1]
  have ht : t₁ = t₂ := by simpa using congrArg Multiset.card hmult
  have hmem : scalePart (r ^ s₁) p₁ ∈ Multiset.replicate t₂ (scalePart (r ^ s₂) p₂) := by
    rw [← hmult]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  obtain ⟨hp_eq, hs_eq⟩ := (scalePart_pow_eq_iff hr st₁.1 st₁.2.1
    st₂.1 st₂.2.1).mp (Multiset.mem_replicate.mp hmem).2
  have hΛ_eq : Λ₁ = Λ₂ := ColoredPartition.ext (by
    rw [st₁.2.2.2.2, st₂.2.2.2.2, hp_eq, hs_eq, ht])
  exact hne (Prod.ext hΛ_eq hp_eq)

/-- Exact covering of `nColorDivisibleSet 1 r m` (`2 ≤ r`) by the Yang replacement blocks
`yangDivisibleBlockSet r Λ p` as `Λ` ranges over `nColorDivisibleSet 0 r m` and `p` over
`Λ.parts.toFinset`. -/
theorem biUnion_yangDivisibleBlockSet {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (nColorDivisibleSet 0 r m).biUnion
        (fun Λ ↦ Λ.parts.toFinset.biUnion (fun p ↦ yangDivisibleBlockSet r Λ p)) =
      nColorDivisibleSet 1 r m := by
  ext η; simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
  constructor
  · rintro ⟨Λ, hΛ, p, hp, hη⟩; exact yangDivisibleBlockSet_subset_one hΛ hp hη
  · intro hη
    have hcard : (η.parts.toFinset.filter (IsBothDivisibleBy r)).card = 1 := by
      rw [← numDivisibleParts_def]; exact mem_nColorDivisibleSet.mp hη
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ η.parts.toFinset.filter (IsBothDivisibleBy r) := by
      rw [ha_eq]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter, Multiset.mem_toFinset] at ha_mem
    obtain ⟨ha_parts, ha_div⟩ := ha_mem
    have hav := isNColorPart_of_mem_parts ha_parts
    let q := rPartCore r a
    let v := rPartValuation r a
    let t := η.parts.count a
    have hv_pos : 1 ≤ v := (rPartValuation_pos_iff hr hav).mpr ha_div
    have ht_pos : 1 ≤ t := Multiset.count_pos.mpr ha_parts
    have hqv := isNColorPart_rPartCore hr hav
    have hqnd := not_isBothDivisibleBy_rPartCore hr hav
    have hsc := scalePart_pow_rPartCore hr hav
    have hrep_le : Multiset.replicate t a ≤ η.parts := by
      rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; exact le_rfl
      · exact Nat.zero_le _
    let Λparts := Multiset.replicate (t * r ^ v) q + (η.parts - Multiset.replicate t a)
    let Λ : ColoredPartition id m :=
      { parts := Λparts
        parts_pos := fun hx ↦ (Multiset.mem_add.mp hx).elim
          (fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ ((isNColorPart_def q).mp hqv).1)
          (fun h ↦ η.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
        parts_color := fun hx ↦ (Multiset.mem_add.mp hx).elim
          (fun h ↦ (Multiset.mem_replicate.mp h).2 ▸ ((isNColorPart_def q).mp hqv).2)
          (fun h ↦ η.parts_color (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
        parts_sum := by
          have hsub := congrArg (fun b : Multiset (ℕ × ℕ) ↦ (b.map Prod.fst).sum)
            (Multiset.sub_add_cancel hrep_le)
          have ha1 : a.1 = r ^ v * q.1 := by
            simpa [scalePart_fst] using congrArg Prod.fst hsc.symm
          simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
            Multiset.sum_replicate, smul_eq_mul, η.parts_sum, Λparts] at hsub ⊢
          rw [ha1] at hsub; linarith }
    have hΛ0 : Λ ∈ nColorDivisibleSet 0 r m := by
      rw [mem_nColorDivisibleSet, numDivisibleParts_eq_zero_iff]
      intro x hx hx_div
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [(Multiset.mem_replicate.mp hx).2] at hx_div; exact hqnd hx_div
      · have hx_filt : x ∈ η.parts.toFinset.filter (IsBothDivisibleBy r) :=
          Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), hx_div⟩
        rw [ha_eq, Finset.mem_singleton] at hx_filt; subst hx_filt
        have hcnt0 : (η.parts - Multiset.replicate t x).count x = 0 := by
          rw [Multiset.count_sub, Multiset.count_replicate_self, Nat.sub_self]
        exact (Multiset.count_pos.mpr hx).ne' hcnt0
    have hq_mem : q ∈ Λ.parts := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr
      ⟨(Nat.mul_pos ht_pos (pow_pos (by omega) v)).ne', rfl⟩))
    have hq_le : t * r ^ v ≤ Λ.parts.count q := by
      change t * r ^ v ≤ Λparts.count q
      rw [Multiset.count_add, Multiset.count_replicate_self]; exact Nat.le_add_right _ _
    have hη_eq : η.parts = Multiset.replicate t (scalePart (r ^ v) q) +
        (Λ.parts - Multiset.replicate (t * r ^ v) q) := by
      rw [hsc]
      change η.parts = Multiset.replicate t a + (Λparts - Multiset.replicate (t * r ^ v) q)
      rw [add_tsub_cancel_left]
      exact (add_tsub_cancel_of_le hrep_le).symm
    exact ⟨Λ, hΛ0, q, hq_mem,
      mem_yangDivisibleBlockSet.mpr ⟨hr, v, t, hv_pos, ht_pos, hq_le, hη_eq⟩⟩

/-- Cardinality of `nColorDivisibleSet 1 r m` (`2 ≤ r`) as the double sum of Yang block sizes over
`nColorDivisibleSet 0 r m` and distinct parts `p ∈ Λ.parts.toFinset`. -/
theorem card_nColorDivisibleSet_one {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (nColorDivisibleSet 1 r m).card =
      ∑ Λ ∈ nColorDivisibleSet 0 r m,
        ∑ p ∈ Λ.parts.toFinset, (yangDivisibleBlockSet r Λ p).card := by
  rw [← biUnion_yangDivisibleBlockSet hr m, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun Λ hΛ ↦ Finset.card_biUnion fun p₁ _ p₂ _ hpne ↦ ?_
    exact disjoint_yangDivisibleBlockSet hr hΛ hΛ (fun h ↦ hpne (congrArg Prod.snd h))
  · intro Λ₁ hΛ₁ Λ₂ hΛ₂ hΛne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_biUnion_left]; intro p₁ _
    rw [Finset.disjoint_biUnion_right]; intro p₂ _
    exact disjoint_yangDivisibleBlockSet hr hΛ₁ hΛ₂ (fun h ↦ hΛne (congrArg Prod.fst h))

/-- **First $n$-color Beck-type identity at $j = 0$**: for `2 ≤ r` and `m ≥ 0`,
$$(r - 1)|\mathcal{O}_{1,r}(m)|
  = \sum_{\lambda \in \mathcal{O}_{0,r}(m)} \ell(\lambda)
  - \sum_{\lambda \in \mathcal{D}_{0,r}(m)} \ell(\lambda).$$ -/
theorem first_beck_identity_zero {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    ((r : ℤ) - 1) * ((nColorDivisibleSet 1 r m).card : ℤ) =
      (∑ Λ ∈ nColorDivisibleSet 0 r m, (Λ.parts.card : ℤ)) -
        ∑ Λ ∈ nColorRepeatedSet 0 r m, (Λ.parts.card : ℤ) := by
  have hnat :
      (r - 1) * (nColorDivisibleSet 1 r m).card =
        (∑ Λ ∈ nColorDivisibleSet 0 r m, Λ.parts.card) -
          ∑ Λ ∈ nColorRepeatedSet 0 r m, Λ.parts.card := by
    rw [card_nColorDivisibleSet_one hr m, Finset.mul_sum,
      sum_card_parts_divisibleZero_sub_repeatedZero hr m]
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦
      sub_one_mul_card_yangDivisibleBlockSet hr hΛ (Multiset.mem_toFinset.mp hp)
  have hle := sum_card_parts_repeatedZero_le_divisibleZero hr m
  have hz := congrArg (Nat.cast (R := ℤ)) hnat
  have hr1 : 1 ≤ r := by omega
  zify [hle, hr1] at hz; exact hz

end Papers.arxiv_2607_27753
