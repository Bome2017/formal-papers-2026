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
# Second $n$-Color Beck-Type Identity: Case $j = 0$ via Carry-Chain Blocks

Combinatorial proof of the $j = 0$ case of the second $n$-color Beck-type identity
$$\sum_{\lambda \in \mathcal{D}_{0,r}(m)} \bar{\ell}(\lambda)
  - \sum_{\lambda \in \mathcal{O}_{0,r}(m)} \bar{\ell}(\lambda) = T_{1,r}(m)$$
for $r \ge 2$ and $m \ge 0$ under standard Lean axioms, formalizing the primitive $r$-free core
fibers $F(b_k) \cap \lambda$, the Yang-type mid-multiplicity replacement blocks
$\mathcal{T}_{\lambda, r, b_k}(m)$, and the carry-chain inverse algorithm in Section 4 of Cristina
Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion
Beck-type identities* (`arXiv:2607.27753v1`).

## Main declarations

- **Primitive-core fibers and $j = 0$ distinct-part difference** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.rCoreFiber`: finite fiber $F(q) \cap \Lambda$ of distinct parts in
    `Λ` with primitive core `rPartCore r p = q`.
  - `Papers.arxiv_2607_27753.numDistinctParts_eq_sum_card_rCoreFiber`,
    `Papers.arxiv_2607_27753.sub_numDistinctParts_nColorFranklinZeroEquiv_symm`,
    `Papers.arxiv_2607_27753.sum_numDistinctParts_repeatedZero_sub_divisibleZero`.
  - `Papers.arxiv_2607_27753.unrepaired_tau_closed_interval_counterexample`: concrete evaluation
    at $(r, m) = (2, 3)$ separating the half-open exponent range `Finset.Ico` from the closed
    interval `Finset.Icc`.
- **Yang's mid-multiplicity blocks and carry-chain inverse** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.yangMidReplacementPartition`,
    `Papers.arxiv_2607_27753.yangMidBlockSet`,
    `Papers.arxiv_2607_27753.yangMidBlockSet_subset_midMultiplicity`.
  - `Papers.arxiv_2607_27753.carryChainStep`,
    `Papers.arxiv_2607_27753.card_parts_carryChainStep_lt`,
    `Papers.arxiv_2607_27753.carryChainLoop`,
    `Papers.arxiv_2607_27753.carryChainRun`,
    `Papers.arxiv_2607_27753.carryChainRun_eq_of_yangMidReplacement`.
  - `Papers.arxiv_2607_27753.card_yangMidBlockSet`,
    `Papers.arxiv_2607_27753.disjoint_yangMidBlockSet`,
    `Papers.arxiv_2607_27753.exists_of_mem_nColorMidMultiplicityByCount_one`,
    `Papers.arxiv_2607_27753.biUnion_yangMidBlockSet`,
    `Papers.arxiv_2607_27753.second_beck_identity_zero`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 4, Combinatorial proof, case $j = 0$ (lines 381--420):
  `Papers.arxiv_2607_27753.rCoreFiber`,
  `Papers.arxiv_2607_27753.numDistinctParts_eq_sum_card_rCoreFiber`,
  `Papers.arxiv_2607_27753.sub_numDistinctParts_nColorFranklinZeroEquiv_symm`,
  `Papers.arxiv_2607_27753.sum_numDistinctParts_repeatedZero_sub_divisibleZero`,
  `Papers.arxiv_2607_27753.yangMidReplacementPartition`,
  `Papers.arxiv_2607_27753.yangMidBlockSet`,
  `Papers.arxiv_2607_27753.carryChainStep`,
  `Papers.arxiv_2607_27753.carryChainLoop`,
  `Papers.arxiv_2607_27753.carryChainRun`,
  `Papers.arxiv_2607_27753.card_yangMidBlockSet`,
  `Papers.arxiv_2607_27753.disjoint_yangMidBlockSet`,
  `Papers.arxiv_2607_27753.biUnion_yangMidBlockSet`,
  `Papers.arxiv_2607_27753.second_beck_identity_zero`,
  `Papers.arxiv_2607_27753.unrepaired_tau_closed_interval_counterexample` (see `README.md` under
  `Formalization Notes`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### Primitive-core fibers $F(b_k) \cap \lambda$ and case $j = 0$ difference formula -/

/-- The finite fiber $F(q) \cap \Lambda$ of distinct colored parts in `Λ : ColoredPartition id m`
having primitive $r$-free core `rPartCore r p = q`. -/
def rCoreFiber (r : ℕ) (q : ℕ × ℕ) {m : ℕ} (Λ : ColoredPartition id m) : Finset (ℕ × ℕ) :=
  Λ.parts.toFinset.filter fun p ↦ rPartCore r p = q

/-- Definitional unfolding of `rCoreFiber`. -/
theorem rCoreFiber_def (r : ℕ) (q : ℕ × ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    rCoreFiber r q Λ = Λ.parts.toFinset.filter fun p ↦ rPartCore r p = q := by rfl

@[simp, grind =] theorem mem_rCoreFiber {r m : ℕ} {q p : ℕ × ℕ} {Λ : ColoredPartition id m} :
    p ∈ rCoreFiber r q Λ ↔ p ∈ Λ.parts ∧ rPartCore r p = q := by
  simp [rCoreFiber_def]

/-- `rCoreFiber r q Λ` is nonempty if and only if `q` lies in
`Λ.parts.toFinset.image (rPartCore r)`. -/
theorem rCoreFiber_nonempty_iff {r m : ℕ} {q : ℕ × ℕ} {Λ : ColoredPartition id m} :
    (rCoreFiber r q Λ).Nonempty ↔ q ∈ Λ.parts.toFinset.image (rPartCore r) := by
  simp [Finset.Nonempty, mem_rCoreFiber]

/-- Every nonempty fiber `rCoreFiber r q Λ` has cardinality at least `1`. -/
theorem one_le_card_rCoreFiber {r m : ℕ} {q : ℕ × ℕ} {Λ : ColoredPartition id m}
    (hq : q ∈ Λ.parts.toFinset.image (rPartCore r)) :
    1 ≤ (rCoreFiber r q Λ).card :=
  Finset.card_pos.mpr (rCoreFiber_nonempty_iff.mpr hq)

/-- Fiberwise distinct-part decomposition
$\bar{\ell}(\Lambda) = \sum_{q \in \mathrm{cores}(\Lambda)} |F(q) \cap \Lambda|$. -/
theorem numDistinctParts_eq_sum_card_rCoreFiber (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    numDistinctParts Λ =
      ∑ q ∈ Λ.parts.toFinset.image (rPartCore r), (rCoreFiber r q Λ).card := by
  rw [numDistinctParts_def]; simp_rw [rCoreFiber_def]
  exact Finset.card_eq_sum_card_image (rPartCore r) Λ.parts.toFinset

/-- For `2 ≤ r` and `μ ∈ nColorRepeatedSet 0 r m`, the distinct-part count of
`(nColorFranklinZeroEquiv hr m).symm μ` is at most `numDistinctParts μ.1`. -/
theorem numDistinctParts_nColorFranklinZeroEquiv_symm_le {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) :
    numDistinctParts ((nColorFranklinZeroEquiv hr m).symm μ).1 ≤ numDistinctParts μ.1 := by
  rw [numDistinctParts_nColorFranklinZeroEquiv_symm hr μ, numDistinctParts_def]
  exact Finset.card_image_le

/-- Natural-number distinct-part difference formula under $\varphi_0^{-1}$ (`2 ≤ r`):
$\bar{\ell}(\mu) - \bar{\ell}(\varphi_0^{-1}(\mu)) =
\sum_{q \in \mathrm{cores}(\mu)} (|F(q) \cap \mu| - 1)$. -/
theorem sub_numDistinctParts_nColorFranklinZeroEquiv_symm {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) :
    numDistinctParts μ.1 - numDistinctParts ((nColorFranklinZeroEquiv hr m).symm μ).1 =
      ∑ q ∈ μ.1.parts.toFinset.image (rPartCore r), ((rCoreFiber r q μ.1).card - 1) := by
  refine Nat.sub_eq_of_eq_add (Eq.symm ?_)
  rw [numDistinctParts_nColorFranklinZeroEquiv_symm hr μ, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, numDistinctParts_eq_sum_card_rCoreFiber r μ.1]
  exact Finset.sum_congr rfl fun q hq ↦ Nat.sub_add_cancel (one_le_card_rCoreFiber hq)

/-- Integer distinct-part difference formula under $\varphi_0^{-1}$ (`2 ≤ r`):
$\bar{\ell}(\mu) - \bar{\ell}(\varphi_0^{-1}(\mu)) =
\sum_{q \in \mathrm{cores}(\mu)} (|F(q) \cap \mu| - 1)$. -/
theorem sub_numDistinctParts_nColorFranklinZeroEquiv_symm_int {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) :
    (numDistinctParts μ.1 : ℤ) -
      (numDistinctParts ((nColorFranklinZeroEquiv hr m).symm μ).1 : ℤ) =
      ∑ q ∈ μ.1.parts.toFinset.image (rPartCore r),
        (((rCoreFiber r q μ.1).card : ℤ) - 1) := by
  have hnat := congrArg (Nat.cast (R := ℤ))
    (sub_numDistinctParts_nColorFranklinZeroEquiv_symm hr μ)
  rw [Nat.cast_sub (numDistinctParts_nColorFranklinZeroEquiv_symm_le hr μ), Nat.cast_sum] at hnat
  rw [hnat]; exact Finset.sum_congr rfl fun q hq ↦ by
    rw [Nat.cast_sub (one_le_card_rCoreFiber hq), Nat.cast_one]

/-- Total distinct-part difference across $\mathcal{D}_{0,r}(m)$ and $\mathcal{O}_{0,r}(m)$
for `2 ≤ r`. -/
theorem sum_numDistinctParts_repeatedZero_sub_divisibleZero {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet 0 r m, (numDistinctParts Λ : ℤ)) -
      ∑ Λ ∈ nColorDivisibleSet 0 r m, (numDistinctParts Λ : ℤ) =
      ∑ Λ ∈ nColorRepeatedSet 0 r m,
        ∑ q ∈ Λ.parts.toFinset.image (rPartCore r),
          (((rCoreFiber r q Λ).card : ℤ) - 1) := by
  rw [← Finset.sum_coe_sort (nColorRepeatedSet 0 r m) (fun Λ ↦ (numDistinctParts Λ : ℤ)),
    ← Finset.sum_coe_sort (nColorDivisibleSet 0 r m),
    ← Equiv.sum_comp (nColorFranklinZeroEquiv hr m).symm (fun Λ ↦ (numDistinctParts Λ.1 : ℤ)),
    ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun μ _ ↦ sub_numDistinctParts_nColorFranklinZeroEquiv_symm_int hr μ,
    Finset.sum_coe_sort (nColorRepeatedSet 0 r m) (fun Λ ↦
      ∑ q ∈ Λ.parts.toFinset.image (rPartCore r),
        (((rCoreFiber r q Λ).card : ℤ) - 1))]

/-- Concrete evaluation at `r = 2, m = 3` for `nColorPartThree2211 ∈ nColorRepeatedSet 0 2 3` and
primitive core `q = (1, 0)` showing that `rCoreFiber 2 (1, 0) nColorPartThree2211 = {(1, 0),
(2, 1)}` (exponents `0 < 1`), that summing `(r - 1)`-replicated powers over the closed interval
`Finset.Icc 1 1` yields part-size sum `5 ≠ 3`, and that summing over the half-open interval
`Finset.Ico 1 1` yields `nColorPartThree111 ∈ nColorMidMultiplicityByCount 1 2 1 3` of part-size
sum `3`. -/
theorem unrepaired_tau_closed_interval_counterexample :
    nColorPartThree2211 ∈ nColorRepeatedSet 0 2 3 ∧
      IsNColorPart (1, 0) ∧
      ¬ IsBothDivisibleBy 2 (1, 0) ∧
      rCoreFiber 2 (1, 0) nColorPartThree2211 = {(1, 0), (2, 1)} ∧
      (((nColorPartThree2211.parts.erase (scalePart (2 ^ 1) (1, 0)) +
          Multiset.replicate 2 (scalePart (2 ^ 0) (1, 0)) +
          ∑ i ∈ Finset.Icc 1 1,
            Multiset.replicate (2 - 1) (scalePart (2 ^ i) (1, 0))).map
          Prod.fst).sum = 5) ∧
      (nColorPartThree2211.parts.erase (scalePart (2 ^ 1) (1, 0)) +
          Multiset.replicate 2 (scalePart (2 ^ 0) (1, 0)) +
          ∑ i ∈ Finset.Ico 1 1,
            Multiset.replicate (2 - 1) (scalePart (2 ^ i) (1, 0))) =
        nColorPartThree111.parts ∧
      nColorPartThree111 ∈ nColorMidMultiplicityByCount 1 2 1 3 := by
  have hmem : nColorPartThree2211 ∈ nColorRepeatedSet 0 2 3 :=
    mem_nColorRepeatedSet.mpr nColorPartThree_benchmark_stats.2.2.1
  have hval : IsNColorPart (1, 0) := by simp
  have hnd : ¬ IsBothDivisibleBy 2 (1, 0) := by simp
  have hc10 : rPartCore 2 (1, 0) = (1, 0) :=
    rPartCore_eq_self (by omega) hval hnd
  have hc21 : rPartCore 2 (2, 1) = (1, 0) := by
    have hsc : scalePart (2 ^ 1) (1, 0) = (2, 1) := by
      rw [scalePart_def]; decide
    rw [← hsc]; exact rPartCore_scalePart_pow (by omega) hval hnd 1
  have hfib : rCoreFiber 2 (1, 0) nColorPartThree2211 = {(1, 0), (2, 1)} := by
    ext p; rw [mem_rCoreFiber, nColorPartThree2211_parts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne p (2, 1) with rfl | hp2
    · simp [hc21]
    · rcases eq_or_ne p (1, 0) with rfl | hp1 <;> simp [*]
  exact ⟨hmem, hval, hnd, hfib,
    by simp only [Finset.Icc_self, Finset.sum_singleton, scalePart_def,
         nColorPartThree2211_parts]; decide,
    by simp only [Finset.Ico_self, Finset.sum_empty, add_zero, scalePart_def,
         nColorPartThree2211_parts, nColorPartThree111_parts]; decide,
    mem_nColorMidMultiplicityByCount.mpr
      ⟨nColorPartThree_benchmark_stats.2.2.2.2.1, nColorPartThree_benchmark_stats.2.2.2.2.2⟩⟩

/-! ### Yang's mid-multiplicity blocks $\mathcal{T}_{\lambda, r, b_k}(m)$ and carry-chain inverse -/

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma pow_eq_mul_pow_add_sum_Ico_aux {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    ∀ d : ℕ, r * r ^ a + ∑ i ∈ Finset.Ico (a + 1) (a + 1 + d), (r - 1) * r ^ i = r ^ (a + 1 + d)
  | 0 => by simp [pow_succ']
  | d + 1 => by
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ← add_assoc,
      pow_eq_mul_pow_add_sum_Ico_aux hr a d, pow_succ']; zify [hr]; ring

private lemma pow_eq_mul_pow_add_sum_Ico {r : ℕ} (hr : 1 ≤ r) {a b : ℕ} (hab : a < b) :
    r * r ^ a + ∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * r ^ i = r ^ b := by
  have hb : b = a + 1 + (b - (a + 1)) := by omega
  conv_rhs => rw [hb]
  conv_lhs => rw [hb]
  exact pow_eq_mul_pow_add_sum_Ico_aux hr a (b - (a + 1))

private lemma isNColorPart_of_mem_yangMidReplacement {r m : ℕ} (hr : 2 ≤ r)
    {Λ : ColoredPartition id m} {q : ℕ × ℕ} {a b : ℕ} (hpb : scalePart (r ^ b) q ∈ Λ.parts)
    {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts.erase (scalePart (r ^ b) q) +
      Multiset.replicate r (scalePart (r ^ a) q) +
      ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)) :
    IsNColorPart p := by
  have hqv := (isNColorPart_scalePart (pow_pos (by omega) b)).mp (isNColorPart_of_mem_parts hpb)
  rcases Multiset.mem_add.mp hp with hp | hp
  · rcases Multiset.mem_add.mp hp with hp | hp
    · exact isNColorPart_of_mem_parts (Multiset.mem_of_mem_erase hp)
    · exact (Multiset.mem_replicate.mp hp).2 ▸ hqv.scalePart (pow_pos (by omega) a)
  · obtain ⟨i, _, hp⟩ := Multiset.mem_sum.mp hp
    exact (Multiset.mem_replicate.mp hp).2 ▸ hqv.scalePart (pow_pos (by omega) i)

/-- Yang's mid-multiplicity replacement partition (`2 ≤ r`) obtained from `Λ.parts` by erasing one
copy of `scalePart (r ^ b) q`, inserting `r` copies of `scalePart (r ^ a) q`, and inserting `r - 1`
copies of `scalePart (r ^ i) q` for each `i ∈ Finset.Ico (a + 1) b` (`a < b`). -/
def yangMidReplacementPartition {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (Λ : ColoredPartition id m)
    (q : ℕ × ℕ) {a b : ℕ} (hab : a < b)
    (hpb : scalePart (r ^ b) q ∈ Λ.parts) : ColoredPartition id m where
  parts := Λ.parts.erase (scalePart (r ^ b) q) +
    Multiset.replicate r (scalePart (r ^ a) q) +
    ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)
  parts_pos hp := ((isNColorPart_def _).mp (isNColorPart_of_mem_yangMidReplacement hr hpb hp)).1
  parts_color hp := ((isNColorPart_def _).mp (isNColorPart_of_mem_yangMidReplacement hr hpb hp)).2
  parts_sum := by
    have herase := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
      (Multiset.cons_erase hpb)
    simp only [Multiset.map_cons, Multiset.sum_cons, Λ.parts_sum, scalePart_fst,
      Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      smul_eq_mul, sum_map_fst_finset_sum] at herase ⊢
    have hsum_q : (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * (r ^ i * q.1)) =
        (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * r ^ i) * q.1 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htel : r * (r ^ a * q.1) + (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * r ^ i) * q.1 =
        r ^ b * q.1 := by
      rw [← pow_eq_mul_pow_add_sum_Ico (by omega : 1 ≤ r) hab]; ring
    rw [hsum_q]; linarith

/-- Part multiset of `yangMidReplacementPartition`. -/
theorem yangMidReplacementPartition_parts {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (Λ : ColoredPartition id m)
    (q : ℕ × ℕ) {a b : ℕ} (hab : a < b) (hpb : scalePart (r ^ b) q ∈ Λ.parts) :
    (yangMidReplacementPartition hr Λ q hab hpb).parts =
      Λ.parts.erase (scalePart (r ^ b) q) +
        Multiset.replicate r (scalePart (r ^ a) q) +
        ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q) := by rfl

/-- Yang's mid-multiplicity block $\mathcal{T}_{\lambda, r, q}(m)$ across consecutive exponent
pairs `a < b` in `rCoreFiber r q Λ` when `2 ≤ r` and `q` is a primitive $r$-free $n$-color part. -/
noncomputable def yangMidBlockSet (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m)
    (q : ℕ × ℕ) : Finset (ColoredPartition id m) :=
  Finset.univ.filter fun τ ↦
    2 ≤ r ∧ IsNColorPart q ∧ ¬ IsBothDivisibleBy r q ∧
      ∃ a < m + 1, ∃ b < m + 1, a < b ∧
        scalePart (r ^ a) q ∈ Λ.parts ∧
        scalePart (r ^ b) q ∈ Λ.parts ∧
        (∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts) ∧
        τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
          Multiset.replicate r (scalePart (r ^ a) q) +
          ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)

/-- Definitional unfolding of `yangMidBlockSet`. -/
theorem yangMidBlockSet_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) (q : ℕ × ℕ) :
    yangMidBlockSet r Λ q =
      Finset.univ.filter fun τ ↦
        2 ≤ r ∧ IsNColorPart q ∧ ¬ IsBothDivisibleBy r q ∧
          ∃ a < m + 1, ∃ b < m + 1, a < b ∧
            scalePart (r ^ a) q ∈ Λ.parts ∧
            scalePart (r ^ b) q ∈ Λ.parts ∧
            (∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts) ∧
            τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
              Multiset.replicate r (scalePart (r ^ a) q) +
              ∑ i ∈ Finset.Ico (a + 1) b,
                Multiset.replicate (r - 1) (scalePart (r ^ i) q) := by rfl

private lemma exp_lt_succ_of_scalePart_mem {r m : ℕ} (hr : 2 ≤ r) {Λ : ColoredPartition id m}
    {q : ℕ × ℕ} (hqv : IsNColorPart q) {t : ℕ}
    (ht : scalePart (r ^ t) q ∈ Λ.parts) : t < m + 1 := by
  have hle := Λ.le_of_mem_parts ht; rw [scalePart_fst] at hle
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 : 2 ^ t ≤ r ^ t := Nat.pow_le_pow_left hr t
  have h3 : r ^ t ≤ r ^ t * q.1 := Nat.le_mul_of_pos_right _ (((isNColorPart_def q).mp hqv).1)
  omega

@[simp, grind =] theorem mem_yangMidBlockSet {r m : ℕ} {Λ τ : ColoredPartition id m} {q : ℕ × ℕ} :
    τ ∈ yangMidBlockSet r Λ q ↔
      2 ≤ r ∧ IsNColorPart q ∧ ¬ IsBothDivisibleBy r q ∧
        ∃ a b : ℕ, a < b ∧
          scalePart (r ^ a) q ∈ Λ.parts ∧
          scalePart (r ^ b) q ∈ Λ.parts ∧
          (∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts) ∧
          τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
            Multiset.replicate r (scalePart (r ^ a) q) +
            ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q) := by
  rw [yangMidBlockSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  exact ⟨fun ⟨hr, hqv, hqnd, a, _, b, _, hab, hpa, hpb, hgap, hp⟩ ↦
      ⟨hr, hqv, hqnd, a, b, hab, hpa, hpb, hgap, hp⟩,
    fun ⟨hr, hqv, hqnd, a, b, hab, hpa, hpb, hgap, hp⟩ ↦
      ⟨hr, hqv, hqnd, a, exp_lt_succ_of_scalePart_mem hr hqv hpa,
        b, exp_lt_succ_of_scalePart_mem hr hqv hpb, hab, hpa, hpb, hgap, hp⟩⟩

private lemma count_yangMidReplacement_eq {r m : ℕ} (hr : 2 ≤ r) {Λ τ : ColoredPartition id m}
    {q : ℕ × ℕ} (hqv : IsNColorPart q) (hqnd : ¬ IsBothDivisibleBy r q) {a b : ℕ} (hab : a < b)
    (hgap : ∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts)
    (hparts : τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
      Multiset.replicate r (scalePart (r ^ a) q) +
      ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q))
    (x : ℕ × ℕ) :
    (x = scalePart (r ^ a) q → τ.parts.count x = Λ.parts.count (scalePart (r ^ a) q) + r) ∧
    (x ≠ scalePart (r ^ a) q → (∀ p, Λ.parts.count p < r) → τ.parts.count x < r) := by
  have hinj : ∀ {u v : ℕ}, scalePart (r ^ u) q = scalePart (r ^ v) q ↔ u = v :=
    fun {u v} ↦ ⟨fun h ↦ ((scalePart_pow_eq_iff hr hqv hqnd hqv hqnd).mp h).2, fun h ↦ h ▸ rfl⟩
  rw [hparts]; refine ⟨?_, fun hx hΛlt ↦ ?_⟩
  · rintro rfl
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_erase_of_ne (fun h ↦ hab.ne (hinj.mp h)),
      Multiset.count_replicate_self, Multiset.count_sum',
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Multiset.count_replicate, ite_eq_right]; intro h
        have := hinj.mp h; rw [Finset.mem_Ico] at hi; omega,
      add_zero]
  · rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (fun h ↦ hx h.symm), add_zero, Multiset.count_sum']
    by_cases hxi : ∃ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q = x
    · obtain ⟨i₀, hi₀, rfl⟩ := hxi
      have her0 : (Λ.parts.erase (scalePart (r ^ b) q)).count (scalePart (r ^ i₀) q) = 0 :=
        Multiset.count_eq_zero.mpr fun hm ↦ hgap i₀ hi₀ (Multiset.mem_of_mem_erase hm)
      rw [her0, zero_add, Finset.sum_eq_single i₀
        (fun i _ hne ↦ by rw [Multiset.count_replicate, ite_eq_right (fun h ↦ hne (hinj.mp h))])
        (fun hnot ↦ absurd hi₀ hnot), Multiset.count_replicate_self]; omega
    · push Not at hxi
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [Multiset.count_replicate, ite_eq_right (hxi i hi)],
        add_zero]
      exact lt_of_le_of_lt (Multiset.le_iff_count.mp (Multiset.erase_le _ _) x) (hΛlt x)

private lemma yangMidBlock_unique_repeated {r m : ℕ} {Λ τ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorRepeatedSet 0 r m) {q : ℕ × ℕ}
    (hqv : IsNColorPart q) (hqnd : ¬ IsBothDivisibleBy r q) (hr : 2 ≤ r) {a b : ℕ} (hab : a < b)
    (hpa : scalePart (r ^ a) q ∈ Λ.parts)
    (hgap : ∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts)
    (hparts : τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
      Multiset.replicate r (scalePart (r ^ a) q) +
      ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)) :
    τ.parts.toFinset.filter (fun p ↦ r ≤ τ.parts.count p) = {scalePart (r ^ a) q} ∧
      τ.parts.toFinset.filter (fun p ↦ r < τ.parts.count p ∧ τ.parts.count p < 2 * r) =
        {scalePart (r ^ a) q} := by
  have hΛlt := (numRepeatedParts_eq_zero_iff (by omega)).mp (mem_nColorRepeatedSet.mp hΛ)
  let pa := scalePart (r ^ a) q
  have hcpa : τ.parts.count pa = Λ.parts.count pa + r :=
    (count_yangMidReplacement_eq hr hqv hqnd hab hgap hparts pa).1 rfl
  have hpa_pos : 1 ≤ Λ.parts.count pa := Multiset.count_pos.mpr hpa
  have hpa_lt : Λ.parts.count pa < r := hΛlt pa
  have hpa_gt : r < τ.parts.count pa := by omega
  have hpa_lt2 : τ.parts.count pa < 2 * r := by omega
  have hpa_mem : pa ∈ τ.parts.toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_singleton]
  · refine ⟨fun ⟨_, hle⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ ⟨hpa_mem, hpa_gt.le⟩⟩
    have := (count_yangMidReplacement_eq hr hqv hqnd hab hgap hparts x).2 hne hΛlt; omega
  · refine ⟨fun ⟨_, hlt, _⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ ⟨hpa_mem, hpa_gt, hpa_lt2⟩⟩
    have := (count_yangMidReplacement_eq hr hqv hqnd hab hgap hparts x).2 hne hΛlt; omega

/-- Every partition in `yangMidBlockSet r Λ q` for `Λ ∈ nColorRepeatedSet 0 r m` belongs to
`nColorMidMultiplicityByCount 1 r 1 m`. -/
theorem yangMidBlockSet_subset_midMultiplicity {r m : ℕ} {Λ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorRepeatedSet 0 r m) (q : ℕ × ℕ) :
    yangMidBlockSet r Λ q ⊆ nColorMidMultiplicityByCount 1 r 1 m := by
  intro τ hτ
  obtain ⟨hr, hqv, hqnd, a, b, hab, hpa, _, hgap, hparts⟩ := mem_yangMidBlockSet.mp hτ
  obtain ⟨hf1, hf2⟩ := yangMidBlock_unique_repeated hΛ hqv hqnd hr hab hpa hgap hparts
  rw [mem_nColorMidMultiplicityByCount, numRepeatedParts_def, numMidMultiplicityParts_def,
    hf1, hf2, Finset.card_singleton]
  exact ⟨rfl, rfl⟩

private lemma isNColorPart_of_mem_carryChainStep {r m : ℕ} (hr : 2 ≤ r) {η : ColoredPartition id m}
    {q : ℕ × ℕ} {t : ℕ} (hcnt : r ≤ η.parts.count (scalePart (r ^ t) q))
    {x : ℕ × ℕ} (hx : x ∈ ({scalePart (r ^ (t + 1)) q} : Multiset (ℕ × ℕ)) +
      (η.parts - Multiset.replicate r (scalePart (r ^ t) q))) :
    IsNColorPart x := by
  have hpt : scalePart (r ^ t) q ∈ η.parts := Multiset.count_pos.mp (by omega)
  have hqv := (isNColorPart_scalePart (pow_pos (by omega) t)).mp (isNColorPart_of_mem_parts hpt)
  exact (Multiset.mem_add.mp hx).elim
    (fun h ↦ Multiset.mem_singleton.mp h ▸ hqv.scalePart (pow_pos (by omega) (t + 1)))
    (fun h ↦ isNColorPart_of_mem_parts (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α} {n : ℕ} {a : α}
    (h : n ≤ s.count a) : Multiset.replicate n a ≤ s := by
  rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
  split_ifs with hx <;> [exact hx ▸ h; exact Nat.zero_le _]

/-- Single carry step (`2 ≤ r`) replacing `r` copies of `scalePart (r ^ t) q` with one copy of
`scalePart (r ^ (t + 1)) q` in `η : ColoredPartition id m`. -/
def carryChainStep {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (η : ColoredPartition id m) (q : ℕ × ℕ) (t : ℕ)
    (hcnt : r ≤ η.parts.count (scalePart (r ^ t) q)) :
    ColoredPartition id m where
  parts := {scalePart (r ^ (t + 1)) q} +
    (η.parts - Multiset.replicate r (scalePart (r ^ t) q))
  parts_pos hx := ((isNColorPart_def _).mp (isNColorPart_of_mem_carryChainStep hr hcnt hx)).1
  parts_color hx := ((isNColorPart_def _).mp (isNColorPart_of_mem_carryChainStep hr hcnt hx)).2
  parts_sum := by
    have hsub := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
      (Multiset.sub_add_cancel (replicate_le_of_le_count hcnt))
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, η.parts_sum,
      scalePart_fst, pow_succ'] at hsub ⊢; linarith

/-- Each carry step (`2 ≤ r`) strictly decreases the total number of parts by `r - 1 ≥ 1`. -/
theorem card_parts_carryChainStep_lt {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (η : ColoredPartition id m)
    (q : ℕ × ℕ) (t : ℕ) (hcnt : r ≤ η.parts.count (scalePart (r ^ t) q)) :
    (carryChainStep hr η q t hcnt).parts.card < η.parts.card := by
  have hcard := congrArg Multiset.card (Multiset.sub_add_cancel (replicate_le_of_le_count hcnt))
  change ({scalePart (r ^ (t + 1)) q} +
    (η.parts - Multiset.replicate r (scalePart (r ^ t) q))).card < η.parts.card
  simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate] at hcard ⊢; omega

/-- Iterative carry-chain loop (`2 ≤ r`): while `η` contains at least `r` copies of
`scalePart (r ^ u) q`, replace `r` copies with one copy of `scalePart (r ^ (u + 1)) q` and advance
`u` to `u + 1`. -/
def carryChainLoop {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (η : ColoredPartition id m)
    (q : ℕ × ℕ) (u : ℕ) : ColoredPartition id m :=
  if h : r ≤ η.parts.count (scalePart (r ^ u) q) then
    carryChainLoop hr (carryChainStep hr η q u h) q (u + 1)
  else η
termination_by η.parts.card
decreasing_by exact card_parts_carryChainStep_lt hr η q u h

private lemma carryChainLoop_of_le {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (η : ColoredPartition id m)
    (q : ℕ × ℕ) (u : ℕ) (h : r ≤ η.parts.count (scalePart (r ^ u) q)) :
    carryChainLoop hr η q u = carryChainLoop hr (carryChainStep hr η q u h) q (u + 1) := by
  rw [carryChainLoop]; simp [h]

private lemma carryChainLoop_of_lt {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (η : ColoredPartition id m)
    (q : ℕ × ℕ) (u : ℕ) (h : η.parts.count (scalePart (r ^ u) q) < r) :
    carryChainLoop hr η q u = η := by
  rw [carryChainLoop]; simp [not_le.mpr h]

/-- Full carry-chain inverse operation (`2 ≤ r`): perform the initial replacement at exponent `a`
and then run `carryChainLoop` starting at `a + 1`. -/
def carryChainRun {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (τ : ColoredPartition id m) (q : ℕ × ℕ) (a : ℕ)
    (hcnt : r ≤ τ.parts.count (scalePart (r ^ a) q)) : ColoredPartition id m :=
  carryChainLoop hr (carryChainStep hr τ q a hcnt) q (a + 1)

private lemma carryChainLoop_invariant {r m : ℕ} (hr : 2 ≤ r) {Λ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorRepeatedSet 0 r m) {q : ℕ × ℕ} {b : ℕ}
    (hpb : scalePart (r ^ b) q ∈ Λ.parts) :
    ∀ (k u : ℕ), u + k = b → ∀ (η : ColoredPartition id m),
      η.parts = Λ.parts.erase (scalePart (r ^ b) q) +
        {scalePart (r ^ u) q} +
        ∑ i ∈ Finset.Ico u b, Multiset.replicate (r - 1) (scalePart (r ^ i) q) →
      carryChainLoop hr η q u = Λ
  | 0, u, hub, η, hη => by
    subst hub; rw [add_zero, Finset.Ico_self, Finset.sum_empty, add_zero] at hη
    have hη_eq : η = Λ := ColoredPartition.ext (by rw [hη, add_comm]; exact Multiset.cons_erase hpb)
    subst hη_eq
    exact carryChainLoop_of_lt hr η q u ((numRepeatedParts_eq_zero_iff (by omega)).mp
      (mem_nColorRepeatedSet.mp hΛ) _)
  | k + 1, u, hub, η, hη => by
    have hico : Finset.Ico u b = insert u (Finset.Ico (u + 1) b) :=
      (Finset.insert_Ico_succ_left_eq_Ico (by omega : u < b)).symm
    rw [hico, Finset.sum_insert (by rw [Finset.mem_Ico]; omega)] at hη
    set pu := scalePart (r ^ u) q
    set rest := Λ.parts.erase (scalePart (r ^ b) q) +
      ∑ i ∈ Finset.Ico (u + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)
    have hrep_r : ({pu} : Multiset (ℕ × ℕ)) + Multiset.replicate (r - 1) pu =
        Multiset.replicate r pu := by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show 1 + (r - 1) = r by omega]
    have hη_rep : η.parts = Multiset.replicate r pu + rest := by
      rw [← hrep_r]; rw [hη]; simp only [rest]; ac_rfl
    have hcnt : r ≤ η.parts.count pu := by
      rw [hη_rep, Multiset.count_add, Multiset.count_replicate_self]; exact Nat.le_add_right r _
    rw [carryChainLoop_of_le hr η q u hcnt]
    refine carryChainLoop_invariant hr hΛ hpb k (u + 1) (by omega)
      (carryChainStep hr η q u hcnt) ?_
    change {scalePart (r ^ (u + 1)) q} + (η.parts - Multiset.replicate r pu) = _
    rw [hη_rep, add_tsub_cancel_left]; simp only [rest]; ac_rfl

/-- Running `carryChainRun` on any Yang mid-multiplicity replacement partition (`2 ≤ r`,
`Λ ∈ nColorRepeatedSet 0 r m`) recovers `Λ`. -/
theorem carryChainRun_eq_of_yangMidReplacement {r m : ℕ} (hr : 2 ≤ r)
    {Λ τ : ColoredPartition id m} (hΛ : Λ ∈ nColorRepeatedSet 0 r m) {q : ℕ × ℕ} {a b : ℕ}
    (hab : a < b) (hpb : scalePart (r ^ b) q ∈ Λ.parts)
    (hparts : τ.parts = Λ.parts.erase (scalePart (r ^ b) q) +
      Multiset.replicate r (scalePart (r ^ a) q) +
      ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q))
    (hcnt : r ≤ τ.parts.count (scalePart (r ^ a) q)) :
    carryChainRun hr τ q a hcnt = Λ := by
  rw [carryChainRun]
  set pa := scalePart (r ^ a) q
  set rest := Λ.parts.erase (scalePart (r ^ b) q) +
    ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)
  have hτ_rep : τ.parts = Multiset.replicate r pa + rest := by rw [hparts]; simp only [rest]; ac_rfl
  refine carryChainLoop_invariant hr hΛ hpb (b - (a + 1)) (a + 1) (by omega)
    (carryChainStep hr τ q a hcnt) ?_
  change {scalePart (r ^ (a + 1)) q} + (τ.parts - Multiset.replicate r pa) = _
  rw [hτ_rep, add_tsub_cancel_left]; simp only [rest]; ac_rfl

/-- Exact cardinality formula `|(yangMidBlockSet r Λ q)| = (rCoreFiber r q Λ).card - 1` for
`2 ≤ r`, `Λ ∈ nColorRepeatedSet 0 r m`, and primitive $r$-free $n$-color part `q`. -/
theorem card_yangMidBlockSet {r : ℕ} (hr : 2 ≤ r) {m : ℕ} {Λ : ColoredPartition id m}
    (hΛ : Λ ∈ nColorRepeatedSet 0 r m) {q : ℕ × ℕ}
    (hqv : IsNColorPart q) (hqnd : ¬ IsBothDivisibleBy r q) :
    (yangMidBlockSet r Λ q).card = (rCoreFiber r q Λ).card - 1 := by
  let V : Finset ℕ := (rCoreFiber r q Λ).image (rPartValuation r)
  have hV_mem : ∀ t : ℕ, t ∈ V ↔ scalePart (r ^ t) q ∈ Λ.parts := fun t ↦ by
    simp only [V, Finset.mem_image, mem_rCoreFiber]
    refine ⟨fun ⟨p, ⟨hp, hcore⟩, hv⟩ ↦ ?_, fun hpt ↦ ⟨_, ⟨hpt,
      rPartCore_scalePart_pow hr hqv hqnd t⟩, rPartValuation_scalePart_pow hr hqv hqnd t⟩⟩
    subst hv; have hsc := scalePart_pow_rPartCore hr (isNColorPart_of_mem_parts hp)
    rw [hcore] at hsc; rwa [hsc]
  have hV_card : V.card = (rCoreFiber r q Λ).card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hv ↦ ?_
    rw [Finset.mem_coe, mem_rCoreFiber] at hp₁ hp₂
    rw [← scalePart_pow_rPartCore hr (isNColorPart_of_mem_parts hp₁.1),
      ← scalePart_pow_rPartCore hr (isNColorPart_of_mem_parts hp₂.1), hp₁.2, hp₂.2, hv]
  by_cases hV : V.Nonempty
  · let mV := V.max' hV; let V' := V.erase mV
    rw [← hV_card, ← Finset.card_erase_of_mem (Finset.max'_mem V hV)]; symm
    have hfilt_ne : ∀ a ∈ V', (V.filter (a < ·)).Nonempty := fun a ha ↦
      ⟨mV, Finset.mem_filter.mpr ⟨Finset.max'_mem V hV, lt_of_le_of_ne
        (Finset.le_max' V a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)⟩⟩
    let nextExp : ∀ a, a ∈ V' → ℕ := fun a ha ↦ (V.filter (a < ·)).min' (hfilt_ne a ha)
    have hnext_mem : ∀ a (ha : a ∈ V'), scalePart (r ^ nextExp a ha) q ∈ Λ.parts := fun a ha ↦
      (hV_mem _).mp (Finset.mem_filter.mp (Finset.min'_mem _ (hfilt_ne a ha))).1
    have hnext_gt : ∀ a (ha : a ∈ V'), a < nextExp a ha := fun a ha ↦
      (Finset.mem_filter.mp (Finset.min'_mem _ (hfilt_ne a ha))).2
    have hnext_gap : ∀ a (ha : a ∈ V') (i : ℕ), i ∈ Finset.Ico (a + 1) (nextExp a ha) →
        scalePart (r ^ i) q ∉ Λ.parts := fun a ha i hi hmem ↦ by
      rw [Finset.mem_Ico] at hi
      have hmin := Finset.min'_le _ i
        (Finset.mem_filter.mpr ⟨(hV_mem i).mpr hmem, (by omega : a < i)⟩)
      change nextExp a ha ≤ i at hmin; omega
    refine Finset.card_bij
      (fun a ha ↦ yangMidReplacementPartition hr Λ q (hnext_gt a ha) (hnext_mem a ha))
      (fun a ha ↦ mem_yangMidBlockSet.mpr ⟨hr, hqv, hqnd, a, nextExp a ha, hnext_gt a ha,
        (hV_mem a).mp (Finset.mem_of_mem_erase ha), hnext_mem a ha, hnext_gap a ha,
        yangMidReplacementPartition_parts hr Λ q (hnext_gt a ha) (hnext_mem a ha)⟩)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        have hf₁ := (yangMidBlock_unique_repeated hΛ hqv hqnd hr (hnext_gt a₁ ha₁)
          ((hV_mem a₁).mp (Finset.mem_of_mem_erase ha₁)) (hnext_gap a₁ ha₁)
          (yangMidReplacementPartition_parts hr Λ q (hnext_gt a₁ ha₁) (hnext_mem a₁ ha₁))).1
        have hf₂ := (yangMidBlock_unique_repeated hΛ hqv hqnd hr (hnext_gt a₂ ha₂)
          ((hV_mem a₂).mp (Finset.mem_of_mem_erase ha₂)) (hnext_gap a₂ ha₂)
          (yangMidReplacementPartition_parts hr Λ q (hnext_gt a₂ ha₂) (hnext_mem a₂ ha₂))).1
        rw [heq, hf₂] at hf₁
        exact ((scalePart_pow_eq_iff hr hqv hqnd hqv hqnd).mp
          (Finset.singleton_inj.mp hf₁.symm)).2)
      (fun τ hτ ↦ by
        obtain ⟨_, _, _, a, b, hab, hpa, hpb, hgap, hparts⟩ := mem_yangMidBlockSet.mp hτ
        have hbV : b ∈ V := (hV_mem b).mpr hpb
        have haV' : a ∈ V' := Finset.mem_erase.mpr
          ⟨by have := Finset.le_max' V b hbV; omega, (hV_mem a).mpr hpa⟩
        have hb_eq : nextExp a haV' = b := le_antisymm
          (Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hbV, hab⟩))
          (by by_contra! hlt; exact hgap _ (Finset.mem_Ico.mpr
            ⟨by have := hnext_gt a haV'; omega, hlt⟩) (hnext_mem a haV'))
        exact ⟨a, haV', ColoredPartition.ext
          (by rw [yangMidReplacementPartition_parts, hparts]; simp only [hb_eq])⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    rw [← hV_card, hV, Finset.card_empty, Nat.zero_sub, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]; intro τ hτ
    obtain ⟨_, _, _, a, _, _, hpa, _, _, _⟩ := mem_yangMidBlockSet.mp hτ
    exact Finset.notMem_empty a (hV ▸ (hV_mem a).mpr hpa)

/-- Pairwise disjointness of `yangMidBlockSet r Λ₁ q₁` and `yangMidBlockSet r Λ₂ q₂` across
distinct pairs `(Λ₁, q₁) ≠ (Λ₂, q₂)` with `Λ₁, Λ₂ ∈ nColorRepeatedSet 0 r m`. -/
theorem disjoint_yangMidBlockSet {r m : ℕ} {Λ₁ Λ₂ : ColoredPartition id m}
    (hΛ₁ : Λ₁ ∈ nColorRepeatedSet 0 r m) (hΛ₂ : Λ₂ ∈ nColorRepeatedSet 0 r m)
    {q₁ q₂ : ℕ × ℕ} (hne : (Λ₁, q₁) ≠ (Λ₂, q₂)) :
    Disjoint (yangMidBlockSet r Λ₁ q₁) (yangMidBlockSet r Λ₂ q₂) := by
  rw [Finset.disjoint_left]; intro τ h₁ h₂
  obtain ⟨hr, hqv₁, hqnd₁, a₁, b₁, hab₁, hpa₁, hpb₁, hgap₁, hparts₁⟩ := mem_yangMidBlockSet.mp h₁
  obtain ⟨_, hqv₂, hqnd₂, a₂, b₂, hab₂, hpa₂, hpb₂, hgap₂, hparts₂⟩ := mem_yangMidBlockSet.mp h₂
  have hf₁ := (yangMidBlock_unique_repeated hΛ₁ hqv₁ hqnd₁ hr hab₁ hpa₁ hgap₁ hparts₁).1
  have hf₂ := (yangMidBlock_unique_repeated hΛ₂ hqv₂ hqnd₂ hr hab₂ hpa₂ hgap₂ hparts₂).1
  obtain ⟨hq_eq, ha_eq⟩ := (scalePart_pow_eq_iff hr hqv₁ hqnd₁ hqv₂ hqnd₂).mp
    (Finset.singleton_inj.mp (hf₁.symm.trans hf₂))
  subst hq_eq ha_eq
  have hcnt : r ≤ τ.parts.count (scalePart (r ^ a₁) q₁) := by
    have hm : scalePart (r ^ a₁) q₁ ∈
        τ.parts.toFinset.filter (fun p ↦ r ≤ τ.parts.count p) := by
      rw [hf₁]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hm).2
  exact hne (Prod.ext ((carryChainRun_eq_of_yangMidReplacement hr hΛ₁ hab₁ hpb₁ hparts₁
    hcnt).symm.trans (carryChainRun_eq_of_yangMidReplacement hr hΛ₂ hab₂ hpb₂ hparts₂ hcnt)) rfl)

/-- Every partition `τ ∈ nColorMidMultiplicityByCount 1 r 1 m` has a unique repeated part `p₀` of
multiplicity strictly between `r` and `2 * r`, while all other colored parts occur fewer than `r`
times. -/
theorem exists_of_mem_nColorMidMultiplicityByCount_one {r m : ℕ} {τ : ColoredPartition id m}
    (hτ : τ ∈ nColorMidMultiplicityByCount 1 r 1 m) :
    ∃ p₀ ∈ τ.parts, r < τ.parts.count p₀ ∧ τ.parts.count p₀ < 2 * r ∧
      ∀ x ≠ p₀, τ.parts.count x < r := by
  obtain ⟨hrep1, hmid1⟩ := mem_nColorMidMultiplicityByCount.mp hτ
  rw [numRepeatedParts_def] at hrep1
  rw [numMidMultiplicityParts_def] at hmid1
  obtain ⟨p₀, hp₀_mid_eq⟩ := Finset.card_eq_one.mp hmid1
  have hsub_filt : τ.parts.toFinset.filter
      (fun p ↦ r < τ.parts.count p ∧ τ.parts.count p < 2 * r) ⊆
      τ.parts.toFinset.filter (fun p ↦ r ≤ τ.parts.count p) := fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1.le⟩
  have hp₀_rep_eq : τ.parts.toFinset.filter (fun p ↦ r ≤ τ.parts.count p) = {p₀} := by
    rw [← hp₀_mid_eq]
    exact (Finset.eq_of_subset_of_card_le hsub_filt (by rw [hrep1, hp₀_mid_eq]; simp)).symm
  have hp₀_mem_mid : p₀ ∈ τ.parts.toFinset.filter
      (fun p ↦ r < τ.parts.count p ∧ τ.parts.count p < 2 * r) := by
    rw [hp₀_mid_eq]; exact Finset.mem_singleton_self p₀
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hp₀_mem_mid
  obtain ⟨hp₀_parts, hp₀_gt, hp₀_lt2⟩ := hp₀_mem_mid
  refine ⟨p₀, hp₀_parts, hp₀_gt, hp₀_lt2, fun x hx ↦ ?_⟩
  by_contra! hge
  have hx_mem : x ∈ τ.parts.toFinset.filter (fun p ↦ r ≤ τ.parts.count p) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hge⟩
  rw [hp₀_rep_eq, Finset.mem_singleton] at hx_mem
  exact hx hx_mem

private lemma count_yangMidRemovedMultiset {r : ℕ} {q : ℕ × ℕ} {a b : ℕ}
    (hinj : ∀ {u v : ℕ}, scalePart (r ^ u) q = scalePart (r ^ v) q ↔ u = v)
    (x : ℕ × ℕ) :
    (Multiset.replicate r (scalePart (r ^ a) q) +
      ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)).count x =
      if x = scalePart (r ^ a) q then r
      else if ∃ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q = x then r - 1
      else 0 := by
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_sum']
  by_cases hxa : scalePart (r ^ a) q = x
  · subst hxa
    rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ by
      have := hinj.mp h; rw [Finset.mem_Ico] at hi; omega, add_zero]
  · have hxa' : x ≠ scalePart (r ^ a) q := fun h ↦ hxa h.symm
    rw [ite_eq_right hxa, ite_eq_right hxa', zero_add]
    by_cases hxi : ∃ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q = x
    · rw [ite_eq_left hxi]; obtain ⟨i₀, hi₀, rfl⟩ := hxi
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right fun h ↦ hne (hinj.mp h))
        (fun hn ↦ absurd hi₀ hn), ite_eq_left rfl]
    · rw [ite_eq_right hxi]; push Not at hxi
      exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (hxi i hi)

/-- Exact covering of `nColorMidMultiplicityByCount 1 r 1 m` by the disjoint Yang mid-multiplicity
blocks `yangMidBlockSet r Λ q` for `2 ≤ r`. -/
theorem biUnion_yangMidBlockSet {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (nColorRepeatedSet 0 r m).biUnion
        (fun Λ ↦ (Λ.parts.toFinset.image (rPartCore r)).biUnion (fun q ↦ yangMidBlockSet r Λ q)) =
      nColorMidMultiplicityByCount 1 r 1 m := by
  ext τ
  simp only [Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset]
  refine ⟨fun ⟨Λ, hΛ, q, _, hτ⟩ ↦ yangMidBlockSet_subset_midMultiplicity hΛ q hτ, fun hτ ↦ ?_⟩
  obtain ⟨p₀, hp₀_parts, hp₀_gt, hp₀_lt2, hlt_other⟩ :=
    exists_of_mem_nColorMidMultiplicityByCount_one hτ
  have hp₀v := isNColorPart_of_mem_parts hp₀_parts
  let q := rPartCore r p₀
  let a := rPartValuation r p₀
  have hqv := isNColorPart_rPartCore hr hp₀v
  have hqnd := not_isBothDivisibleBy_rPartCore hr hp₀v
  have hsc : scalePart (r ^ a) q = p₀ := scalePart_pow_rPartCore hr hp₀v
  have hinj : ∀ {u v : ℕ}, scalePart (r ^ u) q = scalePart (r ^ v) q ↔ u = v :=
    fun {u v} ↦ ⟨fun h ↦ ((scalePart_pow_eq_iff hr hqv hqnd hqv hqnd).mp h).2, fun h ↦ h ▸ rfl⟩
  let Bset := (Finset.Ico (a + 1) (m + a + 2)).filter
    fun t ↦ τ.parts.count (scalePart (r ^ t) q) < r - 1
  have hB_ne : Bset.Nonempty := by
    refine ⟨m + a + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rw [Multiset.count_eq_zero.mpr fun hm ↦ by
      have := exp_lt_succ_of_scalePart_mem hr hqv hm; omega]; omega
  let b := Bset.min' hB_ne
  have hb_mem : b ∈ Bset := Finset.min'_mem Bset hB_ne
  have hab : a < b := by
    have hico := (Finset.mem_filter.mp hb_mem).1; rw [Finset.mem_Ico] at hico; omega
  have hb_lt_r1 : τ.parts.count (scalePart (r ^ b) q) < r - 1 :=
    (Finset.mem_filter.mp hb_mem).2
  have hi_eq_r1 : ∀ i ∈ Finset.Ico (a + 1) b, τ.parts.count (scalePart (r ^ i) q) = r - 1 := by
    intro i hi; rw [Finset.mem_Ico] at hi
    have hlt_r := hlt_other (scalePart (r ^ i) q) (by rw [← hsc]; intro h; have := hinj.mp h; omega)
    have hnlt : ¬ τ.parts.count (scalePart (r ^ i) q) < r - 1 := fun hlt' ↦ by
      have hb_up := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb_mem).1).2
      have hmin := Finset.min'_le Bset i
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1, by omega⟩, hlt'⟩)
      change b ≤ i at hmin; omega
    omega
  set R := Multiset.replicate r (scalePart (r ^ a) q) +
    ∑ i ∈ Finset.Ico (a + 1) b, Multiset.replicate (r - 1) (scalePart (r ^ i) q)
  have hR_le : R ≤ τ.parts := by
    rw [Multiset.le_iff_count]; intro x; rw [count_yangMidRemovedMultiset hinj x]
    split_ifs with hxa hxi
    · subst hxa; rw [hsc]; exact hp₀_gt.le
    · obtain ⟨i, hi, rfl⟩ := hxi; rw [hi_eq_r1 i hi]
    · exact Nat.zero_le _
  let Λ : ColoredPartition id m :=
    { parts := scalePart (r ^ b) q ::ₘ (τ.parts - R)
      parts_pos := fun hx ↦ (Multiset.mem_cons.mp hx).elim
        (fun h ↦ h ▸ ((isNColorPart_def _).mp (hqv.scalePart (pow_pos (by omega) b))).1)
        (fun h ↦ τ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
      parts_color := fun hx ↦ (Multiset.mem_cons.mp hx).elim
        (fun h ↦ h ▸ ((isNColorPart_def _).mp (hqv.scalePart (pow_pos (by omega) b))).2)
        (fun h ↦ τ.parts_color (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
      parts_sum := by
        have hsub := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
          (Multiset.sub_add_cancel hR_le)
        simp only [R, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add,
          Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul,
          scalePart_fst, sum_map_fst_finset_sum, τ.parts_sum] at hsub ⊢
        have hsum_q : (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * (r ^ i * q.1)) =
            (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * r ^ i) * q.1 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have htel : r * (r ^ a * q.1) + (∑ i ∈ Finset.Ico (a + 1) b, (r - 1) * r ^ i) * q.1 =
            r ^ b * q.1 := by
          rw [← pow_eq_mul_pow_add_sum_Ico (by omega : 1 ≤ r) hab]; ring
        rw [hsum_q] at hsub; linarith }
  have hΛ0 : Λ ∈ nColorRepeatedSet 0 r m := by
    rw [mem_nColorRepeatedSet, numRepeatedParts_eq_zero_iff (by omega)]; intro x
    change (scalePart (r ^ b) q ::ₘ (τ.parts - R)).count x < r
    rw [Multiset.count_cons, Multiset.count_sub, count_yangMidRemovedMultiset hinj x]
    by_cases hxb : x = scalePart (r ^ b) q
    · subst hxb
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ hab.ne' (hinj.mp h)), ite_eq_right (by
        rintro ⟨i, hi, h⟩; have := hinj.mp h; rw [Finset.mem_Ico] at hi; omega)]; omega
    · rw [ite_eq_right hxb, add_zero]; split_ifs with hxa hxi
      · subst hxa; rw [hsc]; omega
      · obtain ⟨i, hi, rfl⟩ := hxi; rw [hi_eq_r1 i hi]; omega
      · exact hlt_other x (by rwa [← hsc])
  have hpa_Λ : scalePart (r ^ a) q ∈ Λ.parts := by
    rw [← Multiset.count_pos]; change 0 < (_ ::ₘ (τ.parts - R)).count _
    rw [Multiset.count_cons_of_ne (fun h ↦ hab.ne (hinj.mp h)), Multiset.count_sub,
      count_yangMidRemovedMultiset hinj, ite_eq_left rfl, hsc]; omega
  have hgap_Λ : ∀ i ∈ Finset.Ico (a + 1) b, scalePart (r ^ i) q ∉ Λ.parts := by
    intro i hi; rw [← Multiset.count_eq_zero]; change (_ ::ₘ (τ.parts - R)).count _ = 0
    rw [Multiset.count_cons_of_ne (fun h ↦ by have := hinj.mp h; rw [Finset.mem_Ico] at hi; omega),
      Multiset.count_sub, count_yangMidRemovedMultiset hinj,
      ite_eq_right (fun h ↦ by have := hinj.mp h; rw [Finset.mem_Ico] at hi; omega),
      ite_eq_left ⟨i, hi, rfl⟩, hi_eq_r1 i hi, Nat.sub_self]
  exact ⟨Λ, hΛ0, q, ⟨_, hpa_Λ, rPartCore_scalePart_pow hr hqv hqnd a⟩,
    mem_yangMidBlockSet.mpr ⟨hr, hqv, hqnd, a, b, hab, hpa_Λ, Multiset.mem_cons_self _ _, hgap_Λ,
      by change τ.parts = (_ ::ₘ (τ.parts - R)).erase _ + _ + _
         rw [Multiset.erase_cons_head, add_assoc]; exact (Multiset.sub_add_cancel hR_le).symm⟩⟩

/-- **Second $n$-color Beck-type identity at $j = 0$**: for all `r ≥ 2` and `m ≥ 0`,
$$\sum_{\lambda \in \mathcal{D}_{0,r}(m)} \bar{\ell}(\lambda)
  - \sum_{\lambda \in \mathcal{O}_{0,r}(m)} \bar{\ell}(\lambda) = T_{1,r}(m).$$ -/
theorem second_beck_identity_zero {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet 0 r m, (numDistinctParts Λ : ℤ)) -
      ∑ Λ ∈ nColorDivisibleSet 0 r m, (numDistinctParts Λ : ℤ) =
      (nColorMidMultiplicityTotal 1 r m : ℤ) := by
  have hcov : nColorMidMultiplicityTotal 1 r m =
      ∑ Λ ∈ nColorRepeatedSet 0 r m,
        ∑ q ∈ Λ.parts.toFinset.image (rPartCore r), ((rCoreFiber r q Λ).card - 1) := by
    rw [← card_nColorMidMultiplicityByCount_one_eq r m, ← biUnion_yangMidBlockSet hr m,
      Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hpv := isNColorPart_of_mem_parts (Multiset.mem_toFinset.mp hp)
        exact card_yangMidBlockSet hr hΛ (isNColorPart_rPartCore hr hpv)
          (not_isBothDivisibleBy_rPartCore hr hpv)
      · exact fun q₁ _ q₂ _ hne ↦ disjoint_yangMidBlockSet hΛ hΛ fun h ↦ hne (congrArg Prod.snd h)
    · intro Λ₁ hΛ₁ Λ₂ hΛ₂ hne; dsimp only [Function.onFun]
      rw [Finset.disjoint_biUnion_left]; intro q₁ _
      rw [Finset.disjoint_biUnion_right]; intro q₂ _
      exact disjoint_yangMidBlockSet hΛ₁ hΛ₂ fun h ↦ hne (congrArg Prod.fst h)
  rw [sum_numDistinctParts_repeatedZero_sub_divisibleZero hr m, hcov, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun q hq ↦ by
    rw [Nat.cast_sub (one_le_card_rCoreFiber hq), Nat.cast_one]

end Papers.arxiv_2607_27753
