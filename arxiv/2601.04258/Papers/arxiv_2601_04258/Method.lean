module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Maniyar, "Enumeration of $n$-plexes",
   arXiv:2601.04258v1, https://arxiv.org/abs/2601.04258. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Symmetric
public import Papers.arxiv_2601_04258.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# Palmer's Method for Computing the Cycle Index of $S_p^{(r)}$

This module formalizes Section 2 of Arjun Maniyar, *Enumeration of $n$-plexes*
(`arXiv:2601.04258v1`), deriving the partition-level method for computing the cycle index
$Z(S_p^{(r)})$ of the symmetric $r$-group $S_p^{(r)}$ (`symRGroup p r`) acting on $r$-element
subsets of $\{1, \dots, p\}$ (`Set.powersetCard (Fin p) r`), under standard Lean axioms:

1. **Class-size formula and cycle index of $S_p$**: the partition correspondence `permPartition`,
   the conjugacy-class size $h(j) = p! / \prod_{k=1}^p (k^{j_k} j_k!)$ (`partitionClassSize`),
   agreement with `p! / TauCeti.zPart μ` (`partitionClassSize_eq_div_zPart`) and exact class
   cardinalities (`card_perm_of_partition_eq`, `card_perm_of_permPartition_eq`), and both
   partition-sum forms of $Z(S_p)$ (`cycleIndex_perm_fin_eq_sum_partitionClassSize`,
   `cycleIndex_perm_fin_eq_sum_prod`).
2. **Fixed $r$-subsets, explicit $r = 4$ formula, worked $S_8^{(4)}$ example, and conjugacy
   invariance**: characterization of fixed $r$-subsets as unions of disjoint cycles
   (`fixed_inducedPerm_iff_union_cycles`), the partition-binomial formula for $j_1(\alpha')$
   (`inducedPerm_cycleExponents_one`), the five-term explicit formula for $r = 4$
   (`inducedPerm_four_cycleExponents_one`), the worked example $\alpha = (1)(2\ 3)(4\ 5)(6\ 7\ 8)$
   in $S_8$ (`examplePermS8`, its cycle counts, fixed $4$-subsets
   `{{0, 5, 6, 7}, {1, 2, 3, 4}}`, and $j_1(\alpha') = 2$), and invariance of $j_k(\alpha')$ and
   the cycle monomial of $\alpha'$ across permutations sharing the same cycle partition.
3. **Powers, divisor-sum formula, Palmer's $1/m$ typo disproof, recurrence, and full summation**:
   cycle-length divisibility under $m$-th powers (`pow_apply_eq_self_iff_minimalPeriod_dvd`,
   `pow_apply_eq_self_iff_ncard_sameCycle_dvd`, `card_filter_sameCycle_pow_eq_self`), the
   divisor-sum identity $j_1((\beta')^m) = \sum_{d \mid m} d \, j_d(\beta')$ for $0 < m$
   (`inducedPerm_pow_cycleExponents_one`), the general disproof of Palmer's extraneous $1/m$
   prefactor for $r \le p$ and $2 \le m$ (`palmer_one_div_m_typo_counterexample`), the successive
   recurrence for $j_m(\beta')$ (`inducedPerm_cycleExponents_recurrence`,
   `inducedPerm_cycleExponents_recurrence_rat`), the power cycle-monomial formula
   (`inducedPerm_pow_cycleMonomial`), and the partition-representative and computable Palmer
   expansions of $Z(S_p^{(r)})$ (`cycleIndex_symRGroup_eq_sum_partition`,
   `cycleIndex_symRGroup_eq_palmer`).

## Main declarations

- `Papers.arxiv_2601_04258.permPartition`, `partitionClassSize`,
  `partitionClassSize_eq_div_zPart`, `card_perm_of_partition_eq`,
  `card_perm_of_permPartition_eq`, `cycleIndex_perm_fin_eq_sum_partitionClassSize`,
  `cycleIndex_perm_fin_eq_sum_prod`
- `Papers.arxiv_2601_04258.fixed_inducedPerm_iff_union_cycles`,
  `inducedPerm_cycleExponents_one`, `inducedPerm_four_cycleExponents_one`
- `Papers.arxiv_2601_04258.examplePermS8`, `examplePermS8_cycleExponents`,
  `fixed_powersetCard_four_examplePermS8`, `inducedPerm_four_examplePermS8_cycleExponents_one`
- `Papers.arxiv_2601_04258.inducedPerm_cycleExponents_eq_of_partition_eq`,
  `inducedPerm_cycleMonomial_eq_of_partition_eq`
- `Papers.arxiv_2601_04258.pow_apply_eq_self_iff_minimalPeriod_dvd`,
  `pow_apply_eq_self_iff_ncard_sameCycle_dvd`, `card_filter_sameCycle_pow_eq_self`,
  `inducedPerm_pow_cycleExponents_one`, `palmer_one_div_m_typo_counterexample`,
  `inducedPerm_cycleExponents_recurrence`, `inducedPerm_cycleExponents_recurrence_rat`,
  `inducedPerm_pow_cycleMonomial`, `cycleIndex_symRGroup_eq_sum_partition`,
  `cycleIndex_symRGroup_eq_palmer`

## Source correspondence

Source file: `main.tex` (`arXiv:2601.04258v1`), Section 2:

- `main.tex:101–103` (conjugacy-class weight $h(j) = p! / \prod_k k^{j_k} j_k!$ and partition-sum
  expansion of $Z(S_p)$): `permPartition`, `count_parts_permPartition`,
  `perm_cycleMonomial_eq_of_partition_eq`, `partitionClassSize`, `partitionClassSize_def`,
  `partitionClassSize_eq_div_zPart`, `card_perm_of_partition_eq`,
  `card_perm_of_permPartition_eq`, `cycleIndex_perm_fin_eq_sum_partitionClassSize`,
  `cycleIndex_perm_fin_eq_sum_prod`.
- `main.tex:107–111`, Equation (3): `inducedPerm_cycleExponents_one`.
- `main.tex:112–113` (characterization of fixed $r$-subsets as unions of disjoint cycles and
  worked $p = 8, r = 4$ example $\alpha = (1)(2\ 3)(4\ 5)(6\ 7\ 8)$):
  `fixed_inducedPerm_iff_union_cycles`, `examplePermS8`, `parts_partition_examplePermS8`,
  `examplePermS8_cycleExponents`, `mem_fixed_inducedPerm_four_examplePermS8_iff`,
  `fixed_powersetCard_four_examplePermS8`, `inducedPerm_four_examplePermS8_cycleExponents_one`.
- `main.tex:114–115` (explicit five-term $r = 4$ formula for $j_1(\alpha')$):
  `inducedPerm_four_cycleExponents_one`.
- `main.tex:116` and `main.tex:124` (invariance of $j_k(\alpha')$ and cycle monomials across
  permutations with the same cycle partition):
  `inducedPerm_cycleExponents_eq_of_partition_eq`,
  `inducedPerm_cycleExponents_one_eq_of_partition_eq`,
  `inducedPerm_cycleMonomial_eq_of_partition_eq`.
- `main.tex:118–120` (power compatibility $(\beta^m)' = (\beta')^m$, orbit-length divisibility,
  and splitting of $d$-cycles into $d$ fixed points when $d \mid m$):
  `cycleExponents_inducedPerm_pow`, `pow_apply_eq_self_iff_minimalPeriod_dvd`,
  `pow_apply_eq_self_iff_ncard_sameCycle_dvd`, `card_filter_sameCycle_pow_eq_self`.
- `main.tex:120` Footnote 1 (disproof of Palmer's extraneous $1/m$ prefactor):
  `palmer_one_div_m_typo_counterexample`.
- `main.tex:121–123`, Equation (4):
  `inducedPerm_pow_cycleExponents_one`, `inducedPerm_pow_arg_cycleExponents_one`.
- `main.tex:124–126` (successive recurrence for $j_m(\beta')$, fast power cycle-monomial formula,
  and partition-sum / Palmer computation of $Z(S_p^{(r)})$):
  `sum_properDivisors_le_inducedPerm_pow_one`, `dvd_sub_sum_properDivisors_inducedPerm`,
  `inducedPerm_cycleExponents_recurrence`, `inducedPerm_cycleExponents_recurrence_rat`,
  `inducedPerm_pow_cycleMonomial`, `inducedPerm_pow_arg_cycleMonomial`,
  `exists_perm_fin_permPartition_eq`, `cycleIndex_symRGroup_eq_sum_partition`,
  `cycleIndex_symRGroup_eq_palmer`.

## Formalization Notes

None in Section 2 (Footnote 1 of `main.tex:120` notes a typographical factor $1/m$ in Palmer's
earlier paper, verified false for $r \le p$ and $2 \le m$ by
`palmer_one_div_m_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2601_04258

/-! ### 1. Partition class-size formula $h(j)$ and cycle index of $S_p$ -/

section PartitionClassSize

/-- Bijection between partitions of equal natural numbers preserving the underlying multiset of
parts. -/
private def partitionCastEquiv {m n : ℕ} (h : m = n) : m.Partition ≃ n.Partition where
  toFun μ := ⟨μ.parts, μ.parts_pos, μ.parts_sum.trans h⟩
  invFun ν := ⟨ν.parts, ν.parts_pos, ν.parts_sum.trans h.symm⟩
  left_inv _ := Nat.Partition.ext rfl
  right_inv _ := Nat.Partition.ext rfl

/-- The integer partition of `p` associated with a permutation `α : Equiv.Perm (Fin p)`, whose
parts are the disjoint cycle lengths of `α` (counting fixed points as $1$-cycles). -/
def permPartition {p : ℕ} (α : Equiv.Perm (Fin p)) : p.Partition where
  parts := α.partition.parts
  parts_pos := α.partition.parts_pos
  parts_sum := α.partition.parts_sum.trans (Fintype.card_fin p)

/-- Definitional unfolding of `permPartition α`. -/
theorem permPartition_def {p : ℕ} (α : Equiv.Perm (Fin p)) :
    permPartition α =
      ⟨α.partition.parts, α.partition.parts_pos,
        α.partition.parts_sum.trans (Fintype.card_fin p)⟩ := by rfl

/-- The multiset of parts of `permPartition α` coincides with `α.partition.parts`. -/
@[simp]
theorem permPartition_parts {p : ℕ} (α : Equiv.Perm (Fin p)) :
    (permPartition α).parts = α.partition.parts := by rfl

/-- For every positive integer $k$, the multiplicity of $k$ in `permPartition α` equals the cycle
count $j_k(\alpha)$. -/
theorem count_parts_permPartition {p : ℕ} (α : Equiv.Perm (Fin p)) (k : ℕ+) :
    (permPartition α).parts.count (k : ℕ) = Equiv.Perm.cycleExponents α k := by
  rw [permPartition_parts, Equiv.Perm.cycleExponents_apply]

/-- Two permutations of `Fin p` have the same `permPartition` if and only if they have the same
`Equiv.Perm.partition`. -/
theorem permPartition_eq_iff {p : ℕ} {α₁ α₂ : Equiv.Perm (Fin p)} :
    permPartition α₁ = permPartition α₂ ↔ α₁.partition = α₂.partition := by
  rw [Nat.Partition.ext_iff, Nat.Partition.ext_iff, permPartition_parts, permPartition_parts]

/-- Two permutations on a finite type with the same cycle partition have equal cycle monomials. -/
theorem perm_cycleMonomial_eq_of_partition_eq (R : Type*) [CommSemiring R] {X : Type*}
    [Fintype X] [DecidableEq X] {α₁ α₂ : Equiv.Perm X} (h : α₁.partition = α₂.partition) :
    Equiv.Perm.cycleMonomial R α₁ = Equiv.Perm.cycleMonomial R α₂ :=
  Equiv.Perm.cycleMonomial_eq_of_parts_eq R (congrArg Nat.Partition.parts h)

/-- The conjugacy-class size $h(j) = p! / \prod_{k=1}^p (k^{j_k} \, j_k!)$ counting permutations
in $S_p$ whose cycle structure corresponds to the integer partition $\mu \vdash p$. -/
def partitionClassSize {p : ℕ} (μ : p.Partition) : ℕ :=
  p.factorial / ∏ k ∈ Finset.Icc 1 p, k ^ (μ.parts.count k) * (μ.parts.count k).factorial

/-- Definitional unfolding of `partitionClassSize μ`. -/
theorem partitionClassSize_def {p : ℕ} (μ : p.Partition) :
    partitionClassSize μ =
      p.factorial /
        ∏ k ∈ Finset.Icc 1 p, k ^ (μ.parts.count k) * (μ.parts.count k).factorial := by rfl

/-- The centralizer denominator $\prod_{k=1}^p k^{j_k} \, j_k!$ equals `TauCeti.zPart μ`. -/
theorem prod_Icc_pow_count_mul_factorial_eq_zPart {p : ℕ} (μ : p.Partition) :
    (∏ k ∈ Finset.Icc 1 p, k ^ (μ.parts.count k) * (μ.parts.count k).factorial) =
      TauCeti.zPart μ := by
  symm
  refine TauCeti.zPart_eq_prod_of_subset μ fun k hk ↦ ?_
  have hmem : k ∈ μ.parts := Multiset.mem_toFinset.mp hk
  exact Finset.mem_Icc.mpr ⟨μ.parts_pos hmem, μ.le_of_mem_parts hmem⟩

/-- `partitionClassSize μ` agrees with `p.factorial / TauCeti.zPart μ`. -/
theorem partitionClassSize_eq_div_zPart {p : ℕ} (μ : p.Partition) :
    partitionClassSize μ = p.factorial / TauCeti.zPart μ := by
  rw [partitionClassSize_def, prod_Icc_pow_count_mul_factorial_eq_zPart]

/-- Exact multiplicative relation `partitionClassSize μ * TauCeti.zPart μ = p.factorial` showing
that the denominator in `partitionClassSize μ` divides `p!` without remainder. -/
theorem partitionClassSize_mul_zPart {p : ℕ} (μ : p.Partition) :
    partitionClassSize μ * TauCeti.zPart μ = p.factorial := by
  rw [partitionClassSize_eq_div_zPart]
  exact Nat.div_mul_cancel (TauCeti.zPart_dvd_factorial μ)

/-- Every partition class in $S_p$ is nonempty (`0 < partitionClassSize μ`). -/
theorem partitionClassSize_pos {p : ℕ} (μ : p.Partition) : 0 < partitionClassSize μ := by
  by_contra h
  have hzero : partitionClassSize μ = 0 := Nat.eq_zero_of_not_pos h
  have hfac := partitionClassSize_mul_zPart μ
  rw [hzero, zero_mul] at hfac
  exact p.factorial_ne_zero hfac.symm

/-- The number of permutations in $S_p$ with `Equiv.Perm.partition` equal to $\mu$ is
`partitionClassSize μ`. -/
theorem card_perm_of_partition_eq {p : ℕ} (μ : (Fintype.card (Fin p)).Partition) :
    Nat.card {α : Equiv.Perm (Fin p) // α.partition = μ} = partitionClassSize μ := by
  rw [TauCeti.card_partition_div_zPart μ, partitionClassSize_eq_div_zPart]

/-- The number of permutations in $S_p$ whose partition `permPartition α : p.Partition` equals
$\mu$ is `partitionClassSize μ`. -/
theorem card_perm_of_permPartition_eq {p : ℕ} (μ : p.Partition) :
    Nat.card {α : Equiv.Perm (Fin p) // permPartition α = μ} = partitionClassSize μ := by
  rw [partitionClassSize_eq_div_zPart, ← TauCeti.card_partition_parts_div_zPart_fin p μ]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun α ↦ ?_)
  rw [Nat.Partition.ext_iff, permPartition_parts]

/-- Rational identity `(p.factorial : ℚ)⁻¹ * partitionClassSize μ = (TauCeti.zPart μ)⁻¹`. -/
private theorem inv_factorial_mul_partitionClassSize {p : ℕ} (μ : p.Partition) :
    (p.factorial : ℚ)⁻¹ * (partitionClassSize μ : ℚ) = (TauCeti.zPart μ : ℚ)⁻¹ := by
  have hfac_ne : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hz_ne : (TauCeti.zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  have hmul : (partitionClassSize μ : ℚ) * (TauCeti.zPart μ : ℚ) = (p.factorial : ℚ) := by
    exact_mod_cast partitionClassSize_mul_zPart μ
  rw [inv_mul_eq_iff_eq_mul₀ hfac_ne, eq_comm, mul_inv_eq_iff_eq_mul₀ hz_ne, eq_comm, hmul]

/-- **Cycle index of the symmetric group $S_p$ via class sizes $h(j)$**:
$$Z(S_p) = \frac{1}{p!} \sum_{\mu \vdash p} h(\mu) \prod_{k=1}^p y_k^{j_k(\mu)}.$$ -/
theorem cycleIndex_perm_fin_eq_sum_partitionClassSize (p : ℕ) :
    MulAction.cycleIndex (Equiv.Perm (Fin p)) (Fin p) =
      (p.factorial : ℚ)⁻¹ •
        ∑ μ : p.Partition, (partitionClassSize μ : ℚ) • μ.cycleMonomial ℚ := by
  rw [MulAction.cycleIndex_perm_eq_sum_partition (Fin p), Finset.smul_sum]
  refine Finset.sum_bij (fun μ _ ↦ partitionCastEquiv (Fintype.card_fin p) μ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (partitionCastEquiv (Fintype.card_fin p)).injective h)
    (fun ν _ ↦ ⟨(partitionCastEquiv (Fintype.card_fin p)).symm ν, Finset.mem_univ _,
      (partitionCastEquiv (Fintype.card_fin p)).apply_symm_apply ν⟩)
    fun μ _ ↦ ?_
  have hparts : (partitionCastEquiv (Fintype.card_fin p) μ).parts = μ.parts := rfl
  rw [smul_smul, inv_factorial_mul_partitionClassSize,
    TauCeti.zPart_congr hparts.symm,
    Nat.Partition.cycleMonomial_eq_of_parts_eq ℚ hparts.symm]

/-- **Expanded cycle index of the symmetric group $S_p$**:
$$Z(S_p) = \frac{1}{p!} \sum_{\mu \vdash p}
  \frac{p!}{\prod_{k=1}^p k^{j_k} \, j_k!} \, y_1^{j_1} \cdots y_p^{j_p}.$$ -/
theorem cycleIndex_perm_fin_eq_sum_prod (p : ℕ) :
    MulAction.cycleIndex (Equiv.Perm (Fin p)) (Fin p) =
      (p.factorial : ℚ)⁻¹ •
        ∑ μ : p.Partition,
          ((p.factorial : ℚ) /
              ∏ k ∈ Finset.Icc 1 p,
                (k : ℚ) ^ (μ.parts.count k) * ((μ.parts.count k).factorial : ℚ)) •
            ∏ k ∈ (Finset.Icc 1 p).attach,
              (MvPolynomial.X (Nat.toPNat k.1 (Finset.mem_Icc.mp k.2).1) :
                  MvPolynomial ℕ+ ℚ) ^
                (μ.parts.count k.1) := by
  rw [cycleIndex_perm_fin_eq_sum_partitionClassSize p]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)
  have hdvd :
      (∏ k ∈ Finset.Icc 1 p, k ^ (μ.parts.count k) * (μ.parts.count k).factorial) ∣
        p.factorial := by
    rw [prod_Icc_pow_count_mul_factorial_eq_zPart]
    exact TauCeti.zPart_dvd_factorial μ
  have hpos :
      0 < ∏ k ∈ Finset.Icc 1 p, k ^ (μ.parts.count k) * (μ.parts.count k).factorial := by
    rw [prod_Icc_pow_count_mul_factorial_eq_zPart]
    exact TauCeti.zPart_pos μ
  have hcast :
      (partitionClassSize μ : ℚ) =
        (p.factorial : ℚ) /
          ∏ k ∈ Finset.Icc 1 p,
            (k : ℚ) ^ (μ.parts.count k) * ((μ.parts.count k).factorial : ℚ) := by
    rw [partitionClassSize_def, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hpos.ne')]
    simp [Nat.cast_prod]
  rw [hcast, ← Nat.Partition.cycleMonomial_def]

end PartitionClassSize

/-! ### 2. Fixed $r$-subsets, explicit $r = 4$ formula, worked $S_8^{(4)}$ example, and conjugacy
invariance -/

section FixedSubsets

/-- An $r$-element subset $s \in X^{(r)}$ is fixed by the induced permutation $\alpha'$ if and
only if $s$ is closed under the cycles of $\alpha$ (equivalently, $s$ is a union of disjoint
cycles of $\alpha$ of total length $r$). -/
theorem fixed_inducedPerm_iff_union_cycles {X : Type*} [DecidableEq X] {r : ℕ}
    (α : Equiv.Perm X) (s : Set.powersetCard X r) :
    inducedPerm r α s = s ↔
      ∀ x ∈ (s : Finset X), ∀ y, α.SameCycle x y → y ∈ (s : Finset X) := by
  rw [inducedPerm_apply, Set.powersetCard.smul_eq_self_iff_sameCycle]

/-- **Fixed $r$-subset count formula**: for any $\alpha \in S_p$, the number $j_1(\alpha')$ of
$1$-cycles of the induced permutation $\alpha' \in S_p^{(r)}$ is
$$j_1(\alpha') = \sum_{\nu \vdash r} \prod_{k=1}^r \binom{j_k(\alpha)}{\nu_k}.$$ -/
theorem inducedPerm_cycleExponents_one {p r : ℕ} (α : Equiv.Perm (Fin p)) :
    Equiv.Perm.cycleExponents (inducedPerm r α) 1 =
      ∑ ν : r.Partition, ∏ k ∈ Finset.Icc 1 r,
        if hk : 0 < k then
          (Equiv.Perm.cycleExponents α (Nat.toPNat k hk)).choose (ν.parts.count k)
        else 1 := by
  rw [inducedPerm_def, Equiv.Perm.cycleExponents_powersetCard_one]

/-- Classification of the sorted part lists of integer partitions of `4`. -/
private theorem sort_parts_partition_four (ν : (4 : ℕ).Partition) :
    let L := ν.parts.sort (· ≥ ·)
    L = [4] ∨ L = [3, 1] ∨ L = [2, 2] ∨ L = [2, 1, 1] ∨ L = [1, 1, 1, 1] := by
  intro L
  have hsum : L.sum = 4 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, ν.parts_sum]
  have hpos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦
    ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hsort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  match L with
  | [] => simp at hsum
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inl (by simp [hsum])
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true] at hsort
    have hb : 1 ≤ b := hpos b (by simp)
    rcases show (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil,
      and_true] at hsort
    have hc : 1 ≤ c := hpos c (by simp)
    have habc : a = 2 ∧ b = 1 ∧ c = 1 := by omega
    rcases habc with ⟨rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | [a, b, c, d] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil,
      and_true] at hsort
    have hd : 1 ≤ d := hpos d (by simp)
    have habcd : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    rcases habcd with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | a :: b :: c :: d :: e :: rest =>
    simp only [List.sum_cons] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    have hd := hpos d (by simp)
    have he := hpos e (by simp)
    omega

/-- Explicit partition of `4` built from a positive list summing to `4`. -/
private def mkPartitionFour (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = 4) :
    (4 : ℕ).Partition where
  parts := (L : Multiset ℕ)
  parts_pos hx := hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

/-- **Explicit $r = 4$ fixed-subset formula**: for every permutation $\alpha \in S_p$, the number
$j_1(\alpha')$ of $1$-cycles of $\alpha' \in S_p^{(4)}$ equals
$$\binom{j_1}{4} + \binom{j_1}{2}\binom{j_2}{1} + \binom{j_2}{2} +
  \binom{j_1}{1}\binom{j_3}{1} + \binom{j_4}{1},$$
where $j_k = j_k(\alpha)$ for $k = 1, 2, 3, 4$. -/
theorem inducedPerm_four_cycleExponents_one {p : ℕ} (α : Equiv.Perm (Fin p)) :
    Equiv.Perm.cycleExponents (inducedPerm 4 α) 1 =
      (Equiv.Perm.cycleExponents α 1).choose 4 +
        (Equiv.Perm.cycleExponents α 1).choose 2 *
          (Equiv.Perm.cycleExponents α 2).choose 1 +
        (Equiv.Perm.cycleExponents α 2).choose 2 +
        (Equiv.Perm.cycleExponents α 1).choose 1 *
          (Equiv.Perm.cycleExponents α 3).choose 1 +
        (Equiv.Perm.cycleExponents α 4).choose 1 := by
  classical
  rw [inducedPerm_cycleExponents_one]
  let p4 := mkPartitionFour [4] (by decide) rfl
  let p31 := mkPartitionFour [3, 1] (by decide) rfl
  let p22 := mkPartitionFour [2, 2] (by decide) rfl
  let p211 := mkPartitionFour [2, 1, 1] (by decide) rfl
  let p1111 := mkPartitionFour [1, 1, 1, 1] (by decide) rfl
  have huniv : (Finset.univ : Finset (4 : ℕ).Partition) = {p4, p31, p22, p211, p1111} := by
    ext ν
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hEq : ∀ L : List ℕ, ν.parts.sort (· ≥ ·) = L → ν.parts = (L : Multiset ℕ) :=
      fun L hL ↦ by rw [← hL, Multiset.sort_eq]
    rcases sort_parts_partition_four ν with h | h | h | h | h
    · exact Or.inl (Nat.Partition.ext (hEq [4] h))
    · exact Or.inr (Or.inl (Nat.Partition.ext (hEq [3, 1] h)))
    · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (hEq [2, 2] h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.Partition.ext (hEq [2, 1, 1] h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext (hEq [1, 1, 1, 1] h)))))
  have hne : ∀ {μ₁ μ₂ : (4 : ℕ).Partition} (k : ℕ),
      μ₁.parts.count k ≠ μ₂.parts.count k → μ₁ ≠ μ₂ :=
    fun _ h heq ↦ h (by rw [heq])
  have hp4 : p4 ∉ ({p31, p22, p211, p1111} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 4 (by simp [p4, p31, mkPartitionFour]),
      hne 4 (by simp [p4, p22, mkPartitionFour]),
      hne 4 (by simp [p4, p211, mkPartitionFour]),
      hne 4 (by simp [p4, p1111, mkPartitionFour])⟩
  have hp31 : p31 ∉ ({p22, p211, p1111} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 3 (by simp [p31, p22, mkPartitionFour]),
      hne 3 (by simp [p31, p211, mkPartitionFour]),
      hne 3 (by simp [p31, p1111, mkPartitionFour])⟩
  have hp22 : p22 ∉ ({p211, p1111} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 2 (by simp [p22, p211, mkPartitionFour]),
      hne 2 (by simp [p22, p1111, mkPartitionFour])⟩
  have hp211 : p211 ≠ p1111 := hne 2 (by simp [p211, p1111, mkPartitionFour])
  rw [huniv, Finset.sum_insert hp4, Finset.sum_insert hp31, Finset.sum_insert hp22,
    Finset.sum_pair hp211]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h1 (h : 0 < 1) : Nat.toPNat 1 h = 1 := rfl
  have h2 (h : 0 < 2) : Nat.toPNat 2 h = 2 := rfl
  have h3 (h : 0 < 3) : Nat.toPNat 3 h = 3 := rfl
  have h4 (h : 0 < 4) : Nat.toPNat 4 h = 4 := rfl
  have hprod : ∀ L : List ℕ,
      (∏ k ∈ Finset.Icc 1 4,
        if hk : 0 < k then
          (Equiv.Perm.cycleExponents α (Nat.toPNat k hk)).choose ((L : Multiset ℕ).count k)
        else 1) =
        (Equiv.Perm.cycleExponents α 1).choose (L.count 1) *
          ((Equiv.Perm.cycleExponents α 2).choose (L.count 2) *
            ((Equiv.Perm.cycleExponents α 3).choose (L.count 3) *
              (Equiv.Perm.cycleExponents α 4).choose (L.count 4))) := fun L ↦ by
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    simp only [Nat.zero_lt_one, show 0 < 2 from by decide, show 0 < 3 from by decide,
      show 0 < 4 from by decide, ↓reduceDIte, h1, h2, h3, h4, Multiset.coe_count]
  dsimp only [p4, p31, p22, p211, p1111, mkPartitionFour]
  rw [hprod [4], hprod [3, 1], hprod [2, 2], hprod [2, 1, 1], hprod [1, 1, 1, 1]]
  simp only [List.count_cons, List.count_nil, beq_self_eq_true,
    show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    show (4 == 3) = false from rfl, show (3 == 1) = false from rfl,
    show (3 == 2) = false from rfl, show (3 == 4) = false from rfl,
    show (2 == 1) = false from rfl, show (2 == 3) = false from rfl,
    show (2 == 4) = false from rfl, show (1 == 2) = false from rfl,
    show (1 == 3) = false from rfl, show (1 == 4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.choose_zero_right]
  ring

/-- Worked example permutation $\alpha = (1)(2\ 3)(4\ 5)(6\ 7\ 8)$ in $S_8$, represented on
`Fin 8` ($0$-indexed) as fixing $0$, swapping $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$,
and cycling $5 \mapsto 6 \mapsto 7 \mapsto 5$. -/
def examplePermS8 : Equiv.Perm (Fin 8) :=
  Equiv.swap 1 2 * Equiv.swap 3 4 * (Equiv.swap 5 6 * Equiv.swap 6 7)

/-- Definitional unfolding of `examplePermS8`. -/
theorem examplePermS8_def :
    examplePermS8 =
      Equiv.swap 1 2 * Equiv.swap 3 4 * (Equiv.swap 5 6 * Equiv.swap 6 7) := by rfl

/-- Pointwise values of `examplePermS8` confirming the disjoint cycle action
$(0)(1\ 2)(3\ 4)(5\ 6\ 7)$ on `Fin 8`. -/
theorem examplePermS8_values :
    examplePermS8 0 = 0 ∧
      examplePermS8 1 = 2 ∧ examplePermS8 2 = 1 ∧
      examplePermS8 3 = 4 ∧ examplePermS8 4 = 3 ∧
      examplePermS8 5 = 6 ∧ examplePermS8 6 = 7 ∧ examplePermS8 7 = 5 := by
  decide

/-- The $3$-cycle factor $(5\ 6\ 7)$ of `examplePermS8` is a cycle of length `3`. -/
private theorem cycleType_threeCycle_fin8 :
    (Equiv.swap (5 : Fin 8) 6 * Equiv.swap (6 : Fin 8) 7).cycleType = {3} := by
  let c : Equiv.Perm (Fin 8) := Equiv.swap 5 6 * Equiv.swap 6 7
  have hsupp : c.support = {5, 6, 7} := by
    ext x
    fin_cases x <;> decide
  have hcard : c.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hcyc : c.IsCycle := by
    refine ⟨5, by decide, fun y hy ↦ ?_⟩
    fin_cases y
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  rw [hcyc.cycleType, hcard]

/-- The full cycle-length multiset of `examplePermS8` is `{1, 2, 2, 3}`. -/
theorem parts_partition_examplePermS8 :
    examplePermS8.partition.parts = ({1, 2, 2, 3} : Multiset ℕ) := by
  let c12 : Equiv.Perm (Fin 8) := Equiv.swap 1 2
  let c34 : Equiv.Perm (Fin 8) := Equiv.swap 3 4
  let c567 : Equiv.Perm (Fin 8) := Equiv.swap 5 6 * Equiv.swap 6 7
  have hd12 : Equiv.Perm.Disjoint c12 c34 := fun x ↦ by fin_cases x <;> decide
  have hd123 : Equiv.Perm.Disjoint (c12 * c34) c567 := fun x ↦ by fin_cases x <;> decide
  have hct : examplePermS8.cycleType = {2, 2, 3} := by
    rw [examplePermS8_def, Equiv.Perm.Disjoint.cycleType_mul hd123,
      Equiv.Perm.Disjoint.cycleType_mul hd12,
      (Equiv.Perm.isCycle_swap (by decide : (1 : Fin 8) ≠ 2)).cycleType,
      Equiv.Perm.card_support_swap (by decide : (1 : Fin 8) ≠ 2),
      (Equiv.Perm.isCycle_swap (by decide : (3 : Fin 8) ≠ 4)).cycleType,
      Equiv.Perm.card_support_swap (by decide : (3 : Fin 8) ≠ 4),
      cycleType_threeCycle_fin8]
    rfl
  have hscard : examplePermS8.support.card = 7 := by
    rw [← Equiv.Perm.sum_cycleType, hct]
    rfl
  rw [Equiv.Perm.parts_partition, hct, Fintype.card_fin, hscard]
  change ({2, 2, 3} : Multiset ℕ) + ({1} : Multiset ℕ) = {1, 2, 2, 3}
  rw [add_comm]
  rfl

/-- Cycle counts of `examplePermS8`: $j_1 = 1$, $j_2 = 2$, $j_3 = 1$, and $j_4 = 0$. -/
theorem examplePermS8_cycleExponents :
    Equiv.Perm.cycleExponents examplePermS8 1 = 1 ∧
      Equiv.Perm.cycleExponents examplePermS8 2 = 2 ∧
      Equiv.Perm.cycleExponents examplePermS8 3 = 1 ∧
      Equiv.Perm.cycleExponents examplePermS8 4 = 0 := by
  have hparts : examplePermS8.partition.parts = ([1, 2, 2, 3] : Multiset ℕ) :=
    parts_partition_examplePermS8
  simp only [Equiv.Perm.cycleExponents_apply, hparts, PNat.val_ofNat, Multiset.coe_count]
  decide

/-- A $4$-subset $s$ of `Fin 8` is fixed by `inducedPerm 4 examplePermS8` if and only if its
underlying finset is `{0, 5, 6, 7}` ($1$-indexed $\{1, 6, 7, 8\}$, union of the $1$-cycle and the
$3$-cycle) or `{1, 2, 3, 4}` ($1$-indexed $\{2, 3, 4, 5\}$, union of the two $2$-cycles). -/
theorem mem_fixed_inducedPerm_four_examplePermS8_iff (s : Set.powersetCard (Fin 8) 4) :
    inducedPerm 4 examplePermS8 s = s ↔
      (s : Finset (Fin 8)) = {0, 5, 6, 7} ∨ (s : Finset (Fin 8)) = {1, 2, 3, 4} := by
  rw [Subtype.ext_iff, coe_inducedPerm_apply]
  set S : Finset (Fin 8) := (s : Finset (Fin 8))
  have hcard : S.card = 4 := Set.powersetCard.mem_iff.mp s.2
  rcases examplePermS8_values with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
  constructor
  · intro himg
    have hmem : ∀ x : Fin 8, x ∈ S → examplePermS8 x ∈ S := fun x hx ↦
      himg ▸ Finset.mem_image_of_mem examplePermS8 hx
    have h12 : (1 : Fin 8) ∈ S ↔ (2 : Fin 8) ∈ S :=
      ⟨fun h ↦ hv1 ▸ hmem 1 h, fun h ↦ hv2 ▸ hmem 2 h⟩
    have h34 : (3 : Fin 8) ∈ S ↔ (4 : Fin 8) ∈ S :=
      ⟨fun h ↦ hv3 ▸ hmem 3 h, fun h ↦ hv4 ▸ hmem 4 h⟩
    have h56 : (5 : Fin 8) ∈ S ↔ (6 : Fin 8) ∈ S :=
      ⟨fun h ↦ hv5 ▸ hmem 5 h, fun h ↦ hv7 ▸ hmem 7 (hv6 ▸ hmem 6 h)⟩
    have h57 : (5 : Fin 8) ∈ S ↔ (7 : Fin 8) ∈ S :=
      ⟨fun h ↦ hv6 ▸ hmem 6 (hv5 ▸ hmem 5 h), fun h ↦ hv7 ▸ hmem 7 h⟩
    have hScard : S.card = ∑ i : Fin 8, if i ∈ S then 1 else 0 := by simp
    rw [hScard, Fin.sum_univ_eight] at hcard
    simp only [← h12, ← h34, ← h56, ← h57] at hcard
    by_cases b0 : (0 : Fin 8) ∈ S <;>
      by_cases b1 : (1 : Fin 8) ∈ S <;>
      by_cases b3 : (3 : Fin 8) ∈ S <;>
      by_cases b5 : (5 : Fin 8) ∈ S
    all_goals
      simp only [b0, b1, b3, b5, ↓reduceIte] at hcard
      try omega
    · left
      ext x
      fin_cases x <;> simp [b0, b1, b3, b5, ← h12, ← h34, ← h56, ← h57]
    · right
      ext x
      fin_cases x <;> simp [b0, b1, b3, b5, ← h12, ← h34, ← h56, ← h57]
  · rintro (hS | hS) <;> rw [hS] <;> ext x <;>
      fin_cases x <;> simp [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]

/-- The finset of $4$-element subsets of `Fin 8` fixed by `inducedPerm 4 examplePermS8` has
underlying finset images equal to `{{0, 5, 6, 7}, {1, 2, 3, 4}}`. -/
theorem fixed_powersetCard_four_examplePermS8 :
    ((Finset.univ : Finset (Set.powersetCard (Fin 8) 4)).filter
        fun s ↦ inducedPerm 4 examplePermS8 s = s).image Subtype.val =
      {{0, 5, 6, 7}, {1, 2, 3, 4}} := by
  have hc1 : ({0, 5, 6, 7} : Finset (Fin 8)) ∈ Set.powersetCard (Fin 8) 4 := by
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hc2 : ({1, 2, 3, 4} : Finset (Fin 8)) ∈ Set.powersetCard (Fin 8) 4 := by
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  ext t
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_fixed_inducedPerm_four_examplePermS8_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h
  · rintro (rfl | rfl)
    · exact ⟨⟨{0, 5, 6, 7}, hc1⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨{1, 2, 3, 4}, hc2⟩, Or.inr rfl, rfl⟩

/-- The induced permutation `inducedPerm 4 examplePermS8` in $S_8^{(4)}$ has exactly
$j_1(\alpha') = 2$ fixed $4$-subsets. -/
theorem inducedPerm_four_examplePermS8_cycleExponents_one :
    Equiv.Perm.cycleExponents (inducedPerm 4 examplePermS8) 1 = 2 := by
  rcases examplePermS8_cycleExponents with ⟨hj1, hj2, hj3, hj4⟩
  rw [inducedPerm_four_cycleExponents_one, hj1, hj2, hj3, hj4]
  decide

/-- **Cycle-structure invariance of $j_k(\alpha')$**: if two permutations $\alpha_1, \alpha_2$
have the same cycle partition, then their induced subset permutations $\alpha_1', \alpha_2'$ have
identical cycle counts $j_k(\alpha_1') = j_k(\alpha_2')$ for every $k \in \mathbb{N}_+$. -/
theorem inducedPerm_cycleExponents_eq_of_partition_eq {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} {α₁ α₂ : Equiv.Perm X} (h : α₁.partition = α₂.partition) (k : ℕ+) :
    Equiv.Perm.cycleExponents (inducedPerm r α₁) k =
      Equiv.Perm.cycleExponents (inducedPerm r α₂) k := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr h.symm)
  rw [inducedPerm_conj, Equiv.Perm.cycleExponents_conj]

/-- Specialization of cycle-structure invariance to fixed $r$-subsets: if $\alpha_1$ and
$\alpha_2$ have the same cycle partition, then $j_1(\alpha_1') = j_1(\alpha_2')$. -/
theorem inducedPerm_cycleExponents_one_eq_of_partition_eq {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} {α₁ α₂ : Equiv.Perm X} (h : α₁.partition = α₂.partition) :
    Equiv.Perm.cycleExponents (inducedPerm r α₁) 1 =
      Equiv.Perm.cycleExponents (inducedPerm r α₂) 1 :=
  inducedPerm_cycleExponents_eq_of_partition_eq h 1

/-- **Cycle-structure invariance of cycle monomials**: if $\alpha_1$ and $\alpha_2$ have the same
cycle partition, then their induced subset permutations $\alpha_1'$ and $\alpha_2'$ contribute
the same cycle monomial to $Z(S_p^{(r)})$. -/
theorem inducedPerm_cycleMonomial_eq_of_partition_eq (R : Type*) [CommSemiring R]
    {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} {α₁ α₂ : Equiv.Perm X}
    (h : α₁.partition = α₂.partition) :
    Equiv.Perm.cycleMonomial R (inducedPerm r α₁) =
      Equiv.Perm.cycleMonomial R (inducedPerm r α₂) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr h.symm)
  rw [inducedPerm_conj, Equiv.Perm.cycleMonomial_conj]

end FixedSubsets

/-! ### 3. Powers, divisor-sum formula, Palmer's $1/m$ typo disproof, recurrence, and full
partition summation -/

section PowersAndMethod

/-- Power compatibility $(\beta^m)' = (\beta')^m$ at the level of cycle-exponent vectors. -/
theorem cycleExponents_inducedPerm_pow {X : Type*} [Fintype X] [DecidableEq X]
    (r : ℕ) (β : Equiv.Perm X) (m : ℕ) :
    Equiv.Perm.cycleExponents (inducedPerm r (β ^ m)) =
      Equiv.Perm.cycleExponents (inducedPerm r β ^ m) := by
  rw [inducedPerm_pow]

/-- Raising a permutation $\tau$ to the $m$-th power fixes an element $x$ if and only if the
minimal period (cycle length) of $x$ under $\tau$ divides $m$. -/
theorem pow_apply_eq_self_iff_minimalPeriod_dvd {Y : Type*} (τ : Equiv.Perm Y) (x : Y)
    (m : ℕ) :
    (τ ^ m) x = x ↔ Function.minimalPeriod τ x ∣ m := by
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- Raising a permutation $\tau$ to the $m$-th power fixes $x$ if and only if the size of the
`SameCycle`-orbit of $x$ divides $m$. -/
theorem pow_apply_eq_self_iff_ncard_sameCycle_dvd {Y : Type*} (τ : Equiv.Perm Y) (x : Y)
    (m : ℕ) :
    (τ ^ m) x = x ↔ {y : Y | τ.SameCycle x y}.ncard ∣ m := by
  rw [Equiv.Perm.ncard_setOf_sameCycle, pow_apply_eq_self_iff_minimalPeriod_dvd]

/-- Each $d$-cycle of a permutation $\tau$ on a finite type contributes $d$ fixed points
($1$-cycles) to $\tau^m$ if $d \mid m$, and $0$ fixed points otherwise. -/
theorem card_filter_sameCycle_pow_eq_self {Y : Type*} [Fintype Y] [DecidableEq Y]
    (τ : Equiv.Perm Y) (x : Y) (m : ℕ) :
    (Finset.univ.filter fun y : Y ↦ τ.SameCycle x y ∧ (τ ^ m) y = y).card =
      if (Finset.univ.filter (τ.SameCycle x)).card ∣ m then
        (Finset.univ.filter (τ.SameCycle x)).card
      else 0 := by
  have hcard_eq : ∀ y : Y, τ.SameCycle x y →
      (Finset.univ.filter (τ.SameCycle x)).card = Function.minimalPeriod τ y := fun y hxy ↦ by
    rw [← hxy.minimalPeriod_eq, ← Equiv.Perm.ncard_setOf_sameCycle τ x,
      ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp
  by_cases hdvd : (Finset.univ.filter (τ.SameCycle x)).card ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
    refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hxy
    rw [pow_apply_eq_self_iff_minimalPeriod_dvd, ← hcard_eq y hxy]
    exact hdvd
  · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro y - ⟨hxy, hfix⟩
    rw [pow_apply_eq_self_iff_minimalPeriod_dvd, ← hcard_eq y hxy] at hfix
    exact hdvd hfix

/-- **Divisor-sum formula for $j_1((\beta')^m)$**: for $0 < m$ and $\beta \in S_p$,
$$j_1((\beta')^m) = \sum_{d \mid m} d \, j_d(\beta').$$ -/
theorem inducedPerm_pow_cycleExponents_one {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 =
      ∑ d ∈ m.divisors,
        if hd : 0 < d then
          d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
        else 0 :=
  Equiv.Perm.cycleExponents_pow_one_eq_sum_divisors (inducedPerm r β) hm

/-- Divisor-sum formula written in terms of the induced permutation $(\beta^m)'$ of $\beta^m$. -/
theorem inducedPerm_pow_arg_cycleExponents_one {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    Equiv.Perm.cycleExponents (inducedPerm r (β ^ m)) 1 =
      ∑ d ∈ m.divisors,
        if hd : 0 < d then
          d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
        else 0 := by
  rw [inducedPerm_pow, inducedPerm_pow_cycleExponents_one hm β]

/-- **Disproof of Palmer's $1/m$ prefactor typo**: for every $p, r, m \in \mathbb{N}$ with
$r \le p$ and $2 \le m$, the identity permutation $\beta = 1 \in S_p$ satisfies
$$j_1((\beta')^m) \neq \frac{1}{m} \sum_{d \mid m} d \, j_d(\beta')$$
over $\mathbb{Q}$, confirming that the $1/m$ factor printed in Palmer's paper is a typographical
error. -/
theorem palmer_one_div_m_typo_counterexample {p r m : ℕ} (hr : r ≤ p) (hm : 2 ≤ m) :
    (Equiv.Perm.cycleExponents
        (inducedPerm r (1 : Equiv.Perm (Fin p)) ^ m) 1 : ℚ) ≠
      (1 / (m : ℚ)) *
        ∑ d ∈ m.divisors,
          if hd : 0 < d then
            (d : ℚ) *
              (Equiv.Perm.cycleExponents
                (inducedPerm r (1 : Equiv.Perm (Fin p))) (Nat.toPNat d hd) : ℚ)
          else 0 := by
  have hm0 : 0 < m := by omega
  let β : Equiv.Perm (Fin p) := 1
  have hsum :
      (∑ d ∈ m.divisors,
          if hd : 0 < d then
            (d : ℚ) *
              (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd) : ℚ)
          else 0) =
        (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) := by
    have hnat := inducedPerm_pow_cycleExponents_one (r := r) hm0 β
    have hcast :
        (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) =
          ∑ d ∈ m.divisors,
            ((if hd : 0 < d then
                d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
              else 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  have hval :
      Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 = p.choose r := by
    simp only [β, inducedPerm_one, one_pow, Equiv.Perm.cycleExponents_one,
      Finsupp.single_eq_same]
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hpos : (0 : ℚ) < (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) := by
    rw [hval]
    exact Nat.cast_pos.mpr (Nat.choose_pos hr)
  intro heq
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hmul : (m : ℚ) * (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) =
      1 * (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) := by
    calc
      (m : ℚ) * (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) =
          (m : ℚ) * ((1 / (m : ℚ)) *
            (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ)) :=
        congrArg ((m : ℚ) * ·) heq
      _ = ((m : ℚ) * (1 / (m : ℚ))) *
            (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) :=
        (mul_assoc _ _ _).symm
      _ = 1 * (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) := by
        rw [one_div, mul_inv_cancel₀ hm_ne]
  have hm1 : (m : ℚ) = 1 := mul_right_cancel₀ hpos.ne' hmul
  have hm1_nat : m = 1 := by exact_mod_cast hm1
  omega

/-- For $0 < m$, the proper-divisor weighted sum $\sum_{d \mid m, d < m} d \, j_d(\beta')$ is at
most $j_1((\beta')^m)$, ensuring no subtraction underflow in the recurrence for $j_m(\beta')$. -/
theorem sum_properDivisors_le_inducedPerm_pow_one {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    (∑ d ∈ m.properDivisors,
        if hd : 0 < d then
          d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
        else 0) ≤
      Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 := by
  rw [Equiv.Perm.cycleExponents_pow_one_eq_mul_add_sum_properDivisors (inducedPerm r β) hm]
  exact Nat.le_add_left _ _

/-- Exact divisibility
$m \mid \bigl(j_1((\beta')^m) - \sum_{d \mid m, d < m} d \, j_d(\beta')\bigr)$ for $0 < m$. -/
theorem dvd_sub_sum_properDivisors_inducedPerm {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    m ∣
      (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 -
        ∑ d ∈ m.properDivisors,
          if hd : 0 < d then
            d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
          else 0) := by
  refine ⟨Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat m hm), ?_⟩
  rw [Equiv.Perm.cycleExponents_pow_one_eq_mul_add_sum_properDivisors (inducedPerm r β) hm,
    Nat.add_sub_cancel]

/-- **Successive recurrence for $j_m(\beta')$**: for $0 < m$ and $\beta \in S_p$,
$$j_m(\beta') =
  \frac{j_1((\beta')^m) - \sum_{d \in m.\mathrm{properDivisors}} d \, j_d(\beta')}{m}.$$ -/
theorem inducedPerm_cycleExponents_recurrence {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat m hm) =
      (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 -
        ∑ d ∈ m.properDivisors,
          if hd : 0 < d then
            d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
          else 0) / m := by
  rw [Equiv.Perm.cycleExponents_pow_one_eq_mul_add_sum_properDivisors (inducedPerm r β) hm,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hm]

/-- Rational field-division form of the successive recurrence for $j_m(\beta')$ (`0 < m`). -/
theorem inducedPerm_cycleExponents_recurrence_rat {p r m : ℕ} (hm : 0 < m)
    (β : Equiv.Perm (Fin p)) :
    (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat m hm) : ℚ) =
      ((Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) -
        ∑ d ∈ m.properDivisors,
          if hd : 0 < d then
            (d : ℚ) *
              (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd) : ℚ)
          else 0) / (m : ℚ) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hident :=
    Equiv.Perm.cycleExponents_pow_one_eq_mul_add_sum_properDivisors (inducedPerm r β) hm
  have hcast :
      (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) =
        (m : ℚ) * (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat m hm) : ℚ) +
          ∑ d ∈ m.properDivisors,
            if hd : 0 < d then
              (d : ℚ) *
                (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd) : ℚ)
            else 0 := by
    have hq :
        (Equiv.Perm.cycleExponents (inducedPerm r β ^ m) 1 : ℚ) =
          (m : ℚ) * (Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat m hm) : ℚ) +
            ∑ d ∈ m.properDivisors,
              ((if hd : 0 < d then
                  d * Equiv.Perm.cycleExponents (inducedPerm r β) (Nat.toPNat d hd)
                else 0 : ℕ) : ℚ) := by
      exact_mod_cast hident
    rw [hq]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  rw [hcast, add_sub_cancel_right, mul_div_cancel_left₀ _ hm_ne]

/-- **Power cycle-monomial contribution formula**: if $\beta' \in S_p^{(r)}$ has cycle counts
$j_k = j_k(\beta')$, then the cycle monomial contributed by $(\beta')^m$ is
$$\prod_k y_{k / \gcd(m, k)}^{\gcd(m, k) \, j_k(\beta')}.$$ -/
theorem inducedPerm_pow_cycleMonomial (R : Type*) [CommSemiring R] {p r : ℕ}
    (β : Equiv.Perm (Fin p)) (m : ℕ) :
    Equiv.Perm.cycleMonomial R (inducedPerm r β ^ m) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card (Set.powersetCard (Fin p) r))).attach,
        (MvPolynomial.X (Nat.toPNat (k.1 / Nat.gcd m k.1)
          (Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp k.2).1 (Nat.gcd_dvd_right m k.1))
            (Nat.gcd_pos_of_pos_right m (Finset.mem_Icc.mp k.2).1))) : MvPolynomial ℕ+ R) ^
          (Nat.gcd m k.1 *
            Equiv.Perm.cycleExponents (inducedPerm r β)
              (Nat.toPNat k.1 (Finset.mem_Icc.mp k.2).1)) := by
  rw [Equiv.Perm.cycleMonomial_pow R (inducedPerm r β) m]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Equiv.Perm.cycleExponents_apply]
  rfl

/-- Power cycle-monomial contribution formula expressed directly for $(\beta^m)'$. -/
theorem inducedPerm_pow_arg_cycleMonomial (R : Type*) [CommSemiring R] {p r : ℕ}
    (β : Equiv.Perm (Fin p)) (m : ℕ) :
    Equiv.Perm.cycleMonomial R (inducedPerm r (β ^ m)) =
      ∏ k ∈ (Finset.Icc 1 (Fintype.card (Set.powersetCard (Fin p) r))).attach,
        (MvPolynomial.X (Nat.toPNat (k.1 / Nat.gcd m k.1)
          (Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp k.2).1 (Nat.gcd_dvd_right m k.1))
            (Nat.gcd_pos_of_pos_right m (Finset.mem_Icc.mp k.2).1))) : MvPolynomial ℕ+ R) ^
          (Nat.gcd m k.1 *
            Equiv.Perm.cycleExponents (inducedPerm r β)
              (Nat.toPNat k.1 (Finset.mem_Icc.mp k.2).1)) := by
  rw [inducedPerm_pow, inducedPerm_pow_cycleMonomial]

/-- Every partition $\mu \vdash p$ admits a representative permutation $\beta \in S_p$ with
`permPartition β = μ` (non-vacuity of partition-representative choices). -/
theorem exists_perm_fin_permPartition_eq (p : ℕ) :
    ∃ rep : p.Partition → Equiv.Perm (Fin p), ∀ μ : p.Partition, permPartition (rep μ) = μ := by
  classical
  refine ⟨fun μ ↦ (TauCeti.exists_perm_partition_eq (α := Fin p)
      ((partitionCastEquiv (Fintype.card_fin p)).symm μ)).choose, fun μ ↦ ?_⟩
  have hspec :=
    (TauCeti.exists_perm_partition_eq (α := Fin p)
      ((partitionCastEquiv (Fintype.card_fin p)).symm μ)).choose_spec
  ext : 1
  rw [permPartition_parts, hspec]
  rfl

/-- **Partition-representative expansion of $Z(S_p^{(r)})$**: given one representative permutation
`rep μ` in $S_p$ for each integer partition $\mu \vdash p$, the cycle index of $S_p^{(r)}$ equals
$$Z(S_p^{(r)}) = \sum_{\mu \vdash p} \frac{h(\mu)}{p!} \, M_{(\mathrm{rep}\,\mu)'}(y).$$ -/
theorem cycleIndex_symRGroup_eq_sum_partition (p r : ℕ)
    (rep : p.Partition → Equiv.Perm (Fin p))
    (hrep : ∀ μ : p.Partition, permPartition (rep μ) = μ) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      ∑ μ : p.Partition,
        ((partitionClassSize μ : ℚ) / (p.factorial : ℚ)) •
          Equiv.Perm.cycleMonomial ℚ (inducedPerm r (rep μ)) := by
  let rep' : (Fintype.card (Fin p)).Partition → Equiv.Perm (Fin p) :=
    fun μ ↦ rep (partitionCastEquiv (Fintype.card_fin p) μ)
  have hrep' : ∀ μ, (rep' μ).partition = μ := fun μ ↦ by
    apply Nat.Partition.ext
    have h := congrArg Nat.Partition.parts (hrep (partitionCastEquiv (Fintype.card_fin p) μ))
    rw [permPartition_parts] at h
    exact h
  rw [cycleIndex_symRGroup_eq,
    MulAction.cycleIndex_perm_powersetCard_eq_sum_partition (Fin p) r rep' hrep']
  refine Finset.sum_bij (fun μ _ ↦ partitionCastEquiv (Fintype.card_fin p) μ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (partitionCastEquiv (Fintype.card_fin p)).injective h)
    (fun ν _ ↦ ⟨(partitionCastEquiv (Fintype.card_fin p)).symm ν, Finset.mem_univ _,
      (partitionCastEquiv (Fintype.card_fin p)).apply_symm_apply ν⟩)
    fun μ _ ↦ ?_
  have hparts : (partitionCastEquiv (Fintype.card_fin p) μ).parts = μ.parts := rfl
  have hdiv :
      (partitionClassSize (partitionCastEquiv (Fintype.card_fin p) μ) : ℚ) /
          (p.factorial : ℚ) =
        (TauCeti.zPart μ : ℚ)⁻¹ := by
    rw [div_eq_inv_mul, inv_factorial_mul_partitionClassSize, TauCeti.zPart_congr hparts]
  rw [hdiv, ← inducedPerm_def]

/-- Scalar-factored form $(p!)^{-1} \sum_{\mu \vdash p} h(\mu) \, M_{(\mathrm{rep}\,\mu)'}(y)$ of
`cycleIndex_symRGroup_eq_sum_partition`. -/
theorem cycleIndex_symRGroup_eq_inv_factorial_smul_sum_partition (p r : ℕ)
    (rep : p.Partition → Equiv.Perm (Fin p))
    (hrep : ∀ μ : p.Partition, permPartition (rep μ) = μ) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      (p.factorial : ℚ)⁻¹ •
        ∑ μ : p.Partition,
          (partitionClassSize μ : ℚ) •
            Equiv.Perm.cycleMonomial ℚ (inducedPerm r (rep μ)) := by
  rw [cycleIndex_symRGroup_eq_sum_partition p r rep hrep, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul, div_eq_inv_mul]

/-- **Equivalence with Palmer's computable partition evaluator**: the cycle index of the symmetric
$r$-group $S_p^{(r)}$ acting on `Set.powersetCard (Fin p) r` equals
`MulAction.palmerCycleIndex p r`. -/
theorem cycleIndex_symRGroup_eq_palmer (p r : ℕ) :
    MulAction.cycleIndex (symRGroup p r) (Set.powersetCard (Fin p) r) =
      MulAction.palmerCycleIndex p r := by
  rw [cycleIndex_symRGroup_eq,
    MulAction.cycleIndex_perm_powersetCard_eq_palmer (Fin p) (Fintype.card_fin p) r]

end PowersAndMethod

end Papers.arxiv_2601_04258
