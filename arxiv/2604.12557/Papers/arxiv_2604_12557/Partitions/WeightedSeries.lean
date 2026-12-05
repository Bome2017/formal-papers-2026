module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.Summation
public import Papers.arxiv_2604_12557.Partitions.Defs

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Weighted Missing-Integer Generating Functions and Analytic Fiber Engine

Unified largest-part fiber summation and analytic generating-function engine for weighted partition
sums `\sum_{n \ge 0} \sum_{p \in \mathcal{P}(n)} \alpha^{\nu(p)} w^{\mathrm{missing}_j(p)} q^n`
over `\alpha, w, q \in \mathbb{C}` with `‖q‖ < 1` and `‖w * q‖ < 1`, specializing to unrestricted
partitions (`\alpha = 1`) in Section 2 and overpartitions (`\alpha = 2`) in Section 3.

## Main declarations

- `Papers.arxiv_2604_12557.weightedMissingCount`,
  `Papers.arxiv_2604_12557.weightedMissingOneCoeff`: weighted
  partition counts `\sum_{p \in \mathcal{P}(n)} \alpha^{\nu(p)} w^{\mathrm{missing}_j(p)}` and
  linear `w`-coefficients.
- `Papers.arxiv_2604_12557.partitionLargestFiberEquiv`,
  `Papers.arxiv_2604_12557.posPartitionFiberEquiv`: exact
  bijections decomposing positive-sum partitions by largest part `m + 1` into `(Fin m → ℕ) × ℕ`.
- `Papers.arxiv_2604_12557.summable_weightedMissingCount`,
  `Papers.arxiv_2604_12557.tsum_pnat_weightedMissingCount_eq`: absolute convergence on `‖q‖ < 1`,
  `‖w * q‖ < 1` and unified generating function for `j ≥ 1`.
- `Papers.arxiv_2604_12557.tsum_weightedMissingCount_one`,
  `Papers.arxiv_2604_12557.tsum_pnat_weightedMissingCount_one`: `j = 1` closed-form ratio
  `((w - α)q; q)_∞ / (wq; q)_∞` for all `w` with `‖w * q‖ < 1`.
- `Papers.arxiv_2604_12557.hasSum_weightedMissingOneCoeff`,
  `Papers.arxiv_2604_12557.tsum_weightedMissingOneCoeff`: termwise `w`-differentiation at `w = 0`.

## Source correspondence

Supports the analytic generating-function proofs of Theorems 2.1 & 3.1 and Corollaries 2.2–2.5 &
3.2–3.5 in `Missing_integers_BES.tex` (`arXiv:2604.12557`).

## Formalization Notes

None in this module (unified analytic/combinatorial engine).
-/

public section

open scoped Finset BigOperators

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### Weighted Counts and Largest-Part Fiber Bijections -/

/-- Weighted missing-integer count
`\sum_{p \in \mathcal{P}(n)} \alpha^{\nu(p)} w^{\mathrm{missing}_j(p)}` over all `p`. -/
@[expose] noncomputable def weightedMissingCount (α w : ℂ) (j n : ℕ) : ℂ :=
  ∑ p : Nat.Partition n, α ^ p.numDistinctParts * w ^ missingCount p j

/-- Definitional unfolding of `Papers.arxiv_2604_12557.weightedMissingCount`. -/
theorem weightedMissingCount_def (α w : ℂ) (j n : ℕ) :
    weightedMissingCount α w j n =
      ∑ p : Nat.Partition n, α ^ p.numDistinctParts * w ^ missingCount p j := rfl

@[simp]
theorem weightedMissingCount_zero (α w : ℂ) (j : ℕ) : weightedMissingCount α w j 0 = 1 := by
  rw [weightedMissingCount_def]
  have hu : (Finset.univ : Finset (Nat.Partition 0)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  rw [hu, Finset.sum_singleton]
  simp

/-- Weighted count of partitions of `n` having exactly one missing integer `≥ 1`. -/
@[expose] noncomputable def weightedMissingOneCoeff (α : ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = 1),
    α ^ p.numDistinctParts

/-- Definitional unfolding of `Papers.arxiv_2604_12557.weightedMissingOneCoeff`. -/
theorem weightedMissingOneCoeff_def (α : ℂ) (n : ℕ) :
    weightedMissingOneCoeff α n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = 1),
        α ^ p.numDistinctParts := rfl

@[simp]
theorem weightedMissingOneCoeff_zero (α : ℂ) : weightedMissingOneCoeff α 0 = 0 := by
  rw [weightedMissingOneCoeff_def]
  have hf : (Finset.univ.filter fun p : Nat.Partition 0 ↦ missingCount p 1 = 1) = ∅ := by
    ext p; simp
  rw [hf, Finset.sum_empty]

theorem weightedMissingCount_eq_sum_range (α w : ℂ) (j n : ℕ) :
    weightedMissingCount α w j n =
      ∑ m ∈ Finset.range (n + 1),
        (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p j = m),
          α ^ p.numDistinctParts) * w ^ m := by
  rw [weightedMissingCount_def]
  have hbound : ∀ p ∈ (Finset.univ : Finset (Nat.Partition n)),
      missingCount p j ∈ Finset.range (n + 1) := by
    intro p _
    rw [Finset.mem_range]
    have h1 := missingCount_le_largestPart_sub p j
    have h2 := p.largestPart_le
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hbound]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

private theorem multiset_count_sum_replicate {m : ℕ} (f : Fin m → ℕ) (a : ℕ) :
    (∑ i : Fin m, Multiset.replicate (f i) (i.1 + 1)).count a =
      ∑ i : Fin m, if i.1 + 1 = a then f i else 0 := by
  let cntHom : Multiset ℕ →+ ℕ := Multiset.countAddMonoidHom a
  change cntHom (∑ i : Fin m, Multiset.replicate (f i) (i.1 + 1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Multiset.replicate (f i) (i.1 + 1)).count a = _
  by_cases h : i.1 + 1 = a
  · subst h; simp
  · rw [Multiset.count_replicate]

private theorem multiset_sum_sum_replicate {m : ℕ} (f : Fin m → ℕ) :
    (∑ i : Fin m, Multiset.replicate (f i) (i.1 + 1)).sum = ∑ i : Fin m, (i.1 + 1) * f i := by
  let sumHom : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.sum
      map_zero' := Multiset.sum_zero
      map_add' := Multiset.sum_add }
  change sumHom (∑ i : Fin m, Multiset.replicate (f i) (i.1 + 1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Multiset.replicate (f i) (i.1 + 1)).sum = _
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private theorem sigma_partition_ext {m : ℕ}
    {x y : Σ n : ℕ, {p : Nat.Partition n // p.largestPart = m + 1}}
    (h1 : x.1 = y.1) (h2 : x.2.1.parts = y.2.1.parts) : x = y := by
  obtain ⟨n₁, ⟨p₁, _⟩⟩ := x
  obtain ⟨n₂, ⟨p₂, _⟩⟩ := y
  dsimp at h1 h2
  subst h1
  exact congrArg (Sigma.mk n₁) (Subtype.ext (Nat.Partition.ext h2))

private def fiberParts (m : ℕ) (f : Fin m → ℕ) (k : ℕ) : Multiset ℕ :=
  (∑ i : Fin m, Multiset.replicate (f i) (i.1 + 1)) + Multiset.replicate (k + 1) (m + 1)

private def fiberPartition (m : ℕ) (f : Fin m → ℕ) (k : ℕ) :
    Nat.Partition (fiberParts m f k).sum where
  parts := fiberParts m f k
  parts_pos {a} ha := by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rw [← Multiset.count_pos, multiset_count_sum_replicate] at ha
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at ha
    · rw [(Multiset.mem_replicate.mp ha).2]
      exact Nat.succ_pos m
  parts_sum := rfl

private theorem fiberPartition_largestPart (m : ℕ) (f : Fin m → ℕ) (k : ℕ) :
    (fiberPartition m f k).largestPart = m + 1 := by
  rw [largestPart_eq_iff (Nat.succ_pos m)]
  refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)),
    fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.mp ha with ha | ha
  · rw [← Multiset.count_pos, multiset_count_sum_replicate] at ha
    by_contra hgt
    have hz : ∑ i : Fin m, (if i.1 + 1 = a then f i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    omega
  · rw [(Multiset.mem_replicate.mp ha).2]

/-- Bijection between partitions with largest part `m + 1` (summed over all `n : ℕ`) and
multiplicity tuples `(Fin m → ℕ) × ℕ` recording multiplicities of `1, ..., m` and one less than
the multiplicity of `m + 1`. -/
def partitionLargestFiberEquiv (m : ℕ) :
    (Σ n : ℕ, {p : Nat.Partition n // p.largestPart = m + 1}) ≃ (Fin m → ℕ) × ℕ where
  toFun x := (fun i ↦ x.2.1.parts.count (i.1 + 1), x.2.1.parts.count (m + 1) - 1)
  invFun y := ⟨(fiberParts m y.1 y.2).sum,
    ⟨fiberPartition m y.1 y.2, fiberPartition_largestPart m y.1 y.2⟩⟩
  left_inv x := by
    obtain ⟨n, ⟨p, hp⟩⟩ := x
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hp
    have hmem : m + 1 ∈ p.parts := hp ▸ largestPart_mem_parts hn p
    have hcnt : 1 ≤ p.parts.count (m + 1) := Multiset.one_le_count_iff_mem.mpr hmem
    have hparts :
        fiberParts m (fun i ↦ p.parts.count (i.1 + 1)) (p.parts.count (m + 1) - 1) = p.parts := by
      dsimp only [fiberParts]
      ext a
      rw [Multiset.count_add, multiset_count_sum_replicate, Multiset.count_replicate]
      by_cases ha_eq : m + 1 = a
      · subst ha_eq
        have hz : ∑ i : Fin m, (if i.1 + 1 = m + 1 then p.parts.count (i.1 + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
        simp only [hz, ↓reduceIte, zero_add]
        omega
      · rw [ite_eq_right ha_eq, add_zero]
        by_cases hrange : 1 ≤ a ∧ a ≤ m
        · let i₀ : Fin m := ⟨a - 1, by omega⟩
          rw [Finset.sum_eq_single i₀]
          · simp [i₀, Nat.sub_add_cancel hrange.1]
          · intro j _ hj
            refine ite_eq_right fun hjeq ↦ hj (Fin.ext ?_)
            dsimp [i₀]
            omega
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        · have hz : ∑ i : Fin m, (if i.1 + 1 = a then p.parts.count (i.1 + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
          rw [hz]
          symm
          refine Multiset.count_eq_zero_of_notMem fun hamem ↦ ?_
          have hpos := p.parts_pos hamem
          have hle : a ≤ m + 1 := hp ▸ le_largestPart_of_mem hamem
          omega
    have hsum :
        (fiberParts m (fun i ↦ p.parts.count (i.1 + 1)) (p.parts.count (m + 1) - 1)).sum = n := by
      rw [hparts, p.parts_sum]
    exact sigma_partition_ext hsum hparts
  right_inv y := by
    obtain ⟨f, k⟩ := y
    ext i
    · change (fiberParts m f k).count (i.1 + 1) = f i
      rw [fiberParts, Multiset.count_add, multiset_count_sum_replicate, Multiset.count_replicate,
        ite_eq_right (by omega), add_zero, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right fun heq ↦ hj (Fin.ext (by omega))
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · change (fiberParts m f k).count (m + 1) - 1 = k
      rw [fiberParts, Multiset.count_add, multiset_count_sum_replicate, Multiset.count_replicate,
        ite_eq_left rfl]
      have hz : ∑ i : Fin m, (if i.1 + 1 = m + 1 then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
      rw [hz, zero_add, Nat.add_sub_cancel]

private theorem partitionLargestFiberEquiv_symm_parts {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    ((partitionLargestFiberEquiv m).symm y).2.1.parts = fiberParts m y.1 y.2 := rfl

theorem partitionLargestFiberEquiv_symm_fst {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    ((partitionLargestFiberEquiv m).symm y).1 =
      (∑ i : Fin m, (i.1 + 1) * y.1 i) + (m + 1) * (y.2 + 1) := by
  change (fiberParts m y.1 y.2).sum = _
  rw [fiberParts, Multiset.sum_add, multiset_sum_sum_replicate, Multiset.sum_replicate,
    smul_eq_mul, mul_comm]

theorem partitionLargestFiberEquiv_symm_numDistinctParts {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    ((partitionLargestFiberEquiv m).symm y).2.1.numDistinctParts =
      (∑ i : Fin m, if y.1 i = 0 then 0 else 1) + 1 := by
  let p := ((partitionLargestFiberEquiv m).symm y).2.1
  have hp_parts : p.parts = fiberParts m y.1 y.2 := partitionLargestFiberEquiv_symm_parts y
  have hmem_iff :
      ∀ a : ℕ, a ∈ p.parts ↔ a = m + 1 ∨ ∃ i : Fin m, y.1 i ≠ 0 ∧ i.1 + 1 = a := by
    intro a
    rw [hp_parts, fiberParts, Multiset.mem_add, ← Multiset.count_pos,
      multiset_count_sum_replicate, Multiset.mem_replicate]
    constructor
    · rintro (hpos | ⟨_, rfl⟩)
      · right
        by_contra hnone
        push Not at hnone
        have hz : ∑ i : Fin m, (if i.1 + 1 = a then y.1 i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases ha : i.1 + 1 = a
            · have hy0 : y.1 i = 0 := by_contra fun hne ↦ hnone i hne ha
              simp [ha, hy0]
            · simp [ha]
        omega
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hne, rfl⟩)
      · exact Or.inr ⟨by omega, rfl⟩
      · left
        have hle : y.1 i ≤ ∑ j : Fin m, if j.1 + 1 = i.1 + 1 then y.1 j else 0 := by
          simpa using Finset.single_le_sum
            (f := fun j : Fin m ↦ if j.1 + 1 = i.1 + 1 then y.1 j else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
  have hfin : p.parts.toFinset =
      insert (m + 1) ((Finset.univ.filter fun i : Fin m ↦ y.1 i ≠ 0).image fun i ↦ i.1 + 1) := by
    ext a
    rw [Multiset.mem_toFinset, hmem_iff, Finset.mem_insert, Finset.mem_image]
    simp [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnotmem : m + 1 ∉
      (Finset.univ.filter fun i : Fin m ↦ y.1 i ≠ 0).image (fun i : Fin m ↦ i.1 + 1) := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    omega
  rw [numDistinctParts_def, hfin, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega)), Finset.card_filter]
  have hsum : (∑ i : Fin m, if y.1 i ≠ 0 then 1 else 0) =
      ∑ i : Fin m, if y.1 i = 0 then 0 else 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : y.1 i = 0 <;> simp [h]
  rw [hsum]

theorem partitionLargestFiberEquiv_symm_missingCount {m j : ℕ} (y : (Fin m → ℕ) × ℕ) :
    missingCount ((partitionLargestFiberEquiv m).symm y).2.1 j =
      ∑ i : Fin m, if j ≤ i.1 + 1 ∧ y.1 i = 0 then 1 else 0 := by
  let p := ((partitionLargestFiberEquiv m).symm y).2.1
  have hp_parts : p.parts = fiberParts m y.1 y.2 := partitionLargestFiberEquiv_symm_parts y
  have hlp : p.largestPart = m + 1 := ((partitionLargestFiberEquiv m).symm y).2.2
  have hnotmem_iff : ∀ i : Fin m, i.1 + 1 ∉ p.parts ↔ y.1 i = 0 := by
    intro i
    rw [hp_parts, fiberParts, Multiset.mem_add, not_or, ← Multiset.count_pos,
      multiset_count_sum_replicate, Multiset.mem_replicate]
    have hm1 : ¬ (y.2 + 1 ≠ 0 ∧ i.1 + 1 = m + 1) := fun h ↦ by omega
    rw [and_iff_left hm1, not_lt, Nat.le_zero, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; exact ite_eq_right fun heq ↦ hk (Fin.ext (by omega))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfin : missingIntegers p j =
      (Finset.univ.filter fun i : Fin m ↦ j ≤ i.1 + 1 ∧ y.1 i = 0).image fun i ↦ i.1 + 1 := by
    ext a
    rw [mem_missingIntegers, hlp, Finset.mem_image]
    constructor
    · rintro ⟨ha1, haj, halt, hanot⟩
      refine ⟨⟨a - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp; omega
      · rw [← hnotmem_iff ⟨a - 1, by omega⟩]; simpa [Nat.sub_add_cancel ha1] using hanot
      · dsimp; omega
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hj, hy0⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨Nat.succ_pos _, hj, by omega, (hnotmem_iff i).mpr hy0⟩
  rw [missingCount_def, hfin, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega)),
    Finset.card_filter]

/-- Bijection between positive-sum partitions and the sigma over largest parts `m + 1` of
multiplicity tuples `(Fin m → ℕ) × ℕ`. -/
def posPartitionFiberEquiv :
    (Σ n : ℕ+, Nat.Partition n) ≃ Σ m : ℕ, (Fin m → ℕ) × ℕ :=
  let e₁ : (Σ n : ℕ+, Nat.Partition n) ≃
      Σ m : ℕ, Σ n : ℕ, {p : Nat.Partition n // p.largestPart = m + 1} :=
    { toFun x := ⟨x.2.largestPart - 1, x.1.1, x.2, by
        obtain ⟨⟨n, hn⟩, p⟩ := x
        have hpos := largestPart_pos hn p
        dsimp
        omega⟩
      invFun y := ⟨⟨y.2.1, by
        obtain ⟨m, n, ⟨p, hp⟩⟩ := y
        dsimp
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hp⟩, y.2.2.1⟩
      left_inv x := by
        obtain ⟨⟨n, hn⟩, p⟩ := x
        rfl
      right_inv y := by
        obtain ⟨m, n, ⟨p, hp⟩⟩ := y
        dsimp
        have hm : p.largestPart - 1 = m := by omega
        subst hm
        rfl }
  e₁.trans (Equiv.sigmaCongrRight partitionLargestFiberEquiv)

theorem posPartitionFiberEquiv_symm_fst {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    ((posPartitionFiberEquiv.symm ⟨m, y⟩).1 : ℕ) =
      (∑ i : Fin m, (i.1 + 1) * y.1 i) + (m + 1) * (y.2 + 1) := by
  dsimp [posPartitionFiberEquiv]
  exact partitionLargestFiberEquiv_symm_fst y

theorem posPartitionFiberEquiv_symm_numDistinctParts {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    (posPartitionFiberEquiv.symm ⟨m, y⟩).2.numDistinctParts =
      (∑ i : Fin m, if y.1 i = 0 then 0 else 1) + 1 := by
  dsimp [posPartitionFiberEquiv]
  exact partitionLargestFiberEquiv_symm_numDistinctParts y

theorem posPartitionFiberEquiv_symm_missingCount {m j : ℕ} (y : (Fin m → ℕ) × ℕ) :
    missingCount (posPartitionFiberEquiv.symm ⟨m, y⟩).2 j =
      ∑ i : Fin m, if j ≤ i.1 + 1 ∧ y.1 i = 0 then 1 else 0 := by
  dsimp [posPartitionFiberEquiv]
  exact partitionLargestFiberEquiv_symm_missingCount y

theorem partitionLargestFiberEquiv_symm_multGeCount {m k : ℕ} (hk : 1 ≤ k)
    (y : (Fin m → ℕ) × ℕ) :
    multGeCount ((partitionLargestFiberEquiv m).symm y).2.1 k =
      (∑ i : Fin m, if k ≤ y.1 i then 1 else 0) + (if k ≤ y.2 + 1 then 1 else 0) := by
  let p := ((partitionLargestFiberEquiv m).symm y).2.1
  have hp_parts : p.parts = fiberParts m y.1 y.2 := partitionLargestFiberEquiv_symm_parts y
  have hcnt_lt : ∀ i : Fin m, p.parts.count (i.1 + 1) = y.1 i := fun i ↦ by
    rw [hp_parts, fiberParts, Multiset.count_add, multiset_count_sum_replicate,
      Multiset.count_replicate, ite_eq_right (by omega), add_zero, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact ite_eq_right fun heq ↦ hj (Fin.ext (by omega))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcnt_top : p.parts.count (m + 1) = y.2 + 1 := by
    rw [hp_parts, fiberParts, Multiset.count_add, multiset_count_sum_replicate,
      Multiset.count_replicate, ite_eq_left rfl]
    have hz : ∑ i : Fin m, (if i.1 + 1 = m + 1 then y.1 i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    rw [hz, zero_add]
  have hfin : p.parts.toFinset.filter (fun a ↦ k ≤ p.parts.count a) =
      (if k ≤ y.2 + 1 then {m + 1} else ∅) ∪
        (Finset.univ.filter fun i : Fin m ↦ k ≤ y.1 i).image (fun i : Fin m ↦ i.1 + 1) := by
    ext a
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha_mem, ha_cnt⟩
      have ha_pos := p.parts_pos ha_mem
      have ha_le : a ≤ m + 1 := ((partitionLargestFiberEquiv m).symm y).2.2 ▸
        le_largestPart_of_mem ha_mem
      by_cases hatop : a = m + 1
      · subst hatop
        rw [hcnt_top] at ha_cnt
        left
        simp [ha_cnt]
      · right
        refine ⟨⟨a - 1, by omega⟩, ?_, Nat.sub_add_cancel ha_pos⟩
        have hc := hcnt_lt ⟨a - 1, by omega⟩
        dsimp at hc
        rw [Nat.sub_add_cancel ha_pos] at hc
        omega
    · rintro (htop | ⟨i, hi, rfl⟩)
      · split_ifs at htop with hky
        · rw [Finset.mem_singleton] at htop
          subst htop
          refine ⟨Multiset.count_pos.mp (by rw [hcnt_top]; omega), by rw [hcnt_top]; exact hky⟩
        · simp at htop
      · have hc := hcnt_lt i
        refine ⟨Multiset.count_pos.mp (by omega), by omega⟩
  have hdisj : Disjoint (if k ≤ y.2 + 1 then ({m + 1} : Finset ℕ) else ∅)
      ((Finset.univ.filter fun i : Fin m ↦ k ≤ y.1 i).image (fun i : Fin m ↦ i.1 + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_image] at ha2
    obtain ⟨i, _, rfl⟩ := ha2
    split_ifs at ha1 with hky
    · rw [Finset.mem_singleton] at ha1; omega
    · simp at ha1
  change (p.parts.toFinset.filter (fun a ↦ k ≤ p.parts.count a)).card = _
  rw [hfin, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega)), Finset.card_filter,
    add_comm]
  congr 1
  split_ifs <;> simp

theorem posPartitionFiberEquiv_symm_largestPart {m : ℕ} (y : (Fin m → ℕ) × ℕ) :
    (posPartitionFiberEquiv.symm ⟨m, y⟩).2.largestPart = m + 1 := by
  dsimp [posPartitionFiberEquiv]
  exact ((partitionLargestFiberEquiv m).symm y).2.2

theorem posPartitionFiberEquiv_symm_multGeCount {m k : ℕ} (hk : 1 ≤ k)
    (y : (Fin m → ℕ) × ℕ) :
    multGeCount (posPartitionFiberEquiv.symm ⟨m, y⟩).2 k =
      (∑ i : Fin m, if k ≤ y.1 i then 1 else 0) + (if k ≤ y.2 + 1 then 1 else 0) := by
  dsimp [posPartitionFiberEquiv]
  exact partitionLargestFiberEquiv_symm_multGeCount hk y

/-! ### Finite-Product Infinite Sums and Unit-Disc Absolute Convergence -/

private def finSuccPiEquiv (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := Prod.ext rfl rfl

private theorem hasSum_fin_prod_aux : ∀ (m : ℕ) (R : Type) [NormedField R] [CompleteSpace R]
    (g : Fin m → ℕ → R) (S : Fin m → R),
    (∀ i, HasSum (g i) (S i)) → (∀ i, Summable fun c ↦ ‖g i c‖) →
    HasSum (fun f : Fin m → ℕ ↦ ∏ i : Fin m, g i (f i)) (∏ i : Fin m, S i) := by
  intro m
  induction m with
  | zero =>
    intro R _ _ g S _ _
    simp [Finset.univ_eq_empty]
  | succ m ih =>
    intro R _ _ g S hg hgn
    rw [Fin.prod_univ_succ]
    have hrest := ih R (fun i ↦ g i.succ) (fun i ↦ S i.succ)
      (fun i ↦ hg i.succ) (fun i ↦ hgn i.succ)
    have hnorm_rest : Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, g i.succ (f i)‖ := by
      have hpos := ih ℝ (fun i c ↦ ‖g i.succ c‖) (fun i ↦ ∑' c, ‖g i.succ c‖)
        (fun i ↦ (hgn i.succ).hasSum)
        (fun i ↦ (hgn i.succ).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      refine hpos.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun f ↦ ?_
      exact (norm_prod Finset.univ fun i ↦ g i.succ (f i)).le
    have hprod_sum :
        HasSum (fun p : ℕ × (Fin m → ℕ) ↦ g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))
          (S 0 * ∏ i : Fin m, S i.succ) := by
      have hts := tsum_mul_tsum_of_summable_norm (hgn 0) hnorm_rest
      rw [(hg 0).tsum_eq, hrest.tsum_eq] at hts
      exact hts ▸ (summable_mul_of_summable_norm (hgn 0) hnorm_rest).hasSum
    have hcons : ∀ p : ℕ × (Fin m → ℕ),
        g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) =
          ∏ i : Fin (m + 1), g i ((finSuccPiEquiv m).symm p i) := fun p ↦ by
      dsimp [finSuccPiEquiv]
      exact (Fin.prod_univ_succ fun i ↦ g i (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 i)).symm
    exact (finSuccPiEquiv m).symm.hasSum_iff.mp (hprod_sum.congr_fun fun p ↦ (hcons p).symm)

private theorem hasSum_fin_prod {R : Type} [NormedField R] [CompleteSpace R]
    {m : ℕ} {g : Fin m → ℕ → R} {S : Fin m → R}
    (hg : ∀ i, HasSum (g i) (S i)) (hgn : ∀ i, Summable fun c ↦ ‖g i c‖) :
    HasSum (fun f : Fin m → ℕ ↦ ∏ i : Fin m, g i (f i)) (∏ i : Fin m, S i) :=
  hasSum_fin_prod_aux m R g S hg hgn

private def fiberTerm (α w q : ℂ) (j i c : ℕ) : ℂ :=
  if c = 0 then (if j ≤ i then w else 1) else α * (q ^ i) ^ c

private theorem hasSum_fiberTerm (α w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) {j i : ℕ} (hi : 1 ≤ i) :
    HasSum (fiberTerm α w q j i) ((if j ≤ i then w else 1) + α * q ^ i / (1 - q ^ i)) ∧
      HasSum (fun c ↦ ‖fiberTerm α w q j i c‖)
        ((if j ≤ i then ‖w‖ else 1) + ‖α‖ * ‖q‖ ^ i / (1 - ‖q‖ ^ i)) := by
  have hqi_norm : ‖q ^ i‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqi_real : ‖q‖ ^ i < 1 := by rwa [← norm_pow]
  have hgeom : HasSum (fun c : ℕ ↦ α * (q ^ i) ^ (c + 1)) (α * q ^ i / (1 - q ^ i)) := by
    have h := (hasSum_geometric_of_norm_lt_one hqi_norm).mul_left (α * q ^ i)
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun c ↦ by rw [pow_add, pow_one]; ring
  have hgeom_norm :
      HasSum (fun c : ℕ ↦ ‖α * (q ^ i) ^ (c + 1)‖) (‖α‖ * ‖q‖ ^ i / (1 - ‖q‖ ^ i)) := by
    have h := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) i) hqi_real).mul_left
      (‖α‖ * ‖q‖ ^ i)
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun fun c ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, pow_add, pow_one]
    ring
  refine ⟨(hasSum_nat_add_iff' 1).mp ?_, (hasSum_nat_add_iff' 1).mp ?_⟩
  · simpa [fiberTerm, Finset.sum_range_one] using hgeom
  · simp only [Finset.sum_range_one, fiberTerm, ↓reduceIte]
    have h0 : ‖if j ≤ i then w else 1‖ = if j ≤ i then ‖w‖ else 1 := by split_ifs <;> simp
    rw [h0, add_sub_cancel_left]
    exact hgeom_norm

private theorem hasSum_tail_pow {α q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} :
    HasSum (fun k : ℕ ↦ α * q ^ ((m + 1) * (k + 1))) (α * q ^ (m + 1) / (1 - q ^ (m + 1))) ∧
      HasSum (fun k : ℕ ↦ ‖α * q ^ ((m + 1) * (k + 1))‖)
        (‖α‖ * ‖q‖ ^ (m + 1) / (1 - ‖q‖ ^ (m + 1))) := by
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  have hqm_real : ‖q‖ ^ (m + 1) < 1 := by rwa [← norm_pow]
  refine ⟨?_, ?_⟩
  · have h := (hasSum_geometric_of_norm_lt_one hqm).mul_left (α * q ^ (m + 1))
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun k ↦ by rw [mul_add, mul_one, pow_add, pow_mul]; ring
  · have h := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (m + 1)) hqm_real).mul_left
      (‖α‖ * ‖q‖ ^ (m + 1))
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun k ↦ by
      rw [norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]; ring

private noncomputable def fiberVal (α w q : ℂ) (j m : ℕ) : ℂ :=
  (∏ i : Fin m, ((if j ≤ i.1 + 1 then w else 1) + α * q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1)))) *
    (α * q ^ (m + 1) / (1 - q ^ (m + 1)))

private noncomputable def fiberNormVal (α w q : ℂ) (j m : ℕ) : ℝ :=
  (∏ i : Fin m,
      ((if j ≤ i.1 + 1 then ‖w‖ else 1) + ‖α‖ * ‖q‖ ^ (i.1 + 1) / (1 - ‖q‖ ^ (i.1 + 1)))) *
    (‖α‖ * ‖q‖ ^ (m + 1) / (1 - ‖q‖ ^ (m + 1)))

private theorem fiberTerm_prod_eq {α w q : ℂ} (j m : ℕ) (y : (Fin m → ℕ) × ℕ) :
    (∏ i : Fin m, fiberTerm α w q j (i.1 + 1) (y.1 i)) * (α * q ^ ((m + 1) * (y.2 + 1))) =
      let x := (partitionLargestFiberEquiv m).symm y
      α ^ x.2.1.numDistinctParts * w ^ missingCount x.2.1 j * q ^ x.1 := by
  dsimp only
  rw [partitionLargestFiberEquiv_symm_numDistinctParts,
    partitionLargestFiberEquiv_symm_missingCount]
  have hfst : q ^ ((partitionLargestFiberEquiv m).symm y).1 =
      q ^ ((∑ i : Fin m, (i.1 + 1) * y.1 i) + (m + 1) * (y.2 + 1)) := by
    rw [partitionLargestFiberEquiv_symm_fst]
  rw [hfst]
  have hsplit :
      (∏ i : Fin m, fiberTerm α w q j (i.1 + 1) (y.1 i)) =
        α ^ (∑ i : Fin m, if y.1 i = 0 then 0 else 1) *
          w ^ (∑ i : Fin m, if j ≤ i.1 + 1 ∧ y.1 i = 0 then 1 else 0) *
          q ^ (∑ i : Fin m, (i.1 + 1) * y.1 i) := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [fiberTerm]
    by_cases hy : y.1 i = 0 <;> by_cases hj : j ≤ i.1 + 1
    · simp [hy, hj]
    · simp [hy, hj]
    · simp [hy, hj, ← pow_mul]
    · simp [hy, hj, ← pow_mul]
  rw [hsplit, pow_add, pow_one, pow_add]
  ring

private theorem hasSum_fiber (α w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (j m : ℕ) :
    HasSum (fun y : (Fin m → ℕ) × ℕ ↦
        let x := (partitionLargestFiberEquiv m).symm y
        α ^ x.2.1.numDistinctParts * w ^ missingCount x.2.1 j * q ^ x.1)
      (fiberVal α w q j m) ∧
      HasSum (fun y : (Fin m → ℕ) × ℕ ↦
          let x := (partitionLargestFiberEquiv m).symm y
          ‖α ^ x.2.1.numDistinctParts * w ^ missingCount x.2.1 j * q ^ x.1‖)
        (fiberNormVal α w q j m) := by
  have h1 : ∀ i : Fin m, HasSum (fiberTerm α w q j (i.1 + 1)) _ :=
    fun i ↦ (hasSum_fiberTerm α w hq (Nat.succ_pos i.1)).1
  have h1n : ∀ i : Fin m, Summable fun c ↦ ‖fiberTerm α w q j (i.1 + 1) c‖ :=
    fun i ↦ (hasSum_fiberTerm α w hq (Nat.succ_pos i.1)).2.summable
  have hpi := hasSum_fin_prod h1 h1n
  have hpin : Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, fiberTerm α w q j (i.1 + 1) (f i)‖ := by
    have hpos := hasSum_fin_prod (R := ℝ) (g := fun i c ↦ ‖fiberTerm α w q j (i.1 + 1) c‖)
      (fun i ↦ (hasSum_fiberTerm α w hq (Nat.succ_pos i.1)).2)
      (fun i ↦ (h1n i).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
    refine hpos.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun f ↦ ?_
    exact (norm_prod Finset.univ fun i ↦ fiberTerm α w q j (i.1 + 1) (f i)).le
  have htail := hasSum_tail_pow (α := α) hq (m := m)
  have hts := tsum_mul_tsum_of_summable_norm hpin htail.2.summable
  rw [hpi.tsum_eq, htail.1.tsum_eq] at hts
  have hprod := hts ▸ (summable_mul_of_summable_norm hpin htail.2.summable).hasSum
  have hpos_pi := hasSum_fin_prod (R := ℝ) (g := fun i c ↦ ‖fiberTerm α w q j (i.1 + 1) c‖)
    (fun i ↦ (hasSum_fiberTerm α w hq (Nat.succ_pos i.1)).2)
    (fun i ↦ (h1n i).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
  have hpos_norm :
      Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, ‖fiberTerm α w q j (i.1 + 1) (f i)‖‖ :=
    hpos_pi.summable.congr fun f ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).symm
  have htail_norm : Summable fun k : ℕ ↦ ‖‖α * q ^ ((m + 1) * (k + 1))‖‖ :=
    htail.2.summable.congr fun k ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have htsn := tsum_mul_tsum_of_summable_norm hpos_norm htail_norm
  rw [hpos_pi.tsum_eq, htail.2.tsum_eq] at htsn
  have hprodn := htsn ▸ (summable_mul_of_summable_norm hpos_norm htail_norm).hasSum
  refine ⟨hprod.congr_fun fun y ↦ (fiberTerm_prod_eq j m y).symm, hprodn.congr_fun fun y ↦ ?_⟩
  dsimp only
  rw [← fiberTerm_prod_eq j m y, norm_mul, norm_prod]

private theorem summable_fiberNormVal (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    (j : ℕ) : Summable (fiberNormVal α w q j) := by
  let B : ℕ → ℝ := fun i ↦
    (if j ≤ i + 1 then ‖w‖ else 1) + ‖α‖ * ‖q‖ ^ (i + 1) / (1 - ‖q‖ ^ (i + 1))
  let r : ℝ := (‖w * q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hwr : ‖w * q‖ < r := by dsimp [r]; linarith
  have hlim : Filter.Tendsto (fun i : ℕ ↦ ‖q‖ * B i) Filter.atTop (nhds ‖w * q‖) := by
    have hq_tail : Filter.Tendsto (fun i : ℕ ↦ ‖α‖ * ‖q‖ ^ (i + 2) / (1 - ‖q‖ ^ (i + 1)))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun i : ℕ ↦ ‖α‖ * ‖q‖ ^ (i + 2)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
            (Filter.tendsto_add_atTop_nat 2))
      have hden : Filter.Tendsto (fun i : ℕ ↦ 1 - ‖q‖ ^ (i + 1)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
            (Filter.tendsto_add_atTop_nat 1))
      simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero
    have hlim' : Filter.Tendsto
        (fun i : ℕ ↦ ‖w * q‖ + ‖α‖ * ‖q‖ ^ (i + 2) / (1 - ‖q‖ ^ (i + 1)))
        Filter.atTop (nhds ‖w * q‖) := by
      simpa using tendsto_const_nhds.add hq_tail
    refine hlim'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j] with i hi
    have hij : j ≤ i + 1 := by omega
    dsimp only [B]
    have hqp : ‖q‖ * ‖q‖ ^ (i + 1) = ‖q‖ ^ (i + 2) := by
      rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]; ring
    rw [ite_eq_left hij, mul_add, ← norm_mul, mul_comm q w, mul_div_assoc', mul_left_comm, hqp]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hwr))
  rw [← summable_nat_add_iff M]
  let C : ℝ := (∏ i ∈ Finset.range M, (‖q‖ * B i)) * (‖α‖ * ‖q‖ / (1 - ‖q‖))
  have hB0 : ∀ i : ℕ, 0 ≤ ‖q‖ * B i := fun i ↦ by
    refine mul_nonneg (norm_nonneg q) (add_nonneg (by split_ifs <;> positivity)
      (div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))))
  refine Summable.of_nonneg_of_le (fun _ ↦ by
    dsimp [fiberNormVal]
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ add_nonneg (by split_ifs <;> positivity)
      (div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))))
      (div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))))
    (fun t ↦ ?_) ((summable_geometric_of_lt_one hr0.le hr1).mul_left C)
  dsimp only [fiberNormVal]
  have hrew :
      (∏ i : Fin (t + M),
          ((if j ≤ i.1 + 1 then ‖w‖ else 1) + ‖α‖ * ‖q‖ ^ (i.1 + 1) / (1 - ‖q‖ ^ (i.1 + 1)))) *
        (‖α‖ * ‖q‖ ^ (t + M + 1) / (1 - ‖q‖ ^ (t + M + 1))) =
      (∏ i ∈ Finset.range (t + M), (‖q‖ * B i)) * (‖α‖ * ‖q‖ / (1 - ‖q‖ ^ (t + M + 1))) := by
    rw [Fin.prod_univ_eq_prod_range B (t + M), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, pow_succ]
    ring
  rw [hrew, ← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ t + M)]
  have htail_le : ‖α‖ * ‖q‖ / (1 - ‖q‖ ^ (t + M + 1)) ≤ ‖α‖ * ‖q‖ / (1 - ‖q‖) := by
    refine div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq) ?_
    have hpow : ‖q‖ ^ (t + M + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    linarith
  have hico_le : (∏ i ∈ Finset.Ico M (t + M), (‖q‖ * B i)) ≤ r ^ t := by
    calc (∏ i ∈ Finset.Ico M (t + M), (‖q‖ * B i))
        ≤ ∏ _ ∈ Finset.Ico M (t + M), r :=
          Finset.prod_le_prod₀ (fun i _ ↦ hB0 i) (fun i hi ↦ (hM i (Finset.mem_Ico.mp hi).1).le)
      _ = r ^ t := by rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel]
  calc (∏ i ∈ Finset.range M, (‖q‖ * B i)) * (∏ i ∈ Finset.Ico M (t + M), (‖q‖ * B i)) *
        (‖α‖ * ‖q‖ / (1 - ‖q‖ ^ (t + M + 1)))
      ≤ (∏ i ∈ Finset.range M, (‖q‖ * B i)) * r ^ t * (‖α‖ * ‖q‖ / (1 - ‖q‖)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hico_le (Finset.prod_nonneg fun i _ ↦ hB0 i))
          htail_le (div_nonneg (by positivity) (sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq
            (Nat.succ_ne_zero _))).le)
          (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hB0 i) (pow_nonneg hr0.le t))
    _ = C * r ^ t := by dsimp [C]; ring

theorem summable_norm_sigma_weightedMissingTerm (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1)
    (hwq : ‖w * q‖ < 1) (j : ℕ) :
    Summable fun x : (Σ n : ℕ+, Nat.Partition n) ↦
      ‖α ^ x.2.numDistinctParts * w ^ missingCount x.2 j * q ^ (x.1 : ℕ)‖ := by
  refine posPartitionFiberEquiv.symm.summable_iff.mp ?_
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨?_, ?_⟩
  · intro m
    exact (hasSum_fiber α w hq j m).2.summable.congr fun y ↦ by
      dsimp only
      rw [posPartitionFiberEquiv_symm_numDistinctParts, posPartitionFiberEquiv_symm_missingCount,
        posPartitionFiberEquiv_symm_fst, partitionLargestFiberEquiv_symm_numDistinctParts,
        partitionLargestFiberEquiv_symm_missingCount, partitionLargestFiberEquiv_symm_fst]
  · refine (summable_fiberNormVal α hq hwq j).congr fun m ↦ ?_
    rw [← (hasSum_fiber α w hq j m).2.tsum_eq]
    refine tsum_congr fun y ↦ ?_
    dsimp only
    rw [posPartitionFiberEquiv_symm_numDistinctParts, posPartitionFiberEquiv_symm_missingCount,
      posPartitionFiberEquiv_symm_fst, partitionLargestFiberEquiv_symm_numDistinctParts,
      partitionLargestFiberEquiv_symm_missingCount, partitionLargestFiberEquiv_symm_fst]

theorem summable_norm_weightedMissingCount (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    (j : ℕ) : Summable fun n : ℕ ↦ ‖weightedMissingCount α w j n * q ^ n‖ := by
  have hpos_norm : Summable fun n : ℕ+ ↦ ‖weightedMissingCount α w j n * q ^ (n : ℕ)‖ := by
    have hnorm_sum := (summable_norm_sigma_weightedMissingTerm α hq hwq j).sigma
    refine hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [weightedMissingCount_def, Finset.sum_mul, tsum_fintype]
    exact norm_sum_le Finset.univ _
  have hsucc : Summable fun n : ℕ ↦ ‖weightedMissingCount α w j (n + 1) * q ^ (n + 1)‖ :=
    (summable_pnat_iff_summable_succ
      (f := fun n : ℕ ↦ ‖weightedMissingCount α w j n * q ^ n‖)).mp hpos_norm
  exact (summable_nat_add_iff 1).mp hsucc

theorem summable_weightedMissingCount (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    (j : ℕ) : Summable fun n : ℕ ↦ weightedMissingCount α w j n * q ^ n :=
  (summable_norm_weightedMissingCount α hq hwq j).of_norm

theorem summable_pnat_weightedMissingCount (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    (j : ℕ) : Summable fun n : ℕ+ ↦ weightedMissingCount α w j n * q ^ (n : ℕ) :=
  (summable_weightedMissingCount α hq hwq j).subtype _

private theorem hasSum_pnat_weightedMissingCount_of_equiv (α : ℂ) {w q : ℂ}
    (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) (j : ℕ)
    (e : (Σ n : ℕ+, Nat.Partition n) ≃ Σ m : ℕ, (Fin m → ℕ) × ℕ)
    (hfiber : ∀ m : ℕ,
      HasSum (fun y : (Fin m → ℕ) × ℕ ↦
        α ^ (e.symm ⟨m, y⟩).2.numDistinctParts * w ^ missingCount (e.symm ⟨m, y⟩).2 j *
          q ^ ((e.symm ⟨m, y⟩).1 : ℕ)) (fiberVal α w q j m)) :
    HasSum (fun n : ℕ+ ↦ weightedMissingCount α w j n * q ^ (n : ℕ))
      (∑' m : ℕ, fiberVal α w q j m) := by
  let g : (Σ n : ℕ+, Nat.Partition n) → ℂ := fun x ↦
    α ^ x.2.numDistinctParts * w ^ missingCount x.2 j * q ^ (x.1 : ℕ)
  have hsig_norm := summable_norm_sigma_weightedMissingTerm α hq hwq j
  have hsig : Summable g := hsig_norm.of_norm
  have htrans : Summable fun z : (Σ m : ℕ, (Fin m → ℕ) × ℕ) ↦ g (e.symm z) :=
    e.symm.summable_iff.mpr hsig
  have heq :
      (∑' n : ℕ+, weightedMissingCount α w j n * q ^ (n : ℕ)) = ∑' m : ℕ, fiberVal α w q j m := by
    calc (∑' n : ℕ+, weightedMissingCount α w j n * q ^ (n : ℕ))
        = ∑' n : ℕ+, ∑' p : Nat.Partition n, g ⟨n, p⟩ := by
          refine tsum_congr fun n ↦ ?_
          rw [weightedMissingCount_def, Finset.sum_mul, tsum_fintype]
      _ = ∑' x : (Σ n : ℕ+, Nat.Partition n), g x :=
          (hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
      _ = ∑' z : (Σ m : ℕ, (Fin m → ℕ) × ℕ), g (e.symm z) :=
          (e.symm.tsum_eq g).symm
      _ = ∑' m : ℕ, ∑' y : (Fin m → ℕ) × ℕ, g (e.symm ⟨m, y⟩) :=
          htrans.tsum_sigma' fun m ↦ (hfiber m).summable
      _ = ∑' m : ℕ, fiberVal α w q j m :=
          tsum_congr fun m ↦ (hfiber m).tsum_eq
  rw [← heq]
  exact (summable_pnat_weightedMissingCount α hq hwq j).hasSum

private theorem hasSum_pnat_weightedMissingCount_eq_tsum_fiberVal (α : ℂ) {w q : ℂ}
    (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) (j : ℕ) :
    HasSum (fun n : ℕ+ ↦ weightedMissingCount α w j n * q ^ (n : ℕ))
      (∑' m : ℕ, fiberVal α w q j m) := by
  refine hasSum_pnat_weightedMissingCount_of_equiv α hq hwq j posPartitionFiberEquiv fun m ↦ ?_
  exact (hasSum_fiber α w hq j m).1.congr_fun fun y ↦ by
    dsimp only
    rw [posPartitionFiberEquiv_symm_numDistinctParts, posPartitionFiberEquiv_symm_missingCount,
      posPartitionFiberEquiv_symm_fst, partitionLargestFiberEquiv_symm_numDistinctParts,
      partitionLargestFiberEquiv_symm_missingCount, partitionLargestFiberEquiv_symm_fst]

theorem tsum_weightedMissingCount_eq_one_add (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    (j : ℕ) :
    (∑' n : ℕ, weightedMissingCount α w j n * q ^ n) =
      1 + ∑' n : ℕ+, weightedMissingCount α w j n * q ^ (n : ℕ) := by
  have h := (summable_weightedMissingCount α hq hwq j).tsum_eq_zero_add
  rw [weightedMissingCount_zero, pow_zero, mul_one,
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ weightedMissingCount α w j n * q ^ n)] at h
  exact h

/-! ### Closed-Form Generating Functions for `j ≥ 1` and `j = 1` -/

private theorem fiberVal_lt_telescope (α w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) {j : ℕ} (hj : 0 < j) :
    ∑ m ∈ Finset.range (j - 1), fiberVal α w q j m =
      TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1 := by
  have hterm : ∀ m ∈ Finset.range (j - 1),
      fiberVal α w q j m =
        TauCeti.qPochhammer (-(α - 1) * q) q (m + 1) / TauCeti.qPochhammer q q (m + 1) -
          TauCeti.qPochhammer (-(α - 1) * q) q m / TauCeti.qPochhammer q q m := by
    intro m hm
    have hm_lt : m < j - 1 := Finset.mem_range.mp hm
    have hprod :
        (∏ i : Fin m,
            ((if j ≤ i.1 + 1 then w else 1) + α * q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1)))) =
          TauCeti.qPochhammer (-(α - 1) * q) q m / TauCeti.qPochhammer q q m := by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_div_distrib,
        Fin.prod_univ_eq_prod_range
          (fun i ↦ (if j ≤ i + 1 then w else 1) + α * q ^ (i + 1) / (1 - q ^ (i + 1))) m]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hnotj : ¬ j ≤ i + 1 := by omega
      have hqi_ne : 1 - q ^ (i + 1) ≠ 0 := by
        intro h0
        have hlt : ‖q ^ (i + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i)
        rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
        exact lt_irrefl 1 hlt
      have hqi_ne' : 1 - q * q ^ i ≠ 0 := by
        rw [show q * q ^ i = q ^ (i + 1) by ring]; exact hqi_ne
      rw [ite_eq_right hnotj]
      field_simp [hqi_ne, hqi_ne']
      rw [pow_add q i 1, pow_one]
      ring
    have hqm1_ne : 1 - q ^ (m + 1) ≠ 0 := by
      intro h0
      have hlt : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hqm1_ne' : 1 - q * q ^ m ≠ 0 := by
      rw [show q * q ^ m = q ^ (m + 1) by ring]; exact hqm1_ne
    have hqqm : TauCeti.qPochhammer q q m ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    dsimp only [fiberVal]
    rw [hprod, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    field_simp [hqqm, hqm1_ne, hqm1_ne']
    rw [pow_add q m 1, pow_one]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun m ↦
    TauCeti.qPochhammer (-(α - 1) * q) q m / TauCeti.qPochhammer q q m)]
  simp

private theorem fiberVal_ge_eq (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) {j m : ℕ} (hj : 0 < j)
    (hm : j - 1 ≤ m) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - α) / w) q j ≠ 0) :
    fiberVal α w q j m =
      (α * w ^ (-j : ℤ) * TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) /
          TauCeti.qPochhammer ((w - α) / w) q j) *
        (TauCeti.qPochhammer ((w - α) / w) q (m + 1) / TauCeti.qPochhammer q q (m + 1) *
          (w * q) ^ (m + 1)) := by
  have h1q : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0 := fun k h0 ↦ by
    have hlt : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1q' : ∀ k : ℕ, 1 - q * q ^ k ≠ 0 := fun k ↦ by
    rw [show q * q ^ k = q ^ (k + 1) by ring]; exact h1q k
  have hsplit :
      (∏ i : Fin m,
          ((if j ≤ i.1 + 1 then w else 1) + α * q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1)))) =
        (∏ i ∈ Finset.range (j - 1),
            (1 - (-(α - 1) * q) * q ^ i) / (1 - q * q ^ i)) *
          ∏ i ∈ Finset.Ico (j - 1) m,
            (w * (1 - ((w - α) / w) * q ^ (i + 1))) / (1 - q ^ (i + 1)) := by
    rw [Fin.prod_univ_eq_prod_range
        (fun i ↦ (if j ≤ i + 1 then w else 1) + α * q ^ (i + 1) / (1 - q ^ (i + 1))) m,
      ← Finset.prod_range_mul_prod_Ico _ hm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ ?_)
    · have hi_lt : i < j - 1 := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega : ¬ j ≤ i + 1)]
      field_simp [h1q i, h1q' i]
      rw [pow_add q i 1, pow_one]
      ring
    · have hi_ge : j - 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [ite_eq_left (by omega : j ≤ i + 1)]
      field_simp [h1q i, hw]
      ring
  have hfirst :
      (∏ i ∈ Finset.range (j - 1), (1 - (-(α - 1) * q) * q ^ i) / (1 - q * q ^ i)) =
        TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, Finset.prod_div_distrib]
  have hsecond :
      (∏ i ∈ Finset.Ico (j - 1) m,
          (w * (1 - ((w - α) / w) * q ^ (i + 1))) / (1 - q ^ (i + 1))) =
        (w ^ (m - (j - 1)) * ∏ i ∈ Finset.Ico (j - 1) m, (1 - ((w - α) / w) * q ^ (i + 1))) /
          ∏ i ∈ Finset.Ico (j - 1) m, (1 - q ^ (i + 1)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have hp_split :
      TauCeti.qPochhammer ((w - α) / w) q (m + 1) =
        TauCeti.qPochhammer ((w - α) / w) q j *
          ∏ i ∈ Finset.Ico (j - 1) m, (1 - ((w - α) / w) * q ^ (i + 1)) := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
      ← Finset.prod_range_mul_prod_Ico _ (by omega : j ≤ m + 1)]
    congr 1
    refine Finset.prod_nbij (· - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      have : 0 < j := hj
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), Nat.add_sub_cancel k 1⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hq_split :
      TauCeti.qPochhammer q q (m + 1) =
        TauCeti.qPochhammer q q (j - 1) *
          (∏ i ∈ Finset.Ico (j - 1) m, (1 - q ^ (i + 1))) * (1 - q ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
      ← Finset.prod_range_mul_prod_Ico _ hm]
    congr 2
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [pow_add q k 1, pow_one, mul_comm (q ^ k) q]
    · rw [pow_add q m 1, pow_one, mul_comm (q ^ m) q]
  have hw_exp : w ^ (m - (j - 1)) = w ^ (-j : ℤ) * w ^ (m + 1) := by
    rw [← zpow_natCast w (m - (j - 1)), ← zpow_natCast w (m + 1), ← zpow_add₀ hw]
    congr 1
    omega
  have hq_den1 : TauCeti.qPochhammer q q (j - 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (j - 1)
  have hq_den2 : (∏ i ∈ Finset.Ico (j - 1) m, (1 - q ^ (i + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ h1q i
  dsimp only [fiberVal]
  rw [hsplit, hfirst, hsecond, hp_split, hq_split, hw_exp, mul_pow]
  field_simp [hp, hq_den1, hq_den2, h1q m]

/-- Unified `j ≥ 1` generating function for `weightedMissingCount α w j n` on `‖q‖ < 1`,
`‖w * q‖ < 1`, with `w ≠ 0` and `((w - α)/w; q)_j ≠ 0`. -/
theorem tsum_pnat_weightedMissingCount_eq (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1)
    {j : ℕ} (hj : 0 < j) (hw : w ≠ 0) (hp : TauCeti.qPochhammer ((w - α) / w) q j ≠ 0) :
    (∑' n : ℕ+, weightedMissingCount α w j n * q ^ (n : ℕ)) =
      (α * w ^ (-j : ℤ) * TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) /
          TauCeti.qPochhammer ((w - α) / w) q j) *
        (TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - α) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) +
        (TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1) := by
  rw [(hasSum_pnat_weightedMissingCount_eq_tsum_fiberVal α hq hwq j).tsum_eq]
  have hfib_sum : Summable (fiberVal α w q j) :=
    ((summable_fiberNormVal α hq hwq j).congr fun m ↦
      ((hasSum_fiber α w hq j m).2.tsum_eq).symm).of_norm_bounded fun m ↦ by
        rw [← (hasSum_fiber α w hq j m).1.tsum_eq]
        exact norm_tsum_le_tsum_norm (hasSum_fiber α w hq j m).2.summable
  rw [← hfib_sum.sum_add_tsum_nat_add (j - 1), fiberVal_lt_telescope α w hq hj]
  have htail :
      (∑' r : ℕ, fiberVal α w q j (r + (j - 1))) =
        (α * w ^ (-j : ℤ) * TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) /
            TauCeti.qPochhammer ((w - α) / w) q j) *
          (TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q -
            ∑ l ∈ Finset.range j,
              TauCeti.qPochhammer ((w - α) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
    have hqb := QCalculus.summable_qBinomial_term ((w - α) / w) hq hwq
    have hqb_split := hqb.sum_add_tsum_nat_add j
    rw [QCalculus.tsum_qBinomial ((w - α) / w) hq hwq,
      show ((w - α) / w) * (w * q) = (w - α) * q by field_simp [hw]] at hqb_split
    have htail_eq :
        (∑' r : ℕ,
            TauCeti.qPochhammer ((w - α) / w) q (r + j) / TauCeti.qPochhammer q q (r + j) *
              (w * q) ^ (r + j)) =
          TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q -
            ∑ l ∈ Finset.range j,
              TauCeti.qPochhammer ((w - α) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l :=
      eq_sub_of_add_eq' hqb_split
    rw [← htail_eq, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [fiberVal_ge_eq α hq hj (by omega) hw hp, show r + (j - 1) + 1 = r + j by omega]
  rw [htail, add_comm]

/-- Unified `j ≥ 1` generating function restricted to partitions with largest part `≥ j`. -/
theorem tsum_pnat_weightedMissingCount_largestPart_ge (α : ℂ) {w q : ℂ}
    (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) {j : ℕ} (hj : 0 < j) (hw : w ≠ 0)
    (hp : TauCeti.qPochhammer ((w - α) / w) q j ≠ 0) :
    (∑' n : ℕ+,
        (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ j ≤ p.largestPart),
          α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ)) =
      (α * w ^ (-j : ℤ) * TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) /
          TauCeti.qPochhammer ((w - α) / w) q j) *
        (TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q -
          ∑ l ∈ Finset.range j,
            TauCeti.qPochhammer ((w - α) / w) q l / TauCeti.qPochhammer q q l * (w * q) ^ l) := by
  let g : (Σ n : ℕ+, Nat.Partition n) → ℂ := fun x ↦
    α ^ x.2.numDistinctParts * w ^ missingCount x.2 j * q ^ (x.1 : ℕ)
  have hsig_norm := summable_norm_sigma_weightedMissingTerm α hq hwq j
  have hsig : Summable g := hsig_norm.of_norm
  let eLt :
      {x : Σ n : ℕ+, Nat.Partition n // x.2.largestPart < j} ≃
        Σ m : Fin (j - 1), (Fin m.1 → ℕ) × ℕ :=
    { toFun x :=
        let z := posPartitionFiberEquiv x.1
        ⟨⟨z.1, by
            have hlp : 0 < x.1.2.largestPart := largestPart_pos x.1.1.2 x.1.2
            have hlt : x.1.2.largestPart < j := x.2
            have hj0 : 0 < j := hj
            change x.1.2.largestPart - 1 < j - 1
            omega⟩, z.2⟩
      invFun y :=
        ⟨posPartitionFiberEquiv.symm ⟨y.1.1, y.2⟩, by
          have hlp : (posPartitionFiberEquiv.symm ⟨y.1.1, y.2⟩).2.largestPart = y.1.1 + 1 :=
            ((partitionLargestFiberEquiv y.1.1).symm y.2).2.2
          have hy := y.1.2
          omega⟩
      left_inv x := Subtype.ext (posPartitionFiberEquiv.left_inv x.1)
      right_inv y := by
        obtain ⟨m, f⟩ := y
        have hr := posPartitionFiberEquiv.right_inv ⟨m.1, f⟩
        refine Sigma.ext (Fin.ext (congrArg Sigma.fst hr)) ?_
        exact (Sigma.mk.inj_iff.mp hr).2 }
  have hlt_summ :
      Summable fun n : ℕ+ ↦
        (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
          α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ) := by
    refine (summable_norm_sigma_weightedMissingTerm α hq hwq j).sigma.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, tsum_fintype]
    calc ‖∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
            α ^ p.numDistinctParts * w ^ missingCount p j‖ * ‖q ^ (n : ℕ)‖
        ≤ (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
            ‖α ^ p.numDistinctParts * w ^ missingCount p j‖) * ‖q ^ (n : ℕ)‖ :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ (∑ p : Nat.Partition n,
            ‖α ^ p.numDistinctParts * w ^ missingCount p j‖) * ‖q ^ (n : ℕ)‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ norm_nonneg _)
            (norm_nonneg _)
      _ = ∑ p : Nat.Partition n, ‖α ^ p.numDistinctParts * w ^ missingCount p j * q ^ (n : ℕ)‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [norm_mul]
  have hlt_eq :
      (∑' n : ℕ+,
          (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
            α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ)) =
        TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1 := by
    have hsub_summ : Summable fun x : {x : Σ n : ℕ+, Nat.Partition n // x.2.largestPart < j} ↦
        g x.1 := hsig.subtype _
    have htrans_summ : Summable fun z : Σ m : Fin (j - 1), (Fin m.1 → ℕ) × ℕ ↦ g (eLt.symm z).1 :=
      eLt.symm.summable_iff.mpr hsub_summ
    let eSig :
        (Σ n : ℕ+, {p : Nat.Partition n // p.largestPart < j}) ≃
          {x : Σ n : ℕ+, Nat.Partition n // x.2.largestPart < j} :=
      { toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        invFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have heLt : ∀ (m : Fin (j - 1)) (y : (Fin m.1 → ℕ) × ℕ),
        (eLt.symm ⟨m, y⟩).1 = posPartitionFiberEquiv.symm ⟨m.1, y⟩ := fun _ _ ↦ rfl
    calc (∑' n : ℕ+,
            (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
              α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ))
        = ∑' n : ℕ+, ∑' p : {p : Nat.Partition n // p.largestPart < j}, g ⟨n, p.1⟩ := by
          refine tsum_congr fun n ↦ ?_
          rw [Finset.sum_mul, tsum_fintype,
            ← Finset.sum_subtype (Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j))
              (fun _ ↦ by simp) (fun p ↦ g ⟨n, p⟩)]
      _ = ∑' y : (Σ n : ℕ+, {p : Nat.Partition n // p.largestPart < j}), g (eSig y).1 :=
          ((eSig.summable_iff.mpr hsub_summ).tsum_sigma'
            fun _ ↦ (hasSum_fintype _).summable).symm
      _ = ∑' x : {x : Σ n : ℕ+, Nat.Partition n // x.2.largestPart < j}, g x.1 :=
          eSig.tsum_eq fun x ↦ g x.1
      _ = ∑' z : Σ m : Fin (j - 1), (Fin m.1 → ℕ) × ℕ, g (eLt.symm z).1 :=
          (eLt.symm.tsum_eq fun x ↦ g x.1).symm
      _ = ∑' m : Fin (j - 1), ∑' y : (Fin m.1 → ℕ) × ℕ, g (eLt.symm ⟨m, y⟩).1 :=
          htrans_summ.tsum_sigma' fun m ↦ (hasSum_fiber α w hq j m.1).1.summable.congr fun y ↦ by
            dsimp only [g]
            rw [heLt, posPartitionFiberEquiv_symm_numDistinctParts,
              posPartitionFiberEquiv_symm_missingCount, posPartitionFiberEquiv_symm_fst,
              partitionLargestFiberEquiv_symm_numDistinctParts,
              partitionLargestFiberEquiv_symm_missingCount, partitionLargestFiberEquiv_symm_fst]
      _ = ∑ m : Fin (j - 1), fiberVal α w q j m.1 := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← (hasSum_fiber α w hq j m.1).1.tsum_eq]
          refine tsum_congr fun y ↦ ?_
          dsimp only [g]
          rw [heLt, posPartitionFiberEquiv_symm_numDistinctParts,
            posPartitionFiberEquiv_symm_missingCount, posPartitionFiberEquiv_symm_fst,
            partitionLargestFiberEquiv_symm_numDistinctParts,
            partitionLargestFiberEquiv_symm_missingCount, partitionLargestFiberEquiv_symm_fst]
      _ = ∑ m ∈ Finset.range (j - 1), fiberVal α w q j m :=
          Fin.sum_univ_eq_sum_range (fiberVal α w q j) (j - 1)
      _ = TauCeti.qPochhammer (-(α - 1) * q) q (j - 1) / TauCeti.qPochhammer q q (j - 1) - 1 :=
          fiberVal_lt_telescope α w hq hj
  have hge_summ :
      Summable fun n : ℕ+ ↦
        (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ j ≤ p.largestPart),
          α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ) := by
    have hdiff := (summable_pnat_weightedMissingCount α hq hwq j).sub hlt_summ
    refine hdiff.congr fun n ↦ ?_
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition n))
      (fun p ↦ j ≤ p.largestPart) (fun p ↦ α ^ p.numDistinctParts * w ^ missingCount p j)
    simp_rw [not_le] at hpart
    rw [weightedMissingCount_def, ← sub_mul, ← hpart, add_sub_cancel_right]
  have hsum_split :
      (∑' n : ℕ+,
          (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ j ≤ p.largestPart),
            α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ)) +
        (∑' n : ℕ+,
          (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ p.largestPart < j),
            α ^ p.numDistinctParts * w ^ missingCount p j) * q ^ (n : ℕ)) =
        ∑' n : ℕ+, weightedMissingCount α w j n * q ^ (n : ℕ) := by
    rw [← hge_summ.tsum_add hlt_summ]
    refine tsum_congr fun n ↦ ?_
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition n))
      (fun p ↦ j ≤ p.largestPart) (fun p ↦ α ^ p.numDistinctParts * w ^ missingCount p j)
    simp_rw [not_le] at hpart
    rw [← add_mul, hpart, weightedMissingCount_def]
  rw [hlt_eq, tsum_pnat_weightedMissingCount_eq α hq hwq hj hw hp] at hsum_split
  linear_combination hsum_split

private theorem weightedMissingCount_norm_le_abs (α : ℂ) {w q : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖weightedMissingCount α w 1 n * q ^ n‖ ≤
      ‖weightedMissingCount (‖α‖ : ℂ) 1 1 n * q ^ n‖ := by
  rw [norm_mul, norm_mul, weightedMissingCount_def, weightedMissingCount_def]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (q ^ n))
  have hnorm :
      ‖∑ p : Nat.Partition n, α ^ p.numDistinctParts * w ^ missingCount p 1‖ ≤
        ∑ p : Nat.Partition n, ‖α‖ ^ p.numDistinctParts := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg α) _) (pow_le_one₀ (norm_nonneg w) hw)
  refine hnorm.trans (le_of_eq ?_)
  have hreal :
      (∑ p : Nat.Partition n, ((‖α‖ : ℂ) ^ p.numDistinctParts * (1 : ℂ) ^ missingCount p 1)) =
        ((∑ p : Nat.Partition n, ‖α‖ ^ p.numDistinctParts : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by simp
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun p _ ↦ pow_nonneg (norm_nonneg α) _)]

private theorem tsum_pnat_weightedMissingCount_one_of_ne_zero {α u q : ℂ} (hα : α ≠ 0)
    (hq : ‖q‖ < 1) (huq : ‖u * q‖ < 1) (hu : u ≠ 0) :
    (∑' n : ℕ, weightedMissingCount α u 1 n * q ^ n) =
      TauCeti.qPochhammerInf ((u - α) * q) q / TauCeti.qPochhammerInf (u * q) q := by
  have hp : TauCeti.qPochhammer ((u - α) / u) q 1 ≠ 0 := by
    rw [TauCeti.qPochhammer_one, show 1 - (u - α) / u = α / u by field_simp [hu]; ring]
    exact div_ne_zero hα hu
  have h1 := tsum_pnat_weightedMissingCount_eq α hq huq Nat.one_pos hu hp
  simp only [Nat.sub_self, TauCeti.qPochhammer_zero, div_one, sub_self, add_zero, Finset.range_one,
    Finset.sum_singleton, pow_zero, mul_one, TauCeti.qPochhammer_one, Nat.cast_one,
    zpow_neg_one] at h1
  have hcoef : α * u⁻¹ / (1 - (u - α) / u) = 1 := by field_simp [hα, hu]; ring
  rw [hcoef, one_mul] at h1
  rw [tsum_weightedMissingCount_eq_one_add α hq huq 1, h1]
  ring

/-- For `j = 1`, the weighted missing-integer generating function reduces to
`((w - α)q; q)_∞ / (wq; q)_∞` for all `α, w, q ∈ ℂ` with `‖q‖ < 1` and `‖w * q‖ < 1`
(including `w = 0`). -/
theorem tsum_weightedMissingCount_one (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ, weightedMissingCount α w 1 n * q ^ n) =
      TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q := by
  by_cases hα : α = 0
  · subst hα
    have hzero : ∀ n : ℕ, weightedMissingCount 0 w 1 n = if n = 0 then 1 else 0 := fun n ↦ by
      cases n with
      | zero => simp
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero n), weightedMissingCount_def]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [zero_pow (numDistinctParts_pos (Nat.succ_pos n) p).ne', zero_mul]
    simp_rw [hzero]
    rw [tsum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one, sub_zero]
      exact (div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hwq)).symm
    · intro n hn
      simp [hn]
  · by_cases hw : w = 0
    · subst hw
      have hdom : Summable fun n : ℕ ↦ ‖weightedMissingCount (‖α‖ : ℂ) 1 1 n * q ^ n‖ :=
        summable_norm_weightedMissingCount (‖α‖ : ℂ) (w := (1 : ℂ)) hq (by simpa using hq) 1
      have hcont_lhs : ContinuousOn
          (fun u : ℂ ↦ ∑' n : ℕ, weightedMissingCount α u 1 n * q ^ n)
          (Metric.closedBall 0 1) := by
        refine continuousOn_tsum (fun n ↦ ?_) hdom fun n u hu ↦ ?_
        · simp_rw [weightedMissingCount_def]; fun_prop
        · rw [Metric.mem_closedBall, dist_zero_right] at hu
          exact weightedMissingCount_norm_le_abs α hu n
      have hcont_rhs : ContinuousAt
          (fun u : ℂ ↦ TauCeti.qPochhammerInf ((u - α) * q) q / TauCeti.qPochhammerInf (u * q) q)
          0 := by
        refine ContinuousAt.div ?_ ?_ (by simp)
        · exact ((TauCeti.continuous_qPochhammerInf_left hq).comp
            ((continuous_id.sub continuous_const).mul continuous_const)).continuousAt
        · exact ((TauCeti.continuous_qPochhammerInf_left hq).comp
            (continuous_id.mul continuous_const)).continuousAt
      have ht_lhs : Filter.Tendsto
          (fun u : ℂ ↦ ∑' n : ℕ, weightedMissingCount α u 1 n * q ^ n)
          (nhdsWithin 0 {0}ᶜ) (nhds (∑' n : ℕ, weightedMissingCount α 0 1 n * q ^ n)) :=
        (hcont_lhs.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      have ht_rhs : Filter.Tendsto
          (fun u : ℂ ↦ TauCeti.qPochhammerInf ((u - α) * q) q / TauCeti.qPochhammerInf (u * q) q)
          (nhdsWithin 0 {0}ᶜ)
          (nhds (TauCeti.qPochhammerInf ((0 - α) * q) q / TauCeti.qPochhammerInf (0 * q) q)) :=
        hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ u : ℂ in nhdsWithin (0 : ℂ) {0}ᶜ,
          (∑' n : ℕ, weightedMissingCount α u 1 n * q ^ n) =
            TauCeti.qPochhammerInf ((u - α) * q) q / TauCeti.qPochhammerInf (u * q) q := by
        have hball : Metric.ball (0 : ℂ) 1 ∩ ({0}ᶜ : Set ℂ) ∈ nhdsWithin (0 : ℂ) {0}ᶜ :=
          Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos))
            self_mem_nhdsWithin
        refine Filter.mem_of_superset hball fun u ⟨hu_ball, hu_ne⟩ ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hu_ball
        have huq : ‖u * q‖ < 1 := by
          calc ‖u * q‖ = ‖u‖ * ‖q‖ := norm_mul u q
            _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hu_ball.le (norm_nonneg q)
            _ < 1 := by linarith
        exact tsum_pnat_weightedMissingCount_one_of_ne_zero hα hq huq hu_ne
      exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' (hev.mono fun _ h ↦ h.symm))
    · exact tsum_pnat_weightedMissingCount_one_of_ne_zero hα hq hwq hw

theorem tsum_pnat_weightedMissingCount_one (α : ℂ) {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ+, weightedMissingCount α w 1 n * q ^ (n : ℕ)) =
      TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q - 1 := by
  have h := tsum_weightedMissingCount_one α hq hwq
  rw [tsum_weightedMissingCount_eq_one_add α hq hwq 1] at h
  exact eq_sub_of_add_eq' h

/-! ### `w`-Differentiation at `w = 0` (`P(n, 1)` and `\overline{P}(n, 1)`) -/

private theorem summable_neg_pow_div_one_add (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ -q ^ (n + 1) / (1 + α * q ^ (n + 1)) := by
  have hinv_lim : Filter.Tendsto (fun n : ℕ ↦ (1 + α * q ^ (n + 1))⁻¹) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ 1 + α * q ^ (n + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)))
    simpa using hpow.inv₀ one_ne_zero
  obtain ⟨C, _, hC⟩ : ∃ C > 0, ∀ n : ℕ, ‖(1 + α * q ^ (n + 1))⁻¹‖ ≤ C := by
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hinv_lim.eventually (Metric.ball_mem_nhds 1 one_pos))
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun n ↦ ‖(1 + α * q ^ (n + 1))⁻¹‖
    refine ⟨max M 2 + 1, by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (f := fun k ↦ ‖(1 + α * q ^ (k + 1))⁻¹‖)
        (Finset.mem_range.mpr hn)).trans
        ((le_max_left M 2).trans (le_add_of_nonneg_right zero_le_one))
    · have hb' : ‖(1 + α * q ^ (n + 1))⁻¹ - 1‖ < 1 := by simpa [dist_eq_norm] using hN n (by omega)
      have htri : ‖(1 + α * q ^ (n + 1))⁻¹‖ ≤ ‖(1 + α * q ^ (n + 1))⁻¹ - 1‖ + ‖(1 : ℂ)‖ :=
        norm_le_norm_sub_add _ _
      rw [norm_one] at htri
      have hle2 : ‖(1 + α * q ^ (n + 1))⁻¹‖ ≤ 2 := by linarith [hb', htri]
      exact hle2.trans ((le_max_right M 2).trans (le_add_of_nonneg_right zero_le_one))
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
    (C * ‖q‖)) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_neg, norm_pow, pow_succ]
  calc ‖q‖ ^ n * ‖q‖ * ‖(1 + α * q ^ (n + 1))⁻¹‖
      ≤ ‖q‖ ^ n * ‖q‖ * C := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    _ = C * ‖q‖ * ‖q‖ ^ n := by ring

private theorem logDeriv_qPochhammerInf_shift_sub (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hreg : ∀ k : ℕ+, 1 + α * q ^ (k : ℕ) ≠ 0) :
    logDeriv (fun w : ℂ ↦ TauCeti.qPochhammerInf ((w - α) * q) q) 0 =
      ∑' n : ℕ, -q ^ (n + 1) / (1 + α * q ^ (n + 1)) := by
  have heq : (fun w : ℂ ↦ TauCeti.qPochhammerInf ((w - α) * q) q) =
      fun w : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * (w - α)) := by
    ext w
    rw [TauCeti.qPochhammerInf_def]
    have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * (w - α) :=
      (TauCeti.multipliable_one_sub_pow_mul hq ((w - α) * q)).congr fun n ↦ by
        rw [pow_add, pow_one]; ring
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * (w - α)) hm]
    simp [pow_add, pow_one, mul_assoc, mul_comm q (w - α)]
  rw [heq]
  let f : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ (n + 1) * (w - α)
  have hf_ne : ∀ n : ℕ, f n 0 ≠ 0 := fun n ↦ by
    simpa [f, mul_neg, sub_neg_eq_add, mul_comm α] using hreg ⟨n + 1, Nat.succ_pos n⟩
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) Set.univ := fun n ↦ by
    dsimp [f]; fun_prop
  have hlog : ∀ n : ℕ, logDeriv (f n) 0 = -q ^ (n + 1) / (1 + α * q ^ (n + 1)) := fun n ↦ by
    have hd : HasDerivAt (f n) (-q ^ (n + 1)) 0 := by
      simpa [f] using (((hasDerivAt_id (0 : ℂ)).sub_const α).const_mul (q ^ (n + 1))).const_sub 1
    rw [logDeriv_apply, hd.deriv]
    simp [f, mul_comm α]
  have hlog_sum : Summable fun n : ℕ ↦ logDeriv (f n) 0 := by
    simp_rw [hlog]
    exact summable_neg_pow_div_one_add α hq
  have htend : MultipliableLocallyUniformlyOn f Set.univ :=
    (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_univ continuousOn_const
      (fun _ _ ↦ hq)
      ((continuous_id.sub continuous_const).continuousOn)).multipliableLocallyUniformlyOn
  have hnez : ∏' n : ℕ, f n 0 ≠ 0 := by
    have h0 : (∏' n : ℕ, f n 0) = TauCeti.qPochhammerInf (-α * q) q := by
      have hfun := congrFun heq 0
      simpa [f, zero_sub] using hfun.symm
    rw [h0]
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    have hk1 := hreg ⟨k + 1, Nat.succ_pos k⟩
    rw [show -α * q * q ^ k = -(α * q ^ (k + 1)) by rw [pow_add, pow_one]; ring] at hk
    exact hk1 (by change 1 + α * q ^ (k + 1) = 0; linear_combination -hk)
  rw [logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ 0) hf_ne hf_diff hlog_sum htend hnez]
  exact tsum_congr hlog

theorem hasSum_weightedMissingOneCoeff (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hreg : ∀ k : ℕ+, 1 + α * q ^ (k : ℕ) ≠ 0) :
    HasSum (fun n : ℕ ↦ weightedMissingOneCoeff α n * q ^ n)
      (TauCeti.qPochhammerInf (-α * q) q *
        ∑' k : ℕ+, α * q ^ (2 * (k : ℕ)) / (1 + α * q ^ (k : ℕ))) := by
  let F : ℕ → ℂ → ℂ := fun n w ↦ weightedMissingCount α w 1 n * q ^ n
  let u : ℕ → ℝ := fun n ↦ ‖weightedMissingCount ‖α‖ 1 1 n * q ^ n‖
  have hu : Summable u := summable_norm_weightedMissingCount ‖α‖ (w := (1 : ℂ)) hq
    (by simpa using hq) 1
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 0 1) := fun n ↦ by
    dsimp [F]
    simp_rw [weightedMissingCount_def]
    fun_prop
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 0 1 → ‖F n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact weightedMissingCount_norm_le_abs α hw.le n
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
    (Metric.mem_ball_self zero_lt_one)
  have hF_deriv : ∀ n : ℕ, deriv (F n) 0 = weightedMissingOneCoeff α n * q ^ n := fun n ↦ by
    have hpoly : F n = fun w : ℂ ↦
        (∑ m ∈ Finset.range (n + 1),
          (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = m),
            α ^ p.numDistinctParts) * q ^ n * w ^ m) := by
      ext w
      dsimp only [F]
      rw [weightedMissingCount_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpoly]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        HasDerivAt
          (fun w : ℂ ↦
            (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = m),
              α ^ p.numDistinctParts) * q ^ n * w ^ m)
          (if m = 1 then weightedMissingOneCoeff α n * q ^ n else 0) 0 := by
      intro m _
      rcases m with _ | _ | m
      · simpa using hasDerivAt_const 0 _
      · simpa [weightedMissingOneCoeff_def] using
          (hasDerivAt_id (0 : ℂ)).const_mul (weightedMissingOneCoeff α n * q ^ n)
      · have hp0 : HasDerivAt (fun w : ℂ ↦ w ^ (m + 2)) 0 0 := by
          simpa using (hasDerivAt_pow (m + 2) (0 : ℂ))
        simpa using hp0.const_mul _
    have hsum := HasDerivAt.fun_sum hterm
    have hd :
        HasDerivAt
          (fun w : ℂ ↦ ∑ m ∈ Finset.range (n + 1),
            (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = m),
              α ^ p.numDistinctParts) * q ^ n * w ^ m)
          (weightedMissingOneCoeff α n * q ^ n) 0 := by
      convert hsum using 1
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_ite_eq']
        simp
    exact hd.deriv
  have hfun_eq : ∀ᶠ w in nhds (0 : ℂ),
      (∑' n : ℕ, F n w) =
        TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwq : ‖w * q‖ < 1 := by
      calc ‖w * q‖ = ‖w‖ * ‖q‖ := norm_mul w q
        _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg q)
        _ < 1 := by linarith
    exact tsum_weightedMissingCount_one α hq hwq
  have hd_rhs :
      HasDerivAt
        (fun w : ℂ ↦ TauCeti.qPochhammerInf ((w - α) * q) q / TauCeti.qPochhammerInf (w * q) q)
        (TauCeti.qPochhammerInf (-α * q) q *
          ∑' k : ℕ+, α * q ^ (2 * (k : ℕ)) / (1 + α * q ^ (k : ℕ))) 0 := by
    let num := fun w : ℂ ↦ TauCeti.qPochhammerInf ((w - α) * q) q
    let den := fun w : ℂ ↦ TauCeti.qPochhammerInf (w * q) q
    have hnum_diff : DifferentiableAt ℂ num 0 :=
      ((TauCeti.differentiable_qPochhammerInf_left hq).comp
        ((differentiable_id.sub_const α).mul_const q)) 0
    have hden_diff : DifferentiableAt ℂ den 0 :=
      ((TauCeti.differentiable_qPochhammerInf_left hq).comp
        (differentiable_id.mul_const q)) 0
    have hden0 : den 0 = 1 := by simp [den]
    have hden_deriv : logDeriv den 0 = ∑' n : ℕ, -q ^ (n + 1) := by
      have h := logDeriv_qPochhammerInf_shift_sub 0 hq (fun k ↦ by simp)
      simpa [den] using h
    have hnum_deriv : logDeriv num 0 = ∑' n : ℕ, -q ^ (n + 1) / (1 + α * q ^ (n + 1)) :=
      logDeriv_qPochhammerInf_shift_sub α hq hreg
    have hq_div := hnum_diff.hasDerivAt.div hden_diff.hasDerivAt (by rw [hden0]; exact one_ne_zero)
    convert hq_div using 1
    have hs1 : Summable fun n : ℕ ↦ -q ^ (n + 1) / (1 + α * q ^ (n + 1)) :=
      summable_neg_pow_div_one_add α hq
    have hs2 : Summable fun n : ℕ ↦ (-q ^ (n + 1) : ℂ) :=
      ((summable_geometric_of_norm_lt_one hq).mul_left q).neg.congr fun n ↦ by
        rw [pow_add, pow_one]; ring
    have hderiv_num_eq : deriv num 0 = num 0 * logDeriv num 0 := by
      rw [logDeriv_apply]
      by_cases hn0 : num 0 = 0
      · exfalso
        have hk := TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
          have hk1 := hreg ⟨k + 1, Nat.succ_pos k⟩
          rw [show (0 - α) * q * q ^ k = -(α * q ^ (k + 1)) by rw [pow_add, pow_one]; ring] at hk
          exact hk1 (by change 1 + α * q ^ (k + 1) = 0; linear_combination -hk)
        exact hk hn0
      · exact (mul_div_cancel₀ _ hn0).symm
    have hderiv_den_eq : deriv den 0 = logDeriv den 0 := by
      rw [logDeriv_apply, hden0, div_one]
    rw [hderiv_num_eq, hderiv_den_eq, hden0, hnum_deriv, hden_deriv]
    have hdiff_sum :
        (∑' n : ℕ, -q ^ (n + 1) / (1 + α * q ^ (n + 1))) - (∑' n : ℕ, -q ^ (n + 1)) =
          ∑' k : ℕ+, α * q ^ (2 * (k : ℕ)) / (1 + α * q ^ (k : ℕ)) := by
      rw [← hs1.tsum_sub hs2,
        tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ α * q ^ (2 * k) / (1 + α * q ^ k))]
      refine tsum_congr fun k ↦ ?_
      have hk1 : 1 + α * q ^ (k + 1) ≠ 0 := hreg ⟨k + 1, Nat.succ_pos k⟩
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega]
      calc -q ^ (k + 1) / (1 + α * q ^ (k + 1)) - -q ^ (k + 1)
          = (-q ^ (k + 1) + q ^ (k + 1) * (1 + α * q ^ (k + 1))) / (1 + α * q ^ (k + 1)) := by
            rw [add_div, mul_div_cancel_right₀ _ hk1]; ring
        _ = α * q ^ (k + 1 + (k + 1)) / (1 + α * q ^ (k + 1)) := by
            rw [pow_add]; congr 1; ring
    have hnum0 : num 0 = TauCeti.qPochhammerInf (-α * q) q := by simp [num]
    rw [one_pow, div_one, mul_one, ← mul_sub, hdiff_sum, hnum0]
  have hderiv_eq := Filter.EventuallyEq.deriv_eq hfun_eq
  rw [hderiv_eq, hd_rhs.deriv] at hderiv_sum
  simp_rw [hF_deriv] at hderiv_sum
  exact hderiv_sum

theorem tsum_weightedMissingOneCoeff (α : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hreg : ∀ k : ℕ+, 1 + α * q ^ (k : ℕ) ≠ 0) :
    (∑' n : ℕ, weightedMissingOneCoeff α n * q ^ n) =
      TauCeti.qPochhammerInf (-α * q) q *
        ∑' k : ℕ+, α * q ^ (2 * (k : ℕ)) / (1 + α * q ^ (k : ℕ)) :=
  (hasSum_weightedMissingOneCoeff α hq hreg).tsum_eq

end Papers.arxiv_2604_12557
