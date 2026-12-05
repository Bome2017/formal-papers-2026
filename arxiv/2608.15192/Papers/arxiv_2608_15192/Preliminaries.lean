module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inayat R. Bhat, "A Note on Frobenius
   Character Formula", arXiv:2608.15192, https://arxiv.org/abs/2608.15192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Symmetric Group Preliminaries, Alternants, and Frobenius's Character Formula

Formalizes Section 1 of Inayat R. Bhat, *"A Note on Frobenius Character Formula"*
(`arXiv:2608.15192`):

1. **Cycle-frequency parameterization and conjugate partitions** (`\label{eq:1}`–`\label{eq:4}`):
   bijection between cycle-frequency vectors `ν : Fin n → ℕ` with `∑ i, (i + 1) * ν i = n` and
   partitions `λ : Nat.Partition n`, conjugate row-length tail sums `λ'_j = ∑_{k ≥ j} ν_k`, and
   conjugacy class sizes `n! / ∏_{r ∈ K} r^{ν_r} ν_r!`.
2. **Hook-length formula and symmetric polynomial bases** (`\label{eq:5}`–`\label{eq:8}`):
   Specht module dimensions `f^λ = n! / ∏ h(i, j)`, Schur polynomials `s_λ` via semistandard
   Young tableaux, power sums `p_r = ∑_k X_k^r`, and multinomial expansions of `p_r^{ν_r}`.
3. **Signed and standard Vandermonde determinants, alternants, and Frobenius's formula**
   (`\label{eq:9}`–`\label{eq:16}`): the relation `D(x) = (-1)^{n(n-1)/2} V(x)`, staircase
   alternants `a_δ = (-1)^{⌊n/2⌋} V(x)`, Jacobi's bi-alternant formula `s_λ a_δ = a_{λ + δ}`,
   the power-sum to Schur transition `p_{(l)} = ∑_λ χ^λ_{(l)} s_λ`, and its inverse.

## Main declarations

- `Papers.arxiv_2608_15192.CycleFreq`: cycle-frequency vectors of weight `n`.
- `Papers.arxiv_2608_15192.partitionOfCycleFreq`,
  `Papers.arxiv_2608_15192.cycleFreqOfPartition`: bijection with `Nat.Partition n`.
- `Papers.arxiv_2608_15192.conjugate_rowLen_eq_sum_cycleFreq`: conjugate tail-sum identity.
- `Papers.arxiv_2608_15192.card_perm_partition_mul_prod_cycleFreq`: conjugacy class size.
- `Papers.arxiv_2608_15192.finrank_spechtModule_mul_prod_hookLength'`: hook-length dimension
  identity `f^λ ∏ h(i, j) = n!`.
- `Papers.arxiv_2608_15192.signedVandermonde`, `Papers.arxiv_2608_15192.vandermondePoly`:
  alternating and Vandermonde polynomials `D(x)` and `V(x)`.
- `Papers.arxiv_2608_15192.signedVandermonde_eq_neg_one_pow_mul_vandermondePoly`,
  `Papers.arxiv_2608_15192.alternant_staircase_eq_neg_one_pow_mul_vandermondePoly`:
  Vandermonde and staircase alternant sign identities.
- `Papers.arxiv_2608_15192.schurPoly_mul_alternant_staircase`: bi-alternant formula.
- `Papers.arxiv_2608_15192.psumPart_eq_sum_spechtCharValue_smul_schurPoly'`,
  `Papers.arxiv_2608_15192.factorial_smul_schurPoly_eq_sum_spechtCharValue`:
  Frobenius character formula and its inverse.

## Source correspondence

`file.tex`:
- `\label{s:1}`, `\label{eq:1}`–`\label{eq:4}`: `CycleFreq`, `activeCycles`,
  `partitionOfCycleFreq`, `cycleFreqOfPartition`, `conjugate_rowLen_eq_sum_cycleFreq`,
  `card_perm_partition_mul_prod_cycleFreq`.
- `\label{eq:5}`–`\label{eq:8}`: `finrank_spechtModule_mul_prod_hookLength'`,
  `psum_pow_eq_sum_piAntidiag`.
- `\label{eq:9}`–`\label{eq:16}`: `signedVandermonde`, `vandermondePoly`,
  `signedVandermonde_eq_neg_one_pow_mul_vandermondePoly`, `staircase`,
  `alternant_staircase_eq_neg_one_pow_mul_vandermondePoly`, `schurPoly_mul_alternant_staircase`,
  `psumPart_mul_signedVandermonde_eq_sum_alternant`,
  `psumPart_eq_sum_spechtCharValue_smul_schurPoly'`,
  `factorial_smul_schurPoly_eq_sum_spechtCharValue`.

## Formalization Notes

None in this module (the typographical subscript discrepancy in Appendix A item 3 `\label{c:ps}`
is documented in `README.md#formalization-notes` and `ExamplesAndTables.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2608_15192

open Finset MvPolynomial TauCeti

/-! ### Cycle-frequency vectors, conjugate partitions, and conjugacy class sizes -/

/-- A cycle-frequency vector `ν` for `S_n`, where `ν i` records the multiplicity `ν_{i+1}` of
cycles of length `i + 1` and `∑ i : Fin n, (i.1 + 1) * ν i = n`. -/
@[ext]
structure CycleFreq (n : ℕ) where
  /-- Multiplicity `ν_{i+1}` of `(i + 1)`-cycles for `i : Fin n`. -/
  freq : Fin n → ℕ
  /-- Total size condition `∑_{r=1}^n r ν_r = n`. -/
  weight_eq : ∑ i : Fin n, (i.1 + 1) * freq i = n

/-- The finset `K = {i : Fin n | 0 < ν.freq i}` of active cycle-length indices in `ν`. -/
def activeCycles {n : ℕ} (ν : CycleFreq n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < ν.freq i

@[simp]
theorem mem_activeCycles {n : ℕ} (ν : CycleFreq n) (i : Fin n) :
    i ∈ activeCycles ν ↔ 0 < ν.freq i := by
  simp [activeCycles]

/-- The multiset of parts induced by a cycle-frequency vector `ν`, containing `ν_{i+1}` copies of
`i + 1` for each `i : Fin n`. -/
def cycleFreqParts {n : ℕ} (ν : CycleFreq n) : Multiset ℕ :=
  ∑ i : Fin n, Multiset.replicate (ν.freq i) (i.1 + 1)

theorem cycleFreqParts_def {n : ℕ} (ν : CycleFreq n) :
    cycleFreqParts ν = ∑ i : Fin n, Multiset.replicate (ν.freq i) (i.1 + 1) := rfl

@[simp]
theorem count_cycleFreqParts {n : ℕ} (ν : CycleFreq n) (m : ℕ) :
    (cycleFreqParts ν).count m =
      if hm : 1 ≤ m ∧ m ≤ n then ν.freq ⟨m - 1, by omega⟩ else 0 := by
  simp only [cycleFreqParts, Multiset.count_sum', Multiset.count_replicate]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hm.1]
    · intro i _ hi
      have hi_lt := i.isLt
      have hne : i.1 + 1 ≠ m := fun h => hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro i _
    have hi_lt := i.isLt
    have hne : i.1 + 1 ≠ m := fun h => hm ⟨by omega, by omega⟩
    simp [hne]

/-- The partition of `n` associated to a cycle-frequency vector `ν`. -/
def partitionOfCycleFreq {n : ℕ} (ν : CycleFreq n) : Nat.Partition n where
  parts := cycleFreqParts ν
  parts_pos {m} hm := by
    rw [← Multiset.count_pos, count_cycleFreqParts] at hm
    split_ifs at hm with h
    · exact h.1
    · simp at hm
  parts_sum := by
    simp only [cycleFreqParts, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    simpa [mul_comm] using ν.weight_eq

@[simp]
theorem partitionOfCycleFreq_parts {n : ℕ} (ν : CycleFreq n) :
    (partitionOfCycleFreq ν).parts = cycleFreqParts ν := rfl

/-- The cycle-frequency vector of a partition `μ` of `n`, recording
`ν_{i+1} = μ.parts.count (i + 1)`. -/
def cycleFreqOfPartition {n : ℕ} (μ : Nat.Partition n) : CycleFreq n where
  freq i := μ.parts.count (i.1 + 1)
  weight_eq := by
    have hsub : μ.parts.toFinset ⊆ Finset.image (fun i : Fin n => i.1 + 1) Finset.univ := by
      intro m hm
      rw [Multiset.mem_toFinset] at hm
      have hpos := μ.parts_pos hm
      have hle := Nat.Partition.le_of_mem_parts hm
      exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    calc
      ∑ i : Fin n, (i.1 + 1) * μ.parts.count (i.1 + 1) =
          ∑ m ∈ Finset.image (fun i : Fin n => i.1 + 1) Finset.univ, m * μ.parts.count m := by
        rw [Finset.sum_image]
        intro i _ j _ hij
        have hi := i.isLt
        have hj := j.isLt
        exact Fin.ext (by dsimp at hij; omega)
      _ = ∑ m ∈ μ.parts.toFinset, m * μ.parts.count m := by
        symm
        refine Finset.sum_subset hsub fun m _ hm => ?_
        rw [Multiset.mem_toFinset] at hm
        simp [Multiset.count_eq_zero_of_notMem hm]
      _ = μ.parts.sum := by
        rw [Finset.sum_multiset_count]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_eq_mul, mul_comm]
      _ = n := μ.parts_sum

@[simp]
theorem cycleFreqOfPartition_freq {n : ℕ} (μ : Nat.Partition n) (i : Fin n) :
    (cycleFreqOfPartition μ).freq i = μ.parts.count (i.1 + 1) := rfl

@[simp]
theorem cycleFreqOfPartition_partitionOfCycleFreq {n : ℕ} (ν : CycleFreq n) :
    cycleFreqOfPartition (partitionOfCycleFreq ν) = ν := by
  ext i
  simp

@[simp]
theorem partitionOfCycleFreq_cycleFreqOfPartition {n : ℕ} (μ : Nat.Partition n) :
    partitionOfCycleFreq (cycleFreqOfPartition μ) = μ := by
  ext m
  simp only [partitionOfCycleFreq_parts, count_cycleFreqParts, cycleFreqOfPartition_freq]
  split_ifs with hm
  · simp [Nat.sub_add_cancel hm.1]
  · symm
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    exact hm ⟨μ.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩

/-- Bijection between cycle-frequency vectors of weight `n` and partitions of `n`. -/
def cycleFreqEquivPartition (n : ℕ) : CycleFreq n ≃ Nat.Partition n where
  toFun := partitionOfCycleFreq
  invFun := cycleFreqOfPartition
  left_inv := cycleFreqOfPartition_partitionOfCycleFreq
  right_inv := partitionOfCycleFreq_cycleFreqOfPartition

@[simp]
theorem cycleFreqEquivPartition_apply (n : ℕ) (ν : CycleFreq n) :
    cycleFreqEquivPartition n ν = partitionOfCycleFreq ν := rfl

@[simp]
theorem cycleFreqEquivPartition_symm_apply (n : ℕ) (μ : Nat.Partition n) :
    (cycleFreqEquivPartition n).symm μ = cycleFreqOfPartition μ := rfl

private theorem card_filter_gt_sum_replicate {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ)
    (j : ℕ) :
    (Multiset.filter (fun x => j < x) (∑ i ∈ s, f i)).card =
      ∑ i ∈ s, (Multiset.filter (fun x => j < x) (f i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ih, Finset.sum_insert ha]

/-- **Conjugate partition row-length formula**: the `j`-th row
length `λ_j` of the conjugate partition `(partitionOfCycleFreq ν).conjugate` equals the tail sum
`∑_{i : Fin n, j ≤ i} ν_{i+1}` (0-indexed), so `λ_j ≥ λ_{j+1}` and `ν_{j+1} = λ_j - λ_{j+1}`. -/
theorem conjugate_rowLen_eq_sum_cycleFreq {n : ℕ} (ν : CycleFreq n) (j : ℕ) :
    (YoungDiagram.ofPartition (partitionOfCycleFreq ν).conjugate).rowLen j =
      ∑ i : Fin n with j ≤ i.1, ν.freq i := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofPartition]
  simp only [partitionOfCycleFreq_parts, cycleFreqParts, card_filter_gt_sum_replicate]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hj : j ≤ i.1
  · have hfilt : Multiset.filter (fun x => j < x) (Multiset.replicate (ν.freq i) (i.1 + 1)) =
        Multiset.replicate (ν.freq i) (i.1 + 1) := by
      rw [Multiset.filter_eq_self]
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      omega
    simp [hj, hfilt]
  · have hfilt :
        Multiset.filter (fun x => j < x) (Multiset.replicate (ν.freq i) (i.1 + 1)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      omega
    simp [hj, hfilt]

/-- **Difference formula**: recovering `ν_{j+1} = λ_j - λ_{j+1}` from the
conjugate partition row lengths. -/
theorem cycleFreq_eq_conjugate_rowLen_sub {n : ℕ} (ν : CycleFreq n) (j : Fin n) :
    ν.freq j =
      (YoungDiagram.ofPartition (partitionOfCycleFreq ν).conjugate).rowLen j.1 -
        (YoungDiagram.ofPartition (partitionOfCycleFreq ν).conjugate).rowLen (j.1 + 1) := by
  rw [conjugate_rowLen_eq_sum_cycleFreq, conjugate_rowLen_eq_sum_cycleFreq]
  have hsplit : (Finset.univ.filter fun i : Fin n => j.1 ≤ i.1) =
      insert j (Finset.univ.filter fun i : Fin n => j.1 + 1 ≤ i.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  omega

/-- The centralizer weight `TauCeti.zPart (partitionOfCycleFreq ν)` equals
`∏ i ∈ activeCycles ν, (i + 1)^{ν_{i+1}} * ν_{i+1}!`. -/
theorem zPart_partitionOfCycleFreq_eq_prod_activeCycles {n : ℕ} (ν : CycleFreq n) :
    TauCeti.zPart (partitionOfCycleFreq ν) =
      ∏ i ∈ activeCycles ν, (i.1 + 1) ^ ν.freq i * Nat.factorial (ν.freq i) := by
  have hsub : (partitionOfCycleFreq ν).parts.toFinset ⊆
      (activeCycles ν).image (fun i : Fin n => i.1 + 1) := by
    intro m hm
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, partitionOfCycleFreq_parts,
      count_cycleFreqParts] at hm
    split_ifs at hm with h
    · refine Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
      simpa [mem_activeCycles] using hm
    · simp at hm
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · intro i _ j _ hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by dsimp at hij; omega)

/-- **Conjugacy class size formula**: the number of permutations in `S_n` with
cycle structure `ν` times `∏_{r ∈ K} r^{ν_r} ν_r!` equals `n !`. -/
theorem card_perm_partition_mul_prod_cycleFreq {n : ℕ} (ν : CycleFreq n) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = (partitionOfCycleFreq ν).parts} *
        ∏ i ∈ activeCycles ν, (i.1 + 1) ^ ν.freq i * Nat.factorial (ν.freq i) =
      Nat.factorial n := by
  rw [← zPart_partitionOfCycleFreq_eq_prod_activeCycles]
  exact TauCeti.card_partition_parts_mul_zPart_fin n (partitionOfCycleFreq ν)

/-- **Hook-length formula**: the degree `f^λ` of the irreducible Specht module `S^λ` times the
product of hook lengths of `λ` equals `n !`. -/
theorem finrank_spechtModule_mul_prod_hookLength' {n : ℕ} (μ : Nat.Partition n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) *
        ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c =
      Nat.factorial n :=
  TauCeti.finrank_spechtModule_mul_prod_hookLength μ

/-! ### Power sums, multinomial expansion, Vandermonde determinants, and alternants -/

/-- **Multinomial expansion of `p_r^m`**: expanding `(∑_j X_j^r)^m` over weak
compositions `k : Fin n → ℕ` summing to `m`. -/
theorem psum_pow_eq_sum_piAntidiag (n : ℕ) (R : Type*) [CommSemiring R] (r m : ℕ) :
    (MvPolynomial.psum (Fin n) R r) ^ m =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
        (Nat.multinomial Finset.univ k : MvPolynomial (Fin n) R) *
          ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ (r * k j) := by
  rw [MvPolynomial.psum, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pow_mul]

/-- The signed Vandermonde polynomial `D(x) = ∏_{i < j} (X_i - X_j)`. -/
noncomputable def signedVandermonde (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j)

theorem signedVandermonde_def (n : ℕ) (R : Type*) [CommRing R] :
    signedVandermonde n R = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := rfl

/-- The Vandermonde polynomial `V(x) = ∏_{i < j} (X_j - X_i)`. -/
noncomputable def vandermondePoly (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i)

theorem vandermondePoly_def (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) := rfl

/-- **Signed vs. standard Vandermonde determinant**:
`D(x) = (-1)^{n(n-1)/2} V(x)`. -/
theorem signedVandermonde_eq_neg_one_pow_mul_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    signedVandermonde n R =
      (-1 : MvPolynomial (Fin n) R) ^ (n * (n - 1) / 2) * vandermondePoly n R := by
  simp only [signedVandermonde, vandermondePoly]
  have hcard : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : m + 1 - 1 - (Fin.last m).1 = 0 := by
        dsimp [Fin.last]
        omega
      have hterm : ∀ i : Fin m, m + 1 - 1 - (i.castSucc).1 = (m - 1 - i.1) + 1 := fun i => by
        have := i.isLt
        simp only [Fin.val_castSucc]
        omega
      rw [hlast]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ih]
      cases m with
      | zero => simp
      | succ r =>
        have hsub : r + 1 + 1 - 1 = r + 1 := by omega
        have hsub2 : r + 1 - 1 = r := by omega
        have hmul : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        rw [hsub, hsub2]
        omega
  have hflip : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      (X i - X j : MvPolynomial (Fin n) R) = (-1) * (X j - X i) := fun i j _ => by ring
  have hprod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin n) R) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : MvPolynomial (Fin n) R)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => hflip i j hj
  rw [hprod]
  congr 1
  simp_rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, hcard]

/-- The staircase exponent vector `δ = (n - 1, n - 2, …, 1, 0)` on `Fin n`. -/
def staircase (n : ℕ) : Fin n → ℕ := fun j => n - 1 - j.1

@[simp]
theorem staircase_apply (n : ℕ) (j : Fin n) : staircase n j = n - 1 - j.1 := rfl

/-- Arithmetic identity `(-1)^{⌊n/2⌋} = (-1)^{n(n-1)/2}` in any ring `R`. -/
theorem neg_one_pow_div_two_eq_choose_two (R : Type*) [Ring R] (n : ℕ) :
    (-1 : R) ^ (n / 2) = (-1 : R) ^ (n * (n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · simp
    · have h1 : (m + 2) / 2 = m / 2 + 1 := by omega
      have h2 : (m + 2) * (m + 2 - 1) / 2 = m * (m - 1) / 2 + (2 * m + 1) := by
        cases m with
        | zero => simp
        | succ r =>
          have hsub1 : r + 1 + 2 - 1 = r + 2 := by omega
          have hsub2 : r + 1 - 1 = r := by omega
          have hmul : (r + 1 + 2) * (r + 2) = (r + 1) * r + 2 * (2 * (r + 1) + 1) := by ring
          rw [hsub1, hsub2]
          omega
      rw [h1, h2, pow_add, pow_add, ih m (by omega), pow_one,
        pow_add (-1 : R) (2 * m) 1, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- **Staircase alternant formula (line 135)**:
`a_δ = (-1)^{⌊n/2⌋} V(x) = (-1)^{n(n-1)/2} V(x)`. -/
theorem alternant_staircase_eq_neg_one_pow_mul_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    TauCeti.alternant (Fin n) R (staircase n) =
      (-1 : MvPolynomial (Fin n) R) ^ (n / 2) * vandermondePoly n R := by
  have hrev : staircase n = (fun j : Fin n => (j : ℕ)) ∘ Fin.revPerm := by
    ext j
    simp only [staircase, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hren : TauCeti.alternant (Fin n) R (staircase n) =
      MvPolynomial.rename Fin.revPerm
        (TauCeti.alternant (Fin n) R (fun j : Fin n => (j : ℕ))) := by
    rw [hrev, TauCeti.alternant_comp_perm, TauCeti.rename_alternant]
  rw [hren, TauCeti.alternant_fin_val_eq_vandermonde, map_prod]
  simp_rw [map_prod, map_sub, rename_X]
  have hbij : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (X (Fin.revPerm j) - X (Fin.revPerm i) : MvPolynomial (Fin n) R) =
      signedVandermonde n R := by
    simp only [signedVandermonde]
    rw [← Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun i => Finset.Ioi i)
      (fun p => X (Fin.revPerm p.2) - X (Fin.revPerm p.1)),
      ← Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun i => Finset.Ioi i)
      (fun p => X p.1 - X p.2)]
    refine Finset.prod_nbij'
      (fun p : Σ i : Fin n, Fin n => ⟨Fin.revPerm p.2, Fin.revPerm p.1⟩)
      (fun q : Σ i : Fin n, Fin n => ⟨Fin.revPerm q.2, Fin.revPerm q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and, Fin.revPerm_apply]
        at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and, Fin.revPerm_apply]
        at hq ⊢
      exact Fin.rev_lt_rev.mpr hq
    · intro p _
      ext <;> simp
    · intro q _
      ext <;> simp
    · intro p _
      rfl
  rw [hbij, signedVandermonde_eq_neg_one_pow_mul_vandermondePoly,
    ← neg_one_pow_div_two_eq_choose_two]

/-- **Jacobi's bi-alternant formula**: for any partition `μ` of `m` with at most
`n` parts, `s_μ · a_δ = a_{λ + δ}` in `n` variables, where
`λ_j = (YoungDiagram.ofPartition μ).rowLen j` and `δ_j = n - 1 - j`. -/
theorem schurPoly_mul_alternant_staircase (n : ℕ) (R : Type*) [CommRing R] {m : ℕ}
    (μ : Nat.Partition m) (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ n) :
    TauCeti.schurPoly (Fin n) R μ * TauCeti.alternant (Fin n) R (staircase n) =
      TauCeti.alternant (Fin n) R (fun j : Fin n =>
        (YoungDiagram.ofPartition μ).rowLen j.1 + staircase n j) := by
  have h := TauCeti.diagramSchurPoly_mul_alternant (R := R) n (YoungDiagram.ofPartition μ) hμ
  have hschur : TauCeti.schurPoly (Fin n) R μ =
      TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ) := by
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  rw [hschur]
  unfold staircase
  simpa [YoungDiagram.betaNumber_def] using h

/-- **Power-sum to Schur transition**:
`p_{(l)} = ∑_{λ ⊢ n} χ^λ_{(l)} s_λ`. -/
theorem psumPart_eq_sum_spechtCharValue_smul_schurPoly' {n : ℕ} (R : Type*) [CommRing R]
    (ρ : Nat.Partition n) :
    MvPolynomial.psumPart (Fin n) R ρ =
      ∑ l : Nat.Partition n, TauCeti.spechtCharValue l ρ • TauCeti.schurPoly (Fin n) R l :=
  TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly R ρ

/-- **Frobenius's character formula in alternant form**:
`p_{(l)} D(x) = ∑_{λ ⊢ n} χ^λ_{(l)} a_{λ + δ}`. -/
theorem psumPart_mul_signedVandermonde_eq_sum_alternant {n : ℕ} (R : Type*) [CommRing R]
    (ρ : Nat.Partition n) :
    MvPolynomial.psumPart (Fin n) R ρ * signedVandermonde n R =
      ∑ l : Nat.Partition n,
        TauCeti.spechtCharValue l ρ •
          TauCeti.alternant (Fin n) R (fun j : Fin n =>
            (YoungDiagram.ofPartition l).rowLen j.1 + staircase n j) := by
  rw [signedVandermonde_eq_neg_one_pow_mul_vandermondePoly,
    ← neg_one_pow_div_two_eq_choose_two (MvPolynomial (Fin n) R) n,
    mul_comm (MvPolynomial.psumPart (Fin n) R ρ),
    ← alternant_staircase_eq_neg_one_pow_mul_vandermondePoly,
    psumPart_eq_sum_spechtCharValue_smul_schurPoly', Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : (YoungDiagram.ofPartition l).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_ofPartition]
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    refine le_trans ?_ l.parts_sum.le
    have hpos : ∀ x ∈ l.parts, 1 ≤ x := fun x hx => l.parts_pos hx
    generalize l.parts = s at hpos ⊢
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
      have hs := ih fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
      omega
  rw [mul_smul_comm, mul_comm, schurPoly_mul_alternant_staircase n R l hl]

/-- **Inverse Frobenius transition**:
`n! • s_μ = ∑_{ρ ⊢ n} (n! / z_ρ) χ^μ_ρ • p_ρ`. -/
theorem factorial_smul_schurPoly_eq_sum_spechtCharValue {n : ℕ} (R : Type*) [CommRing R]
    (μ : Nat.Partition n) :
    Nat.factorial n • TauCeti.schurPoly (Fin n) R μ =
      ∑ ρ : Nat.Partition n,
        ((Nat.factorial n / TauCeti.zPart ρ : ℕ) * TauCeti.spechtCharValue μ ρ) •
          MvPolynomial.psumPart (Fin n) R ρ := by
  rw [← TauCeti.sum_spechtChar_smul_psumPart (σ := Fin n) R μ]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun π => (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π))
    (fun π => TauCeti.spechtChar μ π • MvPolynomial.psumPart (Fin n) R π.partition)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hterm : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π) = ρ),
      TauCeti.spechtChar μ π • MvPolynomial.psumPart (Fin n) R π.partition =
        TauCeti.spechtCharValue μ ρ • MvPolynomial.psumPart (Fin n) R ρ := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    have hp := TauCeti.psumPart_eq_psumPart_partition (σ := Fin n) R
      ((TauCeti.partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm
    rw [TauCeti.spechtChar_eq_value μ π, ← hp, hπ.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℤ,
    smul_smul]
  refine congrArg (· • MvPolynomial.psumPart (Fin n) R ρ)
    (congrArg (· * TauCeti.spechtCharValue μ ρ) (congrArg Nat.cast ?_))
  have hcard : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π) = ρ)).card =
      Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = ρ.parts} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun π => ?_)
    constructor
    · intro h
      rw [← h]
      exact (TauCeti.parts_partitionEquivConjClasses_symm_mk n π).symm
    · intro h
      have hparts : ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π)).parts =
          ρ.parts := (TauCeti.parts_partitionEquivConjClasses_symm_mk n π).trans h
      exact Nat.Partition.ext hparts
  rw [hcard, TauCeti.card_partition_parts_div_zPart_fin]

end Papers.arxiv_2608_15192
