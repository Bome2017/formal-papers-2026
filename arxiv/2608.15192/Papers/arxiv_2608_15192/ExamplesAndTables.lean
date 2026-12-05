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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_15192.WedgeFormula

/-!
# Worked Examples, Character Tables, and Appendix Computations for `S_2` and `S_3`

Formalizes the worked computations, tables, and appendix expansions of Inayat R. Bhat,
*"A Note on Frobenius Character Formula"* (`arXiv:2608.15192`):

1. **Row-permutation sign example (Section 2, line 188)**: for `K = {2, 4, 6} ⊂ {1, …, 6}`
   (encoded on `Fin 6` as `{1, 3, 5}`), `blockRowPerm K` has permutation sign `+1`
   (`(1 2 4)(3 6 5)` in 1-indexed cycle notation, 4 transpositions).
2. **`S_2` wedge calculations and subgroup reduction (Section 2,
`\label{eq:ex1}`–`\label{eq:28}`)**: every row and the total of Table 1 for class `(1^2)`, the
Schur-basis
   expansions `p_{(1^2)} = s_{(2)} + s_{(1,1)}` and `p_{(2)} = s_{(2)} - s_{(1,1)}`, stability
   at `x_3 = 0`, and subgroup reduction to `S_1 ⊂ S_2`.
3. **Appendix A**:
   - Explicit expressions for all seven Schur polynomials `s_{(0)}, s_{(1)}, s_{(2)}, s_{(1,1)},
     s_{(3)}, s_{(2,1)}, s_{(1,1,1)}` in three variables.
   - Power-sum to Schur expansions `p_{(1)} = s_{(1)}`, `p_{(2)} = s_{(2)} - s_{(1,1)}`, and
     the repaired identity `p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1,1)}`,
     together with a Lean counterexample showing that the printed line 303 formula
     `p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1)}` does not hold.
   - Exact entries of the irreducible character tables of `S_2` and `S_3` on
     `TauCeti.spechtCharValue`.
4. **Appendix B**:
   individual composition-row determinants, total sums, intermediate `D(x_1, x_2, x_3)` subgroup
   factorizations (with the `-1` sign from `D(x_1, x_2, x_3) = -V(x_1, x_2, x_3)` in Tables 3
   and 4), and final Schur-basis `V(x_1, x_2, x_3)` expansions for all three conjugacy classes
   `(1^3)`, `(1, 2)`, and `(3)` of `S_3`.

## Source correspondence

`file.tex`:
- Section 2, line 188: `sign_blockRowPerm_even6`.
- Section 2, `\label{eq:ex1}`–`\label{eq:28}`, `\label{tab:t1}`: `s2_table1_row_2_0`,
  `s2_table1_row_0_2`, `s2_table1_row_1_1`, `s2_table1_total`, `s2_psum_one_sq_schur`,
  `s2_psum_two_schur`, `s2_subgroup_reduction_one_sq`, `s2_subgroup_reduction_two`.
- Appendix A, `\label{t:a1}`: `schur3_zero`, `schur3_one`, `schur3_two`, `schur3_one_one`,
  `schur3_three`, `schur3_two_one`, `schur3_one_one_one`.
- Appendix A, `\label{c:ps}`: `psum3_one_schur`, `psum3_two_schur`, `psum3_three_schur_repaired`,
  `psum3_three_line303_counterexample`.
- Appendix A, `\label{tab:tab}`: `spechtCharValue_s2_table`,
  `spechtCharValue_s3_table`.
- Appendix B, `\label{tab:t4}`:
  `s3_table2_rows`, `s3_table2_summary`, `s3_table3_rows`, `s3_table3_summary`,
  `s3_table3_line366_counterexample`, `s3_table4_rows`, `s3_table4_summary`,
  `s3_table4_line381_counterexample`.

## Formalization Notes

- Appendix A, item 3 of `\label{c:ps}` (line 303): printed as
  `p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1)}`, omitting the third `1` in the subscript of
  `s_{(1,1,1)}`. Formalized in `psum3_three_line303_counterexample` and repaired in
  `psum3_three_schur_repaired`.
- Appendix B, Tables 3 and 4 (`\label{tab:t3}` lines 366–367 and `\label{tab:t4}` line 381):
  substitutes `D(x_1, x_2, x_3)` for `V(x_1, x_2, x_3)` without the `-1` factor from
  `D(x_1, x_2, x_3) = (-1)^{3(3-1)/2} V(x_1, x_2, x_3) = -V(x_1, x_2, x_3)`.
  Formalized in `s3_table3_line366_counterexample` and `s3_table4_line381_counterexample`, and
  repaired in `s3_table3_summary` and `s3_table4_summary`.
-/

@[expose] public section

namespace Papers.arxiv_2608_15192

open Finset MvPolynomial TauCeti

/-! ### Row-permutation sign example (Section 2, line 188) -/

private lemma orderIsoOfFin_two_eq {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 2)
    (a b : Fin n) (hab : a.1 < b.1) (hS : ∀ x ∈ S, x = a ∨ x = b) :
    (S.orderIsoOfFin hcard 0).1 = a ∧ (S.orderIsoOfFin hcard 1).1 = b := by
  have h01 : (S.orderIsoOfFin hcard 0).1.1 < (S.orderIsoOfFin hcard 1).1.1 :=
    (S.orderIsoOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
  have hm0 : (S.orderIsoOfFin hcard 0).1.1 = a.1 ∨ (S.orderIsoOfFin hcard 0).1.1 = b.1 :=
    (hS _ (S.orderIsoOfFin hcard 0).2).imp (congrArg Fin.val) (congrArg Fin.val)
  have hm1 : (S.orderIsoOfFin hcard 1).1.1 = a.1 ∨ (S.orderIsoOfFin hcard 1).1.1 = b.1 :=
    (hS _ (S.orderIsoOfFin hcard 1).2).imp (congrArg Fin.val) (congrArg Fin.val)
  constructor <;> ext <;> omega

private lemma orderIsoOfFin_three_eq {n : ℕ} (S : Finset (Fin n)) (hcard : S.card = 3)
    (a b c : Fin n) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hS : ∀ x ∈ S, x = a ∨ x = b ∨ x = c) :
    (S.orderIsoOfFin hcard 0).1 = a ∧
    (S.orderIsoOfFin hcard 1).1 = b ∧
    (S.orderIsoOfFin hcard 2).1 = c := by
  have h01 : (S.orderIsoOfFin hcard 0).1.1 < (S.orderIsoOfFin hcard 1).1.1 :=
    (S.orderIsoOfFin hcard).strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (S.orderIsoOfFin hcard 1).1.1 < (S.orderIsoOfFin hcard 2).1.1 :=
    (S.orderIsoOfFin hcard).strictMono (by decide : (1 : Fin 3) < 2)
  have hm0 : (S.orderIsoOfFin hcard 0).1.1 = a.1 ∨ (S.orderIsoOfFin hcard 0).1.1 = b.1 ∨
      (S.orderIsoOfFin hcard 0).1.1 = c.1 := by
    rcases hS _ (S.orderIsoOfFin hcard 0).2 with h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl (congrArg Fin.val h))
    · exact Or.inr (Or.inr (congrArg Fin.val h))
  have hm1 : (S.orderIsoOfFin hcard 1).1.1 = a.1 ∨ (S.orderIsoOfFin hcard 1).1.1 = b.1 ∨
      (S.orderIsoOfFin hcard 1).1.1 = c.1 := by
    rcases hS _ (S.orderIsoOfFin hcard 1).2 with h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl (congrArg Fin.val h))
    · exact Or.inr (Or.inr (congrArg Fin.val h))
  have hm2 : (S.orderIsoOfFin hcard 2).1.1 = a.1 ∨ (S.orderIsoOfFin hcard 2).1.1 = b.1 ∨
      (S.orderIsoOfFin hcard 2).1.1 = c.1 := by
    rcases hS _ (S.orderIsoOfFin hcard 2).2 with h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl (congrArg Fin.val h))
    · exact Or.inr (Or.inr (congrArg Fin.val h))
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> omega

/-- For `K = {2, 4, 6} ⊂ {1, …, 6}` (encoded on `Fin 6` as `{1, 3, 5}`), `blockRowPerm K` equals
the 4-transposition permutation `(0 1 3)(2 5 4)` and therefore has sign `+1`. -/
theorem sign_blockRowPerm_even6 :
    Equiv.Perm.sign
      (blockRowPerm ({⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 6))) = 1 := by
  set K : Finset (Fin 6) := {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩}
  have hKcard : K.card = 3 := by decide
  have hKccard : Kᶜ.card = 3 := by decide
  obtain ⟨hf0, hf1, hf2⟩ :=
    orderIsoOfFin_three_eq K hKcard 1 3 5 (by decide) (by decide) (by decide)
  obtain ⟨hg0, hg1, hg2⟩ :=
    orderIsoOfFin_three_eq Kᶜ hKccard 0 2 4 (by decide) (by decide) (by decide)
  have hperm : blockRowPerm K =
      Equiv.swap (0 : Fin 6) 3 * Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 2 5 := by
    ext i
    fin_cases i
    · rw [blockRowPerm_apply_lt K (by dsimp; omega)]; dsimp only; exact congrArg Fin.val hf0
    · rw [blockRowPerm_apply_lt K (by dsimp; omega)]; dsimp only; exact congrArg Fin.val hf1
    · rw [blockRowPerm_apply_lt K (by dsimp; omega)]; dsimp only; exact congrArg Fin.val hf2
    · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
      have hidx : (⟨3 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [hKcard]
      rw [hidx]; exact congrArg Fin.val hg0
    · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
      have hidx : (⟨4 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [hKcard]
      rw [hidx]; exact congrArg Fin.val hg1
    · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
      have hidx : (⟨5 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨2, by omega⟩ := by
        apply Fin.ext; simp [hKcard]
      rw [hidx]; exact congrArg Fin.val hg2
  rw [hperm, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 5)]
  norm_num

/-! ### Partition constructors for `n = 0, 1, 2, 3` -/

/-- The unique partition `(0)` of `0`. -/
def part0 : Nat.Partition 0 where
  parts := 0
  parts_pos hi := absurd hi (Multiset.notMem_zero _)
  parts_sum := rfl

/-- The unique partition `(1)` of `1`. -/
def part1 : Nat.Partition 1 where
  parts := {1}
  parts_pos hi := by
    rw [Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

/-- The partition `(2)` of `2`. -/
def part2 : Nat.Partition 2 where
  parts := {2}
  parts_pos hi := by
    rw [Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

/-- The partition `(1, 1)` of `2`. -/
def part11 : Nat.Partition 2 where
  parts := {1, 1}
  parts_pos hi := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

/-- The partition `(3)` of `3`. -/
def part3 : Nat.Partition 3 where
  parts := {3}
  parts_pos hi := by
    rw [Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

/-- The partition `(2, 1)` of `3`. -/
def part21 : Nat.Partition 3 where
  parts := {2, 1}
  parts_pos hi := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

/-- The partition `(1, 1, 1)` of `3`. -/
def part111 : Nat.Partition 3 where
  parts := {1, 1, 1}
  parts_pos hi := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := rfl

private lemma part2_ne_part11 : part2 ≠ part11 := by
  intro h
  have h1 := congrArg (fun p : Nat.Partition 2 => p.parts.count 2) h
  simp [part2, part11] at h1

private lemma part3_ne_part21 : part3 ≠ part21 := by
  intro h
  have h1 := congrArg (fun p : Nat.Partition 3 => p.parts.count 3) h
  simp [part3, part21] at h1

private lemma part3_ne_part111 : part3 ≠ part111 := by
  intro h
  have h1 := congrArg (fun p : Nat.Partition 3 => p.parts.count 3) h
  simp [part3, part111] at h1

private lemma part21_ne_part111 : part21 ≠ part111 := by
  intro h
  have h1 := congrArg (fun p : Nat.Partition 3 => p.parts.count 2) h
  simp [part21, part111] at h1

private lemma univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {part2, part11} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨ν, rfl⟩ := (cycleFreqEquivPartition 2).surjective p
  have hw := ν.weight_eq
  rw [Fin.sum_univ_two] at hw
  have h0 : ν.freq 0 = 2 ∨ ν.freq 0 = 0 := by omega
  rcases h0 with h0 | h0
  · right
    have h1 : ν.freq 1 = 0 := by omega
    ext m
    simp only [cycleFreqEquivPartition_apply, partitionOfCycleFreq_parts,
      count_cycleFreqParts, part11, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    rcases m with _ | _ | _ | m
    · simp
    · simp [h0]
    · simp [h1]
    · simp
  · left
    have h1 : ν.freq 1 = 1 := by omega
    ext m
    simp only [cycleFreqEquivPartition_apply, partitionOfCycleFreq_parts,
      count_cycleFreqParts, part2, Multiset.count_singleton]
    rcases m with _ | _ | _ | m
    · simp
    · simp [h0]
    · simp [h1]
    · simp

private lemma univ_partition_three :
    (Finset.univ : Finset (Nat.Partition 3)) = {part3, part21, part111} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨ν, rfl⟩ := (cycleFreqEquivPartition 3).surjective p
  have hw := ν.weight_eq
  rw [Fin.sum_univ_three] at hw
  have hcase : (ν.freq 0 = 3 ∧ ν.freq 1 = 0 ∧ ν.freq 2 = 0) ∨
      (ν.freq 0 = 1 ∧ ν.freq 1 = 1 ∧ ν.freq 2 = 0) ∨
      (ν.freq 0 = 0 ∧ ν.freq 1 = 0 ∧ ν.freq 2 = 1) := by omega
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · right; right
    ext m
    simp only [cycleFreqEquivPartition_apply, partitionOfCycleFreq_parts,
      count_cycleFreqParts, part111, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    rcases m with _ | _ | _ | _ | m
    · simp
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp
  · right; left
    ext m
    simp only [cycleFreqEquivPartition_apply, partitionOfCycleFreq_parts,
      count_cycleFreqParts, part21, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    rcases m with _ | _ | _ | _ | m
    · simp
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp
  · left
    ext m
    simp only [cycleFreqEquivPartition_apply, partitionOfCycleFreq_parts,
      count_cycleFreqParts, part3, Multiset.count_singleton]
    rcases m with _ | _ | _ | _ | m
    · simp
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp

private lemma sum_partition_two {M : Type*} [AddCommMonoid M] (f : Nat.Partition 2 → M) :
    ∑ p : Nat.Partition 2, f p = f part2 + f part11 := by
  rw [univ_partition_two, Finset.sum_pair part2_ne_part11]

private lemma sum_partition_three {M : Type*} [AddCommMonoid M] (f : Nat.Partition 3 → M) :
    ∑ p : Nat.Partition 3, f p = f part3 + f part21 + f part111 := by
  rw [univ_partition_three, Finset.sum_insert, Finset.sum_pair part21_ne_part111, ← add_assoc]
  simp [part3_ne_part21, part3_ne_part111]

/-! ### Helper lemmas for concrete 2-variable and 3-variable evaluations -/

private lemma vandermondePoly_two :
    vandermondePoly 2 ℤ = (X 1 - X 0 : MvPolynomial (Fin 2) ℤ) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [vandermondePoly_def]
  simp [Fin.prod_univ_two, h0, h1]

private lemma signedVandermonde_two :
    signedVandermonde 2 ℤ = (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [signedVandermonde_def]
  simp [Fin.prod_univ_two, h0, h1]

private lemma alternant_staircase_two :
    TauCeti.alternant (Fin 2) ℤ (staircase 2) = (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) := by
  rw [alternant_staircase_eq_neg_one_pow_mul_vandermondePoly, vandermondePoly_two]
  norm_num

private lemma vandermondePoly_three :
    vandermondePoly 3 ℤ =
      ((X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1) : MvPolynomial (Fin 3) ℤ) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [vandermondePoly_def]
  simp [Fin.prod_univ_three, h0, h1, h2]

private lemma signedVandermonde_three :
    signedVandermonde 3 ℤ =
      ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) ℤ) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [signedVandermonde_def]
  simp [Fin.prod_univ_three, h0, h1, h2]

private lemma alternant_staircase_three :
    TauCeti.alternant (Fin 3) ℤ (staircase 3) =
      (-((X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1)) : MvPolynomial (Fin 3) ℤ) := by
  rw [alternant_staircase_eq_neg_one_pow_mul_vandermondePoly, vandermondePoly_three]
  norm_num

private lemma alternant_staircase_two_ne_zero :
    TauCeti.alternant (Fin 2) ℤ (staircase 2) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℤ)) h
  rw [alternant_staircase_two] at hev
  simp at hev

private lemma alternant_staircase_three_ne_zero :
    TauCeti.alternant (Fin 3) ℤ (staircase 3) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 1, 2] : Fin 3 → ℤ)) h
  rw [alternant_staircase_three] at hev
  simp at hev

private lemma rowLen_ofPartition_le_two {m : ℕ} (μ : Nat.Partition m)
    (hcard : μ.parts.card ≤ 2) :
    (YoungDiagram.ofPartition μ).colLen 0 ≤ 2 := by
  rw [YoungDiagram.colLen_ofPartition]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard

private lemma rowLen_ofPartition_le_three {m : ℕ} (μ : Nat.Partition m)
    (hcard : μ.parts.card ≤ 3) :
    (YoungDiagram.ofPartition μ).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_ofPartition]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard

private lemma alternant_fin_three_eq (α : Fin 3 → ℕ) :
    TauCeti.alternant (Fin 3) ℤ α =
      (X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 - X 0 ^ α 0 * X 1 ^ α 2 * X 2 ^ α 1 -
       X 0 ^ α 1 * X 1 ^ α 0 * X 2 ^ α 2 + X 0 ^ α 1 * X 1 ^ α 2 * X 2 ^ α 0 +
       X 0 ^ α 2 * X 1 ^ α 0 * X 2 ^ α 1 - X 0 ^ α 2 * X 1 ^ α 1 * X 2 ^ α 0 :
        MvPolynomial (Fin 3) ℤ) := by
  rw [TauCeti.alternant_def]
  simp only [Matrix.det_fin_three, Matrix.of_apply]

private lemma alternant_fin_two_eq (α : Fin 2 → ℕ) :
    TauCeti.alternant (Fin 2) ℤ α =
      (X 0 ^ α 0 * X 1 ^ α 1 - X 0 ^ α 1 * X 1 ^ α 0 : MvPolynomial (Fin 2) ℤ) := by
  rw [TauCeti.alternant_def]
  simp only [Matrix.det_fin_two, Matrix.of_apply]

/-! ### Appendix A, Table `\label{t:a1}`: Schur polynomials in three variables -/

/-- Table `\label{t:a1}` row 1: `s_{(0)}(x_1, x_2, x_3) = 1`. -/
theorem schur3_zero :
    TauCeti.schurPoly (Fin 3) ℤ part0 = (1 : MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part0
    (rowLen_ofPartition_le_three part0 (by simp [part0])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part0, Multiset.sort_zero]
  ring

/-- Table `\label{t:a1}` row 2: `s_{(1)}(x_1, x_2, x_3) = x_1 + x_2 + x_3`. -/
theorem schur3_one :
    TauCeti.schurPoly (Fin 3) ℤ part1 = (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part1
    (rowLen_ofPartition_le_three part1 (by simp [part1])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part1, Multiset.sort_singleton]
  ring

/-- Table `\label{t:a1}` row 3:
`s_{(2)}(x_1, x_2, x_3) = x_1^2 + x_1 x_2 + x_1 x_3 + x_2^2 + x_2 x_3 + x_3^2`. -/
theorem schur3_two :
    TauCeti.schurPoly (Fin 3) ℤ part2 =
      (X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 ^ 2 + X 1 * X 2 + X 2 ^ 2 :
        MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part2
    (rowLen_ofPartition_le_three part2 (by simp [part2])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part2, Multiset.sort_singleton]
  ring

/-- Table `\label{t:a1}` row 4: `s_{(1,1)}(x_1, x_2, x_3) = x_1 x_2 + x_1 x_3 + x_2 x_3`. -/
theorem schur3_one_one :
    TauCeti.schurPoly (Fin 3) ℤ part11 =
      (X 0 * X 1 + X 0 * X 2 + X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part11
    (rowLen_ofPartition_le_three part11 (by simp [part11])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part11, Multiset.insert_eq_cons,
    Multiset.sort_cons, Multiset.sort_singleton]
  ring

/-- Table `\label{t:a1}` row 5: `s_{(3)}(x_1, x_2, x_3)`. -/
theorem schur3_three :
    TauCeti.schurPoly (Fin 3) ℤ part3 =
      (X 0 ^ 3 + X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + X 0 * X 1 * X 2 +
       X 0 * X 2 ^ 2 + X 1 ^ 3 + X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 + X 2 ^ 3 :
        MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part3
    (rowLen_ofPartition_le_three part3 (by simp [part3])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part3, Multiset.sort_singleton]
  ring

/-- Table `\label{t:a1}` row 6: `s_{(2,1)}(x_1, x_2, x_3)`. -/
theorem schur3_two_one :
    TauCeti.schurPoly (Fin 3) ℤ part21 =
      (X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 + 2 * X 0 * X 1 * X 2 +
       X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 :
        MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part21
    (rowLen_ofPartition_le_three part21 (by simp [part21])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part21, Multiset.insert_eq_cons,
    Multiset.sort_cons, Multiset.sort_singleton]
  ring

/-- Table `\label{t:a1}` row 7: `s_{(1,1,1)}(x_1, x_2, x_3) = x_1 x_2 x_3`. -/
theorem schur3_one_one_one :
    TauCeti.schurPoly (Fin 3) ℤ part111 = (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_three_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 3 ℤ part111
    (rowLen_ofPartition_le_three part111 (by simp [part111])),
    alternant_fin_three_eq, alternant_staircase_three]
  simp [YoungDiagram.rowLen_ofPartition, part111, Multiset.insert_eq_cons,
    Multiset.sort_cons, Multiset.sort_singleton]
  ring

/-! ### Schur polynomials in two variables and stability (`x_3 = 0`, Section 2 line 236) -/

/-- Two-variable Schur polynomial `s_{(2)}(x_1, x_2) = x_1^2 + x_1 x_2 + x_2^2`. -/
theorem schur2_two :
    TauCeti.schurPoly (Fin 2) ℤ part2 =
      (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_two_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 2 ℤ part2
    (rowLen_ofPartition_le_two part2 (by simp [part2])),
    alternant_fin_two_eq, alternant_staircase_two]
  simp [YoungDiagram.rowLen_ofPartition, part2, Multiset.sort_singleton]
  ring

/-- Two-variable Schur polynomial `s_{(1,1)}(x_1, x_2) = x_1 x_2`. -/
theorem schur2_one_one :
    TauCeti.schurPoly (Fin 2) ℤ part11 = (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
  refine mul_right_cancel₀ alternant_staircase_two_ne_zero ?_
  rw [schurPoly_mul_alternant_staircase 2 ℤ part11
    (rowLen_ofPartition_le_two part11 (by simp [part11])),
    alternant_fin_two_eq, alternant_staircase_two]
  simp [YoungDiagram.rowLen_ofPartition, part11, Multiset.insert_eq_cons,
    Multiset.sort_cons, Multiset.sort_singleton]
  ring

/-- Stability of Schur functions under setting `x_3 = 0` (Section 2, line 236). -/
theorem schur3_eval_zero_eq_schur2 :
    let subst := MvPolynomial.aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) ℤ)
    subst (TauCeti.schurPoly (Fin 3) ℤ part2) = TauCeti.schurPoly (Fin 2) ℤ part2 ∧
    subst (TauCeti.schurPoly (Fin 3) ℤ part11) = TauCeti.schurPoly (Fin 2) ℤ part11 := by
  dsimp
  rw [schur3_two, schur3_one_one, schur2_two, schur2_one_one]
  constructor <;> simp

/-! ### Section 2: `S_2` worked examples, Table 1, and subgroup reduction -/

/-- Cycle-frequency profile `(1^2)` for `S_2`. -/
def cycleFreq_s2_one_sq : CycleFreq 2 where
  freq := ![2, 0]
  weight_eq := by decide

/-- Cycle-frequency profile `(2)` for `S_2`. -/
def cycleFreq_s2_two : CycleFreq 2 where
  freq := ![0, 1]
  weight_eq := by decide

/-- The three weak compositions of `2` into `2` parts for Table 1. -/
def comp_s2 (a b : ℕ) : ({0} : Finset (Fin 2)) → Fin 2 → ℕ :=
  fun _ => ![a, b]

private lemma psum_two_one :
    MvPolynomial.psum (Fin 2) ℤ 1 = (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := by
  simp [MvPolynomial.psum, Fin.sum_univ_two]

private lemma psum_two_two :
    MvPolynomial.psum (Fin 2) ℤ 2 = (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) := by
  simp [MvPolynomial.psum, Fin.sum_univ_two]

private lemma psumPart_s2_one_sq :
    MvPolynomial.psumPart (Fin 2) ℤ part11 =
      ((X 0 + X 1) ^ 2 : MvPolynomial (Fin 2) ℤ) := by
  simp [MvPolynomial.psumPart, part11, Multiset.insert_eq_cons]
  ring

private lemma psumPart_s2_two :
    MvPolynomial.psumPart (Fin 2) ℤ part2 =
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) := by
  simp [MvPolynomial.psumPart, part2, psum_two_two]

private lemma blockRowPerm_fin2_zero_eq_one :
    blockRowPerm ({0} : Finset (Fin 2)) = 1 := by
  set K : Finset (Fin 2) := {0}
  have hKcard : K.card = 1 := by decide
  have hKccard : Kᶜ.card = 1 := by decide
  ext i
  fin_cases i
  · rw [blockRowPerm_apply_lt K (by dsimp; omega)]
    dsimp only
    exact congrArg Fin.val (Finset.mem_singleton.mp (K.orderIsoOfFin hKcard 0).2)
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    have hidx : (⟨1 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [hKcard]
    rw [hidx]
    have hm := (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).2
    have hcases : (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = 0 ∨
        (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = 1 := by
      generalize (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = y
      fin_cases y <;> simp
    rcases hcases with hx | hx
    · rw [hx] at hm; simp [K] at hm
    · exact congrArg Fin.val hx

private lemma det_wedgeBlock_s2_one_sq (a b : ℕ) :
    Matrix.det ((wedgeBlockMatrix ℤ ({0} : Finset (Fin 2)) (comp_s2 a b)).submatrix
      (blockRowPerm ({0} : Finset (Fin 2))) id) =
      (((rowComposeCoeff (a + b) ![a, b] 0 : ℤ) : MvPolynomial (Fin 2) ℤ) *
          X 0 ^ (a - 1) * (X 1 ^ (1 + b)) -
       ((rowComposeCoeff (a + b) ![a, b] 1 : ℤ) : MvPolynomial (Fin 2) ℤ) *
          X 1 ^ (b - 1) * (X 0 ^ (1 + a))) := by
  rw [blockRowPerm_fin2_zero_eq_one, wedgeBlockMatrix_def]
  have hdef : (default : ({0} : Finset (Fin 2))) = ⟨0, by decide⟩ := Subsingleton.elim _ _
  simp only [Matrix.det_fin_two, comp_s2, Fin.sum_univ_two,
    Fintype.prod_unique, hdef]
  norm_num [Fin.isValue]

/-- Table 1 row 1: `(k_{1,1}, k_{1,2}) = (2, 0)` yields `p_{(1)} x_1 x_2`. -/
theorem s2_table1_row_2_0 :
    (MvPolynomial.psum (Fin 2) ℤ 1) *
      (Equiv.Perm.sign (blockRowPerm ({0} : Finset (Fin 2))) •
        Matrix.det ((wedgeBlockMatrix ℤ ({0} : Finset (Fin 2)) (comp_s2 2 0)).submatrix
          (blockRowPerm ({0} : Finset (Fin 2))) id)) =
      MvPolynomial.psum (Fin 2) ℤ 1 * (X 0 * X 1) := by
  rw [det_wedgeBlock_s2_one_sq, blockRowPerm_fin2_zero_eq_one, map_one, one_smul]
  have hc0 : rowComposeCoeff (2 + 0) ![2, 0] 0 = 1 := by decide
  have hc1 : rowComposeCoeff (2 + 0) ![2, 0] 1 = 0 := by decide
  rw [hc0, hc1]
  congr 1
  norm_num

/-- Table 1 row 2: `(k_{1,1}, k_{1,2}) = (0, 2)` yields `-p_{(1)} x_1 x_2`. -/
theorem s2_table1_row_0_2 :
    (MvPolynomial.psum (Fin 2) ℤ 1) *
      (Equiv.Perm.sign (blockRowPerm ({0} : Finset (Fin 2))) •
        Matrix.det ((wedgeBlockMatrix ℤ ({0} : Finset (Fin 2)) (comp_s2 0 2)).submatrix
          (blockRowPerm ({0} : Finset (Fin 2))) id)) =
      -(MvPolynomial.psum (Fin 2) ℤ 1 * (X 0 * X 1)) := by
  rw [det_wedgeBlock_s2_one_sq, blockRowPerm_fin2_zero_eq_one, map_one, one_smul, ← mul_neg]
  have hc0 : rowComposeCoeff (0 + 2) ![0, 2] 0 = 0 := by decide
  have hc1 : rowComposeCoeff (0 + 2) ![0, 2] 1 = 1 := by decide
  rw [hc0, hc1]
  congr 1
  norm_num
  ring

/-- Table 1 row 3: `(k_{1,1}, k_{1,2}) = (1, 1)` yields
`p_{(1)} (x_2^2 - x_1^2)`. -/
theorem s2_table1_row_1_1 :
    (MvPolynomial.psum (Fin 2) ℤ 1) *
      (Equiv.Perm.sign (blockRowPerm ({0} : Finset (Fin 2))) •
        Matrix.det ((wedgeBlockMatrix ℤ ({0} : Finset (Fin 2)) (comp_s2 1 1)).submatrix
          (blockRowPerm ({0} : Finset (Fin 2))) id)) =
      MvPolynomial.psum (Fin 2) ℤ 1 * (X 1 ^ 2 - X 0 ^ 2) := by
  rw [det_wedgeBlock_s2_one_sq, blockRowPerm_fin2_zero_eq_one, map_one, one_smul]
  have hc0 : rowComposeCoeff (1 + 1) ![1, 1] 0 = 1 := by decide
  have hc1 : rowComposeCoeff (1 + 1) ![1, 1] 1 = 1 := by decide
  rw [hc0, hc1]
  congr 1
  norm_num

/-- Table 1 total and equation `\label{eq:25}`:
`p_{(1^2)} (x_2 - x_1) = p_{(1)} (x_2 - x_1)(x_2 + x_1)`. -/
theorem s2_table1_total :
    MvPolynomial.psumPart (Fin 2) ℤ part11 * vandermondePoly 2 ℤ =
      MvPolynomial.psum (Fin 2) ℤ 1 * (X 1 - X 0) * (X 1 + X 0) := by
  rw [psumPart_s2_one_sq, vandermondePoly_two, psum_two_one]
  ring

/-- Equations `\label{eq:26}` and line 236 for `S_2` class `(1^2)`:
`p_{(1^2)} = s_{(2)} + s_{(1,1)}` and
`p_{(1^2)} D(x_1, x_2) = x_1^3 + x_1^2 x_2 - x_1 x_2^2 - x_2^3`. -/
theorem s2_psum_one_sq_schur :
    MvPolynomial.psumPart (Fin 2) ℤ part11 =
      TauCeti.schurPoly (Fin 2) ℤ part2 + TauCeti.schurPoly (Fin 2) ℤ part11 ∧
    MvPolynomial.psumPart (Fin 2) ℤ part11 * signedVandermonde 2 ℤ =
      (X 0 ^ 3 + X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) ℤ) := by
  rw [psumPart_s2_one_sq, schur2_two, schur2_one_one, signedVandermonde_two]
  constructor <;> ring

/-- Equations `\label{eq:27}` and line 240 for `S_2` class `(2)`:
`p_{(2)} = s_{(2)} - s_{(1,1)}` and
`p_{(2)} D(x_1, x_2) = x_1^3 - x_1^2 x_2 + x_1 x_2^2 - x_2^3`. -/
theorem s2_psum_two_schur :
    MvPolynomial.psumPart (Fin 2) ℤ part2 =
      TauCeti.schurPoly (Fin 2) ℤ part2 - TauCeti.schurPoly (Fin 2) ℤ part11 ∧
    MvPolynomial.psumPart (Fin 2) ℤ part2 * signedVandermonde 2 ℤ =
      (X 0 ^ 3 - X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) ℤ) := by
  rw [psumPart_s2_two, schur2_two, schur2_one_one, signedVandermonde_two]
  constructor <;> ring

/-- Subgroup reduction (`\label{eq:28}`, line 246) for `S_1 ⊂ S_2` on class `(1^2)`:
omitting the outer `p_1` factor leaves `p_1 V(x_1, x_2) = (x_2^2 - x_1^2)` and
`p_1 = x_1 + x_2 = s_{(1)}`. -/
theorem s2_subgroup_reduction_one_sq :
    (∏ i ∈ activeCycles cycleFreq_s2_one_sq,
        MvPolynomial.psum (Fin 2) ℤ (i.1 + 1) ^ (cycleFreq_s2_one_sq.freq i - 1)) *
      vandermondePoly 2 ℤ =
      (X 1 ^ 2 - X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) ∧
    (∏ i ∈ activeCycles cycleFreq_s2_one_sq,
        MvPolynomial.psum (Fin 2) ℤ (i.1 + 1) ^ (cycleFreq_s2_one_sq.freq i - 1)) =
      TauCeti.schurPoly (Fin 2) ℤ part1 := by
  have hact : activeCycles cycleFreq_s2_one_sq = {0} := by decide
  rw [hact, Finset.prod_singleton]
  simp only [cycleFreq_s2_one_sq, Matrix.cons_val_zero, Fin.val_zero, zero_add,
    psum_two_one, vandermondePoly_two]
  have hschur1 : TauCeti.schurPoly (Fin 2) ℤ part1 = (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := by
    refine mul_right_cancel₀ alternant_staircase_two_ne_zero ?_
    rw [schurPoly_mul_alternant_staircase 2 ℤ part1
      (rowLen_ofPartition_le_two part1 (by simp [part1])),
      alternant_fin_two_eq, alternant_staircase_two]
    simp [YoungDiagram.rowLen_ofPartition, part1, Multiset.sort_singleton]
    ring
  rw [hschur1]
  constructor <;> ring

/-- Subgroup reduction (`\label{eq:28}`, line 246) for `S_1 ⊂ S_2` on class `(2)`:
omitting the outer `p_2` factor leaves `1 · V(x_1, x_2) = x_2 - x_1` and `s_∅ = 1`. -/
theorem s2_subgroup_reduction_two :
    (∏ i ∈ activeCycles cycleFreq_s2_two,
        MvPolynomial.psum (Fin 2) ℤ (i.1 + 1) ^ (cycleFreq_s2_two.freq i - 1)) *
      vandermondePoly 2 ℤ =
      (X 1 - X 0 : MvPolynomial (Fin 2) ℤ) ∧
    (∏ i ∈ activeCycles cycleFreq_s2_two,
        MvPolynomial.psum (Fin 2) ℤ (i.1 + 1) ^ (cycleFreq_s2_two.freq i - 1)) =
      TauCeti.schurPoly (Fin 2) ℤ part0 := by
  have hact : activeCycles cycleFreq_s2_two = {1} := by decide
  rw [hact, Finset.prod_singleton]
  simp only [cycleFreq_s2_two, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.sub_self,
    pow_zero, one_mul, vandermondePoly_two]
  have hschur0 : TauCeti.schurPoly (Fin 2) ℤ part0 = (1 : MvPolynomial (Fin 2) ℤ) := by
    refine mul_right_cancel₀ alternant_staircase_two_ne_zero ?_
    rw [schurPoly_mul_alternant_staircase 2 ℤ part0
      (rowLen_ofPartition_le_two part0 (by simp [part0])),
      alternant_fin_two_eq, alternant_staircase_two]
    simp [YoungDiagram.rowLen_ofPartition, part0, Multiset.sort_zero]
  rw [hschur0]
  simp

/-! ### Appendix A, `\label{c:ps}` and erratum counterexample + repair -/

private lemma psum_three_one :
    MvPolynomial.psum (Fin 3) ℤ 1 = (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psum, Fin.sum_univ_three]

private lemma psum_three_two :
    MvPolynomial.psum (Fin 3) ℤ 2 = (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psum, Fin.sum_univ_three]

private lemma psum_three_three :
    MvPolynomial.psum (Fin 3) ℤ 3 = (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psum, Fin.sum_univ_three]

private lemma psumPart_s3_one_cube :
    MvPolynomial.psumPart (Fin 3) ℤ part111 =
      ((X 0 + X 1 + X 2) ^ 3 : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psumPart, part111, Multiset.insert_eq_cons, Fin.sum_univ_three]
  ring

private lemma psumPart_s3_one_two :
    MvPolynomial.psumPart (Fin 3) ℤ part21 =
      ((X 0 + X 1 + X 2) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psumPart, part21, Multiset.insert_eq_cons, psum_three_two, Fin.sum_univ_three]
  ring

private lemma psumPart_s3_three :
    MvPolynomial.psumPart (Fin 3) ℤ part3 =
      (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) := by
  simp [MvPolynomial.psumPart, part3, psum_three_three]

/-- Appendix A, `\label{c:ps}` item 1: `p_{(1)} = s_{(1)}` in 3 variables. -/
theorem psum3_one_schur :
    MvPolynomial.psum (Fin 3) ℤ 1 = TauCeti.schurPoly (Fin 3) ℤ part1 := by
  rw [psum_three_one, schur3_one]

/-- Appendix A, `\label{c:ps}` item 2: `p_{(2)} = s_{(2)} - s_{(1,1)}` in 3 variables. -/
theorem psum3_two_schur :
    MvPolynomial.psum (Fin 3) ℤ 2 =
      TauCeti.schurPoly (Fin 3) ℤ part2 - TauCeti.schurPoly (Fin 3) ℤ part11 := by
  rw [psum_three_two, schur3_two, schur3_one_one]
  ring

/-- Appendix A, `\label{c:ps}` item 3 (repaired):
`p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1,1)}`. -/
theorem psum3_three_schur_repaired :
    MvPolynomial.psum (Fin 3) ℤ 3 =
      TauCeti.schurPoly (Fin 3) ℤ part3 - TauCeti.schurPoly (Fin 3) ℤ part21 +
        TauCeti.schurPoly (Fin 3) ℤ part111 := by
  rw [psum_three_three, schur3_three, schur3_two_one, schur3_one_one_one]
  ring

/-- **Source erratum counterexample (Appendix A, line 303)**:
the printed formula `p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1)}` is false (omitting the third `1`
in `s_{(1,1,1)}`); e.g., at `(x_1, x_2, x_3) = (1, 1, 1)` the LHS evaluates to `3` while the
RHS evaluates to `10 - 8 + 3 = 5` (and `s_{(1,1)}` is homogeneous of degree `2`, not `3`). -/
theorem psum3_three_line303_counterexample :
    MvPolynomial.psum (Fin 3) ℤ 3 ≠
      TauCeti.schurPoly (Fin 3) ℤ part3 - TauCeti.schurPoly (Fin 3) ℤ part21 +
        TauCeti.schurPoly (Fin 3) ℤ part11 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)) h
  rw [psum_three_three, schur3_three, schur3_two_one, schur3_one_one] at hev
  simp at hev

/-! ### Appendix A, Tables `\label{tab:tabs3}` and `\label{tab:tab}`: `S_2` and `S_3` tables -/

/-- Appendix A, Table `\label{tab:tabs3}`: complete irreducible character table of `S_2`
on `TauCeti.spechtCharValue`. -/
theorem spechtCharValue_s2_table :
    TauCeti.spechtCharValue part2 part11 = 1 ∧
    TauCeti.spechtCharValue part2 part2 = 1 ∧
    TauCeti.spechtCharValue part11 part11 = 1 ∧
    TauCeti.spechtCharValue part11 part2 = -1 := by
  have hf11 := psumPart_eq_sum_spechtCharValue_smul_schurPoly' ℤ part11
  rw [sum_partition_two, psumPart_s2_one_sq, schur2_two, schur2_one_one] at hf11
  have e11_a := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) hf11
  have e11_b := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℤ)) hf11
  simp at e11_a e11_b
  have hf2 := psumPart_eq_sum_spechtCharValue_smul_schurPoly' ℤ part2
  rw [sum_partition_two, psumPart_s2_two, schur2_two, schur2_one_one] at hf2
  have e2_a := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) hf2
  have e2_b := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℤ)) hf2
  simp at e2_a e2_b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Appendix A, Table `\label{tab:tab}`: complete irreducible character table of `S_3`
on `TauCeti.spechtCharValue`. -/
theorem spechtCharValue_s3_table :
    (TauCeti.spechtCharValue part3 part111 = 1 ∧
     TauCeti.spechtCharValue part3 part21 = 1 ∧
     TauCeti.spechtCharValue part3 part3 = 1) ∧
    (TauCeti.spechtCharValue part21 part111 = 2 ∧
     TauCeti.spechtCharValue part21 part21 = 0 ∧
     TauCeti.spechtCharValue part21 part3 = -1) ∧
    (TauCeti.spechtCharValue part111 part111 = 1 ∧
     TauCeti.spechtCharValue part111 part21 = -1 ∧
     TauCeti.spechtCharValue part111 part3 = 1) := by
  have hf111 := psumPart_eq_sum_spechtCharValue_smul_schurPoly' ℤ part111
  rw [sum_partition_three, psumPart_s3_one_cube,
    schur3_three, schur3_two_one, schur3_one_one_one] at hf111
  have e111_a := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℤ)) hf111
  have e111_b := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℤ)) hf111
  have e111_c := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)) hf111
  simp at e111_a e111_b e111_c
  have hf21 := psumPart_eq_sum_spechtCharValue_smul_schurPoly' ℤ part21
  rw [sum_partition_three, psumPart_s3_one_two,
    schur3_three, schur3_two_one, schur3_one_one_one] at hf21
  have e21_a := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℤ)) hf21
  have e21_b := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℤ)) hf21
  have e21_c := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)) hf21
  simp at e21_a e21_b e21_c
  have hf3 := psumPart_eq_sum_spechtCharValue_smul_schurPoly' ℤ part3
  rw [sum_partition_three, psumPart_s3_three,
    schur3_three, schur3_two_one, schur3_one_one_one] at hf3
  have e3_a := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℤ)) hf3
  have e3_b := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℤ)) hf3
  have e3_c := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℤ)) hf3
  simp at e3_a e3_b e3_c
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega

/-! ### Appendix B: Tables 2, 3, and 4 for all three conjugacy classes of `S_3` -/

/-- Composition family for `S_3` class `(1^3)` (`K = {0}`). -/
def comp_s3_one_cube (a b c : ℕ) : ({0} : Finset (Fin 3)) → Fin 3 → ℕ :=
  fun _ => ![a, b, c]

/-- Composition family for `S_3` class `(1, 2)` (`K = {0, 1}`). -/
def comp_s3_one_two (a1 b1 c1 a2 b2 c2 : ℕ) : ({0, 1} : Finset (Fin 3)) → Fin 3 → ℕ :=
  fun i => if i.1 = 0 then ![a1, b1, c1] else ![a2, b2, c2]

/-- Composition family for `S_3` class `(3)` (`K = {2}`). -/
def comp_s3_three (a b c : ℕ) : ({2} : Finset (Fin 3)) → Fin 3 → ℕ :=
  fun _ => ![a, b, c]

/-- Signed wedge determinant `sgn(σ) det(W_K(k)_σ)` in `MvPolynomial (Fin 3) ℤ`. -/
noncomputable def signedWedgeDet3 (K : Finset (Fin 3)) (k : K → Fin 3 → ℕ) :
    MvPolynomial (Fin 3) ℤ :=
  Equiv.Perm.sign (blockRowPerm K) •
    Matrix.det ((wedgeBlockMatrix ℤ K k).submatrix (blockRowPerm K) id)

private lemma blockRowPerm_fin3_zero_eq_one :
    blockRowPerm ({0} : Finset (Fin 3)) = 1 := by
  set K : Finset (Fin 3) := {0}
  have hKcard : K.card = 1 := by decide
  have hKccard : Kᶜ.card = 2 := by decide
  obtain ⟨hg0, hg1⟩ := orderIsoOfFin_two_eq Kᶜ hKccard 1 2 (by decide) (by decide)
  ext i
  fin_cases i
  · rw [blockRowPerm_apply_lt K (by dsimp; omega)]
    dsimp only
    exact congrArg Fin.val (Finset.mem_singleton.mp (K.orderIsoOfFin hKcard 0).2)
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    dsimp only; exact congrArg Fin.val hg0
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    dsimp only; exact congrArg Fin.val hg1

private lemma blockRowPerm_fin3_zero_one_eq_one :
    blockRowPerm ({0, 1} : Finset (Fin 3)) = 1 := by
  set K : Finset (Fin 3) := {0, 1}
  have hKcard : K.card = 2 := by decide
  have hKccard : Kᶜ.card = 1 := by decide
  obtain ⟨hf0, hf1⟩ := orderIsoOfFin_two_eq K hKcard 0 1 (by decide) (by decide)
  ext i
  fin_cases i
  · rw [blockRowPerm_apply_lt K (by dsimp; omega)]
    dsimp only; exact congrArg Fin.val hf0
  · rw [blockRowPerm_apply_lt K (by dsimp; omega)]
    dsimp only; exact congrArg Fin.val hf1
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    have hidx : (⟨2 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [hKcard]
    rw [hidx]
    have hm := (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).2
    have hcases : (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = 0 ∨
        (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = 1 ∨
        (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = 2 := by
      generalize (Kᶜ.orderIsoOfFin hKccard ⟨0, by omega⟩).1 = y
      fin_cases y <;> simp
    rcases hcases with hx | hx | hx
    · rw [hx] at hm; simp [K] at hm
    · rw [hx] at hm; simp [K] at hm
    · exact congrArg Fin.val hx

private lemma blockRowPerm_fin3_two_eq :
    blockRowPerm ({2} : Finset (Fin 3)) = Equiv.swap 0 1 * Equiv.swap 0 2 := by
  set K : Finset (Fin 3) := {2}
  have hKcard : K.card = 1 := by decide
  have hKccard : Kᶜ.card = 2 := by decide
  obtain ⟨hg0, hg1⟩ := orderIsoOfFin_two_eq Kᶜ hKccard 0 1 (by decide) (by decide)
  have hidx1 : (⟨1 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨0, by omega⟩ := by
    apply Fin.ext; simp [hKcard]
  have hidx2 : (⟨2 - K.card, by omega⟩ : Fin Kᶜ.card) = ⟨1, by omega⟩ := by
    apply Fin.ext; simp [hKcard]
  ext i
  fin_cases i
  · rw [blockRowPerm_apply_lt K (by dsimp; omega)]
    dsimp only
    exact congrArg Fin.val (Finset.mem_singleton.mp (K.orderIsoOfFin hKcard 0).2)
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    rw [hidx1]; exact congrArg Fin.val hg0
  · rw [blockRowPerm_apply_ge K (by dsimp; omega)]
    rw [hidx2]; exact congrArg Fin.val hg1

private lemma signedWedgeDet3_one_cube (a b c : ℕ) :
    signedWedgeDet3 ({0} : Finset (Fin 3)) (comp_s3_one_cube a b c) =
      (((rowComposeCoeff (a + b + c) ![a, b, c] 0 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 0 ^ (a - 1) *
          (X 1 ^ (1 + b) * X 2 ^ (2 + c) - X 1 ^ (2 + b) * X 2 ^ (1 + c)) -
       ((rowComposeCoeff (a + b + c) ![a, b, c] 1 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 1 ^ (b - 1) *
          (X 0 ^ (1 + a) * X 2 ^ (2 + c) - X 0 ^ (2 + a) * X 2 ^ (1 + c)) +
       ((rowComposeCoeff (a + b + c) ![a, b, c] 2 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 2 ^ (c - 1) *
          (X 0 ^ (1 + a) * X 1 ^ (2 + b) - X 0 ^ (2 + a) * X 1 ^ (1 + b))) := by
  rw [signedWedgeDet3, blockRowPerm_fin3_zero_eq_one, map_one, one_smul, wedgeBlockMatrix_def]
  have hdef : (default : ({0} : Finset (Fin 3))) = ⟨0, by decide⟩ := Subsingleton.elim _ _
  simp only [Matrix.det_fin_three, comp_s3_one_cube, Fin.sum_univ_three,
    Fintype.prod_unique, hdef]
  norm_num [Fin.isValue]
  ring

/-- Appendix B, Table 2: all ten composition rows `(k_{1,1}, k_{1,2}, k_{1,3})`
for class `(1^3)` in `S_3`. -/
theorem s3_table2_rows :
    let p1 := MvPolynomial.psum (Fin 3) ℤ 1
    let d := signedWedgeDet3 ({0} : Finset (Fin 3))
    p1 * d (comp_s3_one_cube 0 0 3) =
      p1 * (-X 0 ^ 2 * X 1 * X 2 ^ 2 + X 0 * X 1 ^ 2 * X 2 ^ 2) ∧
    p1 * d (comp_s3_one_cube 0 1 2) =
      p1 * (-2 * X 0 ^ 2 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 2 ^ 3 +
        2 * X 0 * X 1 ^ 3 * X 2 - X 0 * X 2 ^ 4) ∧
    p1 * d (comp_s3_one_cube 0 2 1) =
      p1 * (-X 0 ^ 2 * X 1 ^ 3 + 2 * X 0 ^ 2 * X 1 * X 2 ^ 2 +
        X 0 * X 1 ^ 4 - 2 * X 0 * X 1 * X 2 ^ 3) ∧
    p1 * d (comp_s3_one_cube 0 3 0) =
      p1 * (X 0 ^ 2 * X 1 ^ 2 * X 2 - X 0 * X 1 ^ 2 * X 2 ^ 2) ∧
    p1 * d (comp_s3_one_cube 1 0 2) =
      p1 * (-2 * X 0 ^ 3 * X 1 * X 2 + 2 * X 0 ^ 2 * X 1 ^ 2 * X 2 -
        X 1 ^ 2 * X 2 ^ 3 + X 1 * X 2 ^ 4) ∧
    p1 * d (comp_s3_one_cube 1 1 1) =
      p1 * (-2 * X 0 ^ 3 * X 1 ^ 2 + 2 * X 0 ^ 3 * X 2 ^ 2 +
        2 * X 0 ^ 2 * X 1 ^ 3 - 2 * X 0 ^ 2 * X 2 ^ 3 -
        2 * X 1 ^ 3 * X 2 ^ 2 + 2 * X 1 ^ 2 * X 2 ^ 3) ∧
    p1 * d (comp_s3_one_cube 1 2 0) =
      p1 * (2 * X 0 ^ 3 * X 1 * X 2 - 2 * X 0 ^ 2 * X 1 * X 2 ^ 2 -
        X 1 ^ 4 * X 2 + X 1 ^ 3 * X 2 ^ 2) ∧
    p1 * d (comp_s3_one_cube 2 0 1) =
      p1 * (-X 0 ^ 4 * X 1 + X 0 ^ 3 * X 1 ^ 2 -
        2 * X 0 * X 1 ^ 2 * X 2 ^ 2 + 2 * X 0 * X 1 * X 2 ^ 3) ∧
    p1 * d (comp_s3_one_cube 2 1 0) =
      p1 * (X 0 ^ 4 * X 2 - X 0 ^ 3 * X 2 ^ 2 -
        2 * X 0 * X 1 ^ 3 * X 2 + 2 * X 0 * X 1 ^ 2 * X 2 ^ 2) ∧
    p1 * d (comp_s3_one_cube 3 0 0) =
      p1 * (-X 0 ^ 2 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 1 * X 2 ^ 2) := by
  dsimp only
  simp only [signedWedgeDet3_one_cube]
  have hc003 : rowComposeCoeff 3 ![0, 0, 3] 0 = 0 ∧ rowComposeCoeff 3 ![0, 0, 3] 1 = 0 ∧
      rowComposeCoeff 3 ![0, 0, 3] 2 = 1 := by decide
  have hc012 : rowComposeCoeff 3 ![0, 1, 2] 0 = 0 ∧ rowComposeCoeff 3 ![0, 1, 2] 1 = 1 ∧
      rowComposeCoeff 3 ![0, 1, 2] 2 = 2 := by decide
  have hc021 : rowComposeCoeff 3 ![0, 2, 1] 0 = 0 ∧ rowComposeCoeff 3 ![0, 2, 1] 1 = 2 ∧
      rowComposeCoeff 3 ![0, 2, 1] 2 = 1 := by decide
  have hc030 : rowComposeCoeff 3 ![0, 3, 0] 0 = 0 ∧ rowComposeCoeff 3 ![0, 3, 0] 1 = 1 ∧
      rowComposeCoeff 3 ![0, 3, 0] 2 = 0 := by decide
  have hc102 : rowComposeCoeff 3 ![1, 0, 2] 0 = 1 ∧ rowComposeCoeff 3 ![1, 0, 2] 1 = 0 ∧
      rowComposeCoeff 3 ![1, 0, 2] 2 = 2 := by decide
  have hc111 : rowComposeCoeff 3 ![1, 1, 1] 0 = 2 ∧ rowComposeCoeff 3 ![1, 1, 1] 1 = 2 ∧
      rowComposeCoeff 3 ![1, 1, 1] 2 = 2 := by decide
  have hc120 : rowComposeCoeff 3 ![1, 2, 0] 0 = 1 ∧ rowComposeCoeff 3 ![1, 2, 0] 1 = 2 ∧
      rowComposeCoeff 3 ![1, 2, 0] 2 = 0 := by decide
  have hc201 : rowComposeCoeff 3 ![2, 0, 1] 0 = 2 ∧ rowComposeCoeff 3 ![2, 0, 1] 1 = 0 ∧
      rowComposeCoeff 3 ![2, 0, 1] 2 = 1 := by decide
  have hc210 : rowComposeCoeff 3 ![2, 1, 0] 0 = 2 ∧ rowComposeCoeff 3 ![2, 1, 0] 1 = 1 ∧
      rowComposeCoeff 3 ![2, 1, 0] 2 = 0 := by decide
  have hc300 : rowComposeCoeff 3 ![3, 0, 0] 0 = 1 ∧ rowComposeCoeff 3 ![3, 0, 0] 1 = 0 ∧
      rowComposeCoeff 3 ![3, 0, 0] 2 = 0 := by decide
  simp only [hc003, hc012, hc021, hc030, hc102, hc111, hc120, hc201, hc210, hc300]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> { congr 1; norm_num; ring }

/-- Appendix B, Table 2 (`\label{tab:t2}`, lines 345–347) summary identities (with the `-1`
factor from `D(x_1, x_2, x_3) = -V(x_1, x_2, x_3)` in the intermediate `D` form):
total sum, intermediate `D(x_1, x_2, x_3)` subgroup factorization, and Schur-basis expansion
`(s_{(3)} + 2 s_{(2,1)} + s_{(1,1,1)}) V(x_1, x_2, x_3)`. -/
theorem s3_table2_summary :
    let p1 := MvPolynomial.psum (Fin 3) ℤ 1
    MvPolynomial.psumPart (Fin 3) ℤ part111 * vandermondePoly 3 ℤ =
      p1 * (-X 0 ^ 4 * X 1 + X 0 ^ 4 * X 2 - X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 3 * X 2 ^ 2 +
        X 0 ^ 2 * X 1 ^ 3 - X 0 ^ 2 * X 2 ^ 3 + X 0 * X 1 ^ 4 - X 0 * X 2 ^ 4 -
        X 1 ^ 4 * X 2 - X 1 ^ 3 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 3 + X 1 * X 2 ^ 4) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part111 * vandermondePoly 3 ℤ =
      -(p1 * (TauCeti.schurPoly (Fin 3) ℤ part2 + TauCeti.schurPoly (Fin 3) ℤ part11) *
        signedVandermonde 3 ℤ) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part111 * vandermondePoly 3 ℤ =
      (TauCeti.schurPoly (Fin 3) ℤ part3 + 2 * TauCeti.schurPoly (Fin 3) ℤ part21 +
        TauCeti.schurPoly (Fin 3) ℤ part111) * vandermondePoly 3 ℤ := by
  dsimp only
  rw [psumPart_s3_one_cube, vandermondePoly_three, signedVandermonde_three, psum_three_one,
    schur3_two, schur3_one_one, schur3_three, schur3_two_one, schur3_one_one_one]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Source erratum counterexample (Appendix B, Table 2, line 346)**:
substituting `D(x_1, x_2, x_3)` for `V(x_1, x_2, x_3)` without the `-1` factor from
`D(x_1, x_2, x_3) = (-1)^{3(3-1)/2} V(x_1, x_2, x_3) = -V(x_1, x_2, x_3)`
negates the expression (e.g. evaluating to `+54` vs `-54` at `(0, 1, 2)`). -/
theorem s3_table2_line346_counterexample :
    MvPolynomial.psumPart (Fin 3) ℤ part111 * vandermondePoly 3 ℤ ≠
      MvPolynomial.psum (Fin 3) ℤ 1 *
        (TauCeti.schurPoly (Fin 3) ℤ part2 + TauCeti.schurPoly (Fin 3) ℤ part11) *
        signedVandermonde 3 ℤ := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 1, 2] : Fin 3 → ℤ)) h
  rw [psumPart_s3_one_cube, vandermondePoly_three, signedVandermonde_three, psum_three_one,
    schur3_two, schur3_one_one] at hev
  simp at hev

private lemma signedWedgeDet3_one_two (a1 b1 c1 a2 b2 c2 : ℕ)
    (h1 : a1 + b1 + c1 = 1) (h2 : a2 + b2 + c2 = 1) :
    signedWedgeDet3 ({0, 1} : Finset (Fin 3)) (comp_s3_one_two a1 b1 c1 a2 b2 c2) =
      ((((rowComposeCoeff 1 ![a1, b1, c1] 0 : ℤ) : MvPolynomial (Fin 3) ℤ) *
          X 0 ^ (a1 - 1 + 2 * a2) *
          (((rowComposeCoeff 1 ![a2, b2, c2] 1 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 1 ^ (b1 + (2 * b2 - 1)) * X 2 ^ (2 + c1 + 2 * c2) -
           ((rowComposeCoeff 1 ![a2, b2, c2] 2 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 2 ^ (c1 + (2 * c2 - 1)) * X 1 ^ (2 + b1 + 2 * b2))) -
       (((rowComposeCoeff 1 ![a1, b1, c1] 1 : ℤ) : MvPolynomial (Fin 3) ℤ) *
          X 1 ^ (b1 - 1 + 2 * b2) *
          (((rowComposeCoeff 1 ![a2, b2, c2] 0 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 0 ^ (a1 + (2 * a2 - 1)) * X 2 ^ (2 + c1 + 2 * c2) -
           ((rowComposeCoeff 1 ![a2, b2, c2] 2 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 2 ^ (c1 + (2 * c2 - 1)) * X 0 ^ (2 + a1 + 2 * a2))) +
       (((rowComposeCoeff 1 ![a1, b1, c1] 2 : ℤ) : MvPolynomial (Fin 3) ℤ) *
          X 2 ^ (c1 - 1 + 2 * c2) *
          (((rowComposeCoeff 1 ![a2, b2, c2] 0 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 0 ^ (a1 + (2 * a2 - 1)) * X 1 ^ (2 + b1 + 2 * b2) -
           ((rowComposeCoeff 1 ![a2, b2, c2] 1 : ℤ) : MvPolynomial (Fin 3) ℤ) *
              X 1 ^ (b1 + (2 * b2 - 1)) * X 0 ^ (2 + a1 + 2 * a2)))) := by
  rw [signedWedgeDet3, blockRowPerm_fin3_zero_one_eq_one, map_one, one_smul]
  have hrc1 : rowComposeCoeff 1 ![a1, b1, c1] = rowComposeCoeff (a1 + b1 + c1) ![a1, b1, c1] := by
    rw [h1]
  have hrc2 : rowComposeCoeff 1 ![a2, b2, c2] = rowComposeCoeff (a2 + b2 + c2) ![a2, b2, c2] := by
    rw [h2]
  rw [hrc1, hrc2, wedgeBlockMatrix_def]
  have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hne : (⟨0, by decide⟩ : ({0, 1} : Finset (Fin 3))) ≠ ⟨1, by decide⟩ := by decide
  simp only [Matrix.det_fin_three, comp_s3_one_two, Fin.sum_univ_three,
    huniv, Finset.prod_pair hne, Finset.sum_pair hne, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero, zero_add, one_mul, Nat.reduceAdd, pow_add]
  norm_num [Fin.isValue]
  ring

/-- Appendix B, Table 3:
all nine composition pairs for class `(1, 2)` in `S_3`. -/
theorem s3_table3_rows :
    let p12 := MvPolynomial.psum (Fin 3) ℤ 1 * MvPolynomial.psum (Fin 3) ℤ 2
    let d := signedWedgeDet3 ({0, 1} : Finset (Fin 3))
    p12 * d (comp_s3_one_two 0 0 1 0 0 1) = 0 ∧
    p12 * d (comp_s3_one_two 0 0 1 0 1 0) = p12 * (-X 0 ^ 2 * X 1) ∧
    p12 * d (comp_s3_one_two 0 0 1 1 0 0) = p12 * (X 0 * X 1 ^ 2) ∧
    p12 * d (comp_s3_one_two 0 1 0 0 0 1) = p12 * (X 0 ^ 2 * X 2) ∧
    p12 * d (comp_s3_one_two 0 1 0 0 1 0) = 0 ∧
    p12 * d (comp_s3_one_two 0 1 0 1 0 0) = p12 * (-X 0 * X 2 ^ 2) ∧
    p12 * d (comp_s3_one_two 1 0 0 0 0 1) = p12 * (-X 1 ^ 2 * X 2) ∧
    p12 * d (comp_s3_one_two 1 0 0 0 1 0) = p12 * (X 1 * X 2 ^ 2) ∧
    p12 * d (comp_s3_one_two 1 0 0 1 0 0) = 0 := by
  dsimp only
  repeat rw [signedWedgeDet3_one_two _ _ _ _ _ _ (by decide) (by decide)]
  have hc001 : rowComposeCoeff 1 ![0, 0, 1] 0 = 0 ∧ rowComposeCoeff 1 ![0, 0, 1] 1 = 0 ∧
      rowComposeCoeff 1 ![0, 0, 1] 2 = 1 := by decide
  have hc010 : rowComposeCoeff 1 ![0, 1, 0] 0 = 0 ∧ rowComposeCoeff 1 ![0, 1, 0] 1 = 1 ∧
      rowComposeCoeff 1 ![0, 1, 0] 2 = 0 := by decide
  have hc100 : rowComposeCoeff 1 ![1, 0, 0] 0 = 1 ∧ rowComposeCoeff 1 ![1, 0, 0] 1 = 0 ∧
      rowComposeCoeff 1 ![1, 0, 0] 2 = 0 := by decide
  simp only [hc001, hc010, hc100, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one,
    Nat.zero_sub, Nat.sub_self, zero_add, add_zero, mul_zero, mul_one, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Appendix B, Table 3 (`\label{tab:t3}`, lines 365–368) summary identities (with the `-1`
factor from `D(x_1, x_2, x_3) = -V(x_1, x_2, x_3)` in the intermediate `D` forms):
total sum, intermediate `D(x_1, x_2, x_3)` factorizations, and Schur-basis expansion
`(s_{(3)} - s_{(1,1,1)}) V(x_1, x_2, x_3)`. -/
theorem s3_table3_summary :
    let p1 := MvPolynomial.psum (Fin 3) ℤ 1
    let p2 := MvPolynomial.psum (Fin 3) ℤ 2
    MvPolynomial.psumPart (Fin 3) ℤ part21 * vandermondePoly 3 ℤ =
      p1 * p2 * (-X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 -
        X 0 * X 2 ^ 2 - X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part21 * vandermondePoly 3 ℤ =
      -(p1 * p2 * TauCeti.schurPoly (Fin 3) ℤ part0 * signedVandermonde 3 ℤ) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part21 * vandermondePoly 3 ℤ =
      -(p1 * (TauCeti.schurPoly (Fin 3) ℤ part2 - TauCeti.schurPoly (Fin 3) ℤ part11) *
        signedVandermonde 3 ℤ) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part21 * vandermondePoly 3 ℤ =
      (TauCeti.schurPoly (Fin 3) ℤ part3 - TauCeti.schurPoly (Fin 3) ℤ part111) *
        vandermondePoly 3 ℤ := by
  dsimp only
  rw [psumPart_s3_one_two, vandermondePoly_three, signedVandermonde_three, psum_three_one,
    psum_three_two, schur3_zero, schur3_two, schur3_one_one, schur3_three, schur3_one_one_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Source erratum counterexample (Appendix B, Table 3, lines 366–367)**:
substituting `D(x_1, x_2, x_3)` for `V(x_1, x_2, x_3)` without the `-1` factor from
`D(x_1, x_2, x_3) = (-1)^{3(3-1)/2} V(x_1, x_2, x_3) = -V(x_1, x_2, x_3)`
negates the expression (e.g. evaluating to `+30` vs `-30` at `(0, 1, 2)`). -/
theorem s3_table3_line366_counterexample :
    MvPolynomial.psumPart (Fin 3) ℤ part21 * vandermondePoly 3 ℤ ≠
      MvPolynomial.psum (Fin 3) ℤ 1 * MvPolynomial.psum (Fin 3) ℤ 2 *
        TauCeti.schurPoly (Fin 3) ℤ part0 * signedVandermonde 3 ℤ := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 1, 2] : Fin 3 → ℤ)) h
  rw [psumPart_s3_one_two, vandermondePoly_three, signedVandermonde_three, psum_three_one,
    psum_three_two, schur3_zero] at hev
  simp at hev

private lemma signedWedgeDet3_three (a b c : ℕ) (h : a + b + c = 1) :
    signedWedgeDet3 ({2} : Finset (Fin 3)) (comp_s3_three a b c) =
      (((rowComposeCoeff 1 ![a, b, c] 0 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 0 ^ (3 * a - 1) *
          (X 1 ^ (3 * b) * X 2 ^ (1 + 3 * c) - X 1 ^ (1 + 3 * b) * X 2 ^ (3 * c)) -
       ((rowComposeCoeff 1 ![a, b, c] 1 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 1 ^ (3 * b - 1) *
          (X 0 ^ (3 * a) * X 2 ^ (1 + 3 * c) - X 0 ^ (1 + 3 * a) * X 2 ^ (3 * c)) +
       ((rowComposeCoeff 1 ![a, b, c] 2 : ℤ) : MvPolynomial (Fin 3) ℤ) * X 2 ^ (3 * c - 1) *
          (X 0 ^ (3 * a) * X 1 ^ (1 + 3 * b) - X 0 ^ (1 + 3 * a) * X 1 ^ (3 * b))) := by
  rw [signedWedgeDet3, blockRowPerm_fin3_two_eq, map_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
  have hsign : ((-1 : ℤˣ) * (-1 : ℤˣ)) •
      Matrix.det ((wedgeBlockMatrix ℤ ({2} : Finset (Fin 3)) (comp_s3_three a b c)).submatrix
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) id) =
      Matrix.det ((wedgeBlockMatrix ℤ ({2} : Finset (Fin 3)) (comp_s3_three a b c)).submatrix
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) id) := by
    norm_num
  rw [hsign, wedgeBlockMatrix_def]
  have hp0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hp1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 1 = 0 := by decide
  have hp2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 2 = 1 := by decide
  have huniv : (Finset.univ : Finset ({2} : Finset (Fin 3))) = {⟨2, by decide⟩} := by decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hp0, hp1, hp2, id_eq,
    comp_s3_three, Matrix.of_apply, Fin.sum_univ_three, huniv,
    Finset.prod_singleton, Finset.sum_singleton]
  norm_num [Fin.isValue, h]
  ring

/-- Appendix B, Table 4: all three compositions `(k_{3,1}, k_{3,2}, k_{3,3})`
for class `(3)` in `S_3`. -/
theorem s3_table4_rows :
    let p3 := MvPolynomial.psum (Fin 3) ℤ 3
    let d := signedWedgeDet3 ({2} : Finset (Fin 3))
    p3 * d (comp_s3_three 0 0 1) = p3 * (-X 0 * X 2 ^ 2 + X 1 * X 2 ^ 2) ∧
    p3 * d (comp_s3_three 0 1 0) = p3 * (X 0 * X 1 ^ 2 - X 1 ^ 2 * X 2) ∧
    p3 * d (comp_s3_three 1 0 0) = p3 * (-X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2) := by
  dsimp only
  repeat rw [signedWedgeDet3_three _ _ _ (by decide)]
  have hc001 : rowComposeCoeff 1 ![0, 0, 1] 0 = 0 ∧ rowComposeCoeff 1 ![0, 0, 1] 1 = 0 ∧
      rowComposeCoeff 1 ![0, 0, 1] 2 = 1 := by decide
  have hc010 : rowComposeCoeff 1 ![0, 1, 0] 0 = 0 ∧ rowComposeCoeff 1 ![0, 1, 0] 1 = 1 ∧
      rowComposeCoeff 1 ![0, 1, 0] 2 = 0 := by decide
  have hc100 : rowComposeCoeff 1 ![1, 0, 0] 0 = 1 ∧ rowComposeCoeff 1 ![1, 0, 0] 1 = 0 ∧
      rowComposeCoeff 1 ![1, 0, 0] 2 = 0 := by decide
  simp only [hc001, hc010, hc100]
  refine ⟨?_, ?_, ?_⟩ <;> { congr 1; norm_num; ring }

/-- Appendix B, Table 4 (`\label{tab:t4}`, lines 380–382) summary identities (with the `-1`
factor from `D(x_1, x_2, x_3) = -V(x_1, x_2, x_3)` in the intermediate `D` form):
total sum, intermediate `D(x_1, x_2, x_3)` factorization, and Schur-basis expansion
`(s_{(3)} - s_{(2,1)} + s_{(1,1,1)}) V(x_1, x_2, x_3)`. -/
theorem s3_table4_summary :
    let p3 := MvPolynomial.psum (Fin 3) ℤ 3
    MvPolynomial.psumPart (Fin 3) ℤ part3 * vandermondePoly 3 ℤ =
      p3 * (-X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 -
        X 0 * X 2 ^ 2 - X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part3 * vandermondePoly 3 ℤ =
      -(p3 * TauCeti.schurPoly (Fin 3) ℤ part0 * signedVandermonde 3 ℤ) ∧
    MvPolynomial.psumPart (Fin 3) ℤ part3 * vandermondePoly 3 ℤ =
      (TauCeti.schurPoly (Fin 3) ℤ part3 - TauCeti.schurPoly (Fin 3) ℤ part21 +
        TauCeti.schurPoly (Fin 3) ℤ part111) * vandermondePoly 3 ℤ := by
  dsimp only
  rw [psumPart_s3_three, vandermondePoly_three, signedVandermonde_three, psum_three_three,
    schur3_zero, schur3_three, schur3_two_one, schur3_one_one_one]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Source erratum counterexample (Appendix B, Table 4, line 381)**:
substituting `D(x_1, x_2, x_3)` for `V(x_1, x_2, x_3)` without the `-1` factor from
`D(x_1, x_2, x_3) = (-1)^{3(3-1)/2} V(x_1, x_2, x_3) = -V(x_1, x_2, x_3)`
negates the expression (e.g. evaluating to `+18` vs `-18` at `(0, 1, 2)`). -/
theorem s3_table4_line381_counterexample :
    MvPolynomial.psumPart (Fin 3) ℤ part3 * vandermondePoly 3 ℤ ≠
      MvPolynomial.psum (Fin 3) ℤ 3 * TauCeti.schurPoly (Fin 3) ℤ part0 *
        signedVandermonde 3 ℤ := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 1, 2] : Fin 3 → ℤ)) h
  rw [psumPart_s3_three, vandermondePoly_three, signedVandermonde_three, psum_three_three,
    schur3_zero] at hev
  simp at hev

end Papers.arxiv_2608_15192
