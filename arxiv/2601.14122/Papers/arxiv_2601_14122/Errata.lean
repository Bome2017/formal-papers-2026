module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Paul, Shameek Paul,
   "$Q_p$-weighted zero-sum constants", arXiv:2601.14122, https://arxiv.org/abs/2601.14122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14122.Defs

/-!
# Source Proof-Step Counterexamples

This module formalizes explicit counterexamples to intermediate proof steps in Krishnendu Paul and
Shameek Paul, *"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`), and confirms that the
stated theorem conclusions remain valid:
1. Section 2 (`p = 3`): the Chevalley–Warning support-cardinality step in
   `E_{Q_p, 1} ∈ [p + 2, p + 4]` (where `E_{Q_3, 1} = E_{1, 1}(3) = 5 ∈ [5, 7]`).
2. Section 3 (`p = 5`): the alternating-pattern exhaustion step in Case 1 of `C_{Q_5, 1} = 6`
   (where `[0, 1, 2, 0, 3, 0]` itself is `(Q_5, 1)`-weighted zero-sum).

## Main declarations

- `chevalleyWarning_three_eq_support_card_six_counterexample`: exhibits `S = List.replicate 7 1`
  of length `3 + 4` in `ZMod 3` and `b : Fin S.length → ZMod 3` with `b i = 1` for `i < 6` and
  `b 6 = 0`, showing that `b` is a nonzero solution of the three-equation Chevalley–Warning system
  whose support has cardinality `6 ≠ 3`.
- `constE_quadResidues_oneSet_three_mem_Icc`: verifies directly from `Defs` that
  `3 + 2 ≤ constE 3 (quadResidues 3) (oneSet 3) ≤ 3 + 4` (with value `5`).
- `zmod5_alternating_pattern_omission_counterexample`: exhibits `S = [0, 1, 2, 0, 3, 0]` in
  `ZMod 5` of length `6` with `0` occurring maximally (`≥ 2` times), no two consecutive equal
  terms, and at most `3` nonzero terms, showing it avoids both `[x₁, 0, x₂, 0, x₃, 0]` and
  `[0, x₁, 0, x₂, 0, x₃]` while satisfying
  `IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) S`.

## Source correspondence

Corresponds to `Q_p_weighted.tex`:
- Section 2 (, lines 115–120): for `m = p + 4`, the proof applies the
  Chevalley–Warning theorem to `∑ a_i X_i^2 = 0`, `∑ X_i^2 = 0`, and `∑ X_i^(p-1) = 0` over
  `ZMod p`, and states on line 119 that `∑ X_i^(p-1) = 0` implies `|J| = p`. While
  `1 ≤ |J| ≤ p + 4 < 2p` forces `|J| = p` for `p ≥ 5`, at `p = 3` we have `m = 7 ≥ 6 = 2 * 3`,
  so `|J| = 6` also satisfies the three equations. The interval `E_{Q_p, 1} ∈ [p + 2, p + 4]`
  still holds at `p = 3` since `Q_3 = {1}` (`quadResidues_three`) and `E_{1, 1}(3) = 5`
  (`constE_oneSet_oneSet`).
- Section 3 (`C_{Q_5, 1} = 6`, Case 1, lines 363–365): for a length-`6` sequence `S` in `ZMod 5`
  with `0` occurring maximally (at least twice), no two consecutive equal terms, and at most three
  nonzero terms, line 365 asserts that `S` must equal `(x_1, 0, x_2, 0, x_3, 0)` or
  `(0, x_1, 0, x_2, 0, x_3)`. The zero-placement patterns `(0, x_1, 0, x_2, x_3, 0)` and
  `(0, x_1, x_2, 0, x_3, 0)` (such as `[0, 1, 2, 0, 3, 0]`) also satisfy every hypothesis. The
  theorem `C_{Q_5, 1} = 6` remains valid, and `[0, 1, 2, 0, 3, 0]` itself is
  `(Q_5, 1)`-weighted zero-sum with weights `[1, 1, 1, -1, -1, -1]`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_14122

/-- Explicit `p = 3` counterexample to the deduction that a nontrivial solution of the
three-equation Chevalley–Warning system of length `p + 4` over `ZMod p` must have support size
`p`: for `S = List.replicate 7 1` in `ZMod 3` (`S.length = 3 + 4`), the vector
`b = fun i ↦ if i.1 < 6 then 1 else 0` is nonzero and satisfies
`∑ S[i] * (b i) ^ 2 = 0`, `∑ (b i) ^ 2 = 0`, and `∑ (b i) ^ (3 - 1) = 0`, yet its support
`{i | b i ≠ 0}` has cardinality `6 ≠ 3`. -/
theorem chevalleyWarning_three_eq_support_card_six_counterexample :
    let S : List (ZMod 3) := List.replicate 7 1
    let b : Fin S.length → ZMod 3 := fun i ↦ if i.1 < 6 then 1 else 0
    S.length = 3 + 4 ∧
      b ≠ 0 ∧
      ∑ i : Fin S.length, S[i] * (b i) ^ 2 = 0 ∧
      ∑ i : Fin S.length, (b i) ^ 2 = 0 ∧
      ∑ i : Fin S.length, (b i) ^ (3 - 1) = 0 ∧
      (Finset.univ.filter fun i : Fin S.length ↦ b i ≠ 0).card = 6 ∧
      (Finset.univ.filter fun i : Fin S.length ↦ b i ≠ 0).card ≠ 3 := by
  intro S b
  have hlen : S.length = 7 := List.length_replicate
  have hb_ne : b ≠ 0 := by
    intro h
    have h0 : b ⟨0, by simp [hlen]⟩ = 0 := congrFun h _
    simp [b] at h0
  have hsum2 : ∑ i : Fin S.length, (b i) ^ 2 = 0 := by
    have hsq : ∀ i : Fin S.length, (b i) ^ 2 = if i.1 < 6 then 1 else 0 := fun i ↦ by
      dsimp [b]
      split_ifs <;> simp
    simp_rw [hsq]
    have heq : (∑ i : Fin S.length, if i.1 < 6 then (1 : ZMod 3) else 0) =
        ∑ i : Fin 7, if i.1 < 6 then (1 : ZMod 3) else 0 :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    rw [heq]
    decide
  have hsum1 : ∑ i : Fin S.length, S[i] * (b i) ^ 2 = 0 := by
    have h1 : ∀ i : Fin S.length, S[i] * (b i) ^ 2 = (b i) ^ 2 := fun i ↦ by
      simp only [S, Fin.getElem_fin, List.getElem_replicate, one_mul]
    simp_rw [h1]
    exact hsum2
  have hsum3 : ∑ i : Fin S.length, (b i) ^ (3 - 1) = 0 := by
    simpa using hsum2
  have hcard : (Finset.univ.filter fun i : Fin S.length ↦ b i ≠ 0).card = 6 := by
    have heq : (Finset.univ.filter fun i : Fin S.length ↦ b i ≠ 0).card =
        (Finset.univ.filter fun i : Fin 7 ↦ (if i.1 < 6 then (1 : ZMod 3) else 0) ≠ 0).card := by
      refine Finset.card_bij (fun i _ ↦ i.cast hlen) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun j hj ↦ ⟨j.cast hlen.symm, ?_, by simp⟩)
      · simpa [b] using hi
      · exact Fin.ext (Fin.val_eq_of_eq h)
      · simpa [b] using hj
    rw [heq]
    decide
  exact ⟨by omega, hb_ne, hsum1, hsum2, hsum3, hcard, by omega⟩

/-- For `p = 3`, the constant `constE 3 (quadResidues 3) (oneSet 3)` still lies in
`[3 + 2, 3 + 4]` (in fact it equals `5`, since `quadResidues 3 = oneSet 3` and
`constE 3 (oneSet 3) (oneSet 3) = 5`). -/
theorem constE_quadResidues_oneSet_three_mem_Icc :
    3 + 2 ≤ constE 3 (quadResidues 3) (oneSet 3) ∧
      constE 3 (quadResidues 3) (oneSet 3) ≤ 3 + 4 := by
  have hval : constE 3 (quadResidues 3) (oneSet 3) = 5 := by
    rw [quadResidues_three, constE_oneSet_oneSet (by decide : 2 ≤ 3)]
  omega

/-- Explicit counterexample in `ZMod 5` showing that a length-`6` sequence `S` in which `0`
occurs maximally (`≥ 2` times), no two consecutive terms are equal, and at most `3` terms are
nonzero need not match `(x₁, 0, x₂, 0, x₃, 0)` or `(0, x₁, 0, x₂, 0, x₃)`: the sequence
`S = [0, 1, 2, 0, 3, 0]` satisfies all these hypotheses while avoiding both alternating zero
patterns, and still satisfies `IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) S`
(via weights `[1, 1, 1, -1, -1, -1]`). -/
theorem zmod5_alternating_pattern_omission_counterexample :
    let S : List (ZMod 5) := [0, 1, 2, 0, 3, 0]
    S.length = 6 ∧
      (∀ y : ZMod 5, S.count y ≤ S.count 0) ∧
      2 ≤ S.count 0 ∧
      (∀ i : Fin 5, S[i.1]'(by simp [S]; omega) ≠ S[i.1 + 1]'(by simp [S]; omega)) ∧
      S.countP (fun x ↦ decide (x ≠ 0)) ≤ 3 ∧
      ¬ (S[1] = 0 ∧ S[3] = 0 ∧ S[5] = 0) ∧
      ¬ (S[0] = 0 ∧ S[2] = 0 ∧ S[4] = 0) ∧
      IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) S := by
  intro S
  have hlen : S.length = 6 := rfl
  have hmode : ∀ y : ZMod 5, S.count y ≤ S.count 0 := by decide
  have h0 : 2 ≤ S.count 0 := by decide
  have hadj : ∀ i : Fin 5, S[i.1]'(by simp [S]; omega) ≠ S[i.1 + 1]'(by simp [S]; omega) := by
    intro i
    fin_cases i <;> decide
  have hnz : S.countP (fun x ↦ decide (x ≠ 0)) ≤ 3 := by decide
  have hpat1 : ¬ (S[1] = 0 ∧ S[3] = 0 ∧ S[5] = 0) := by dsimp [S]; decide
  have hpat2 : ¬ (S[0] = 0 ∧ S[2] = 0 ∧ S[4] = 0) := by dsimp [S]; decide
  have hdw : IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) S := by
    rw [isDoublyWeightedZeroSumSeq_oneSet_iff]
    let a : Fin S.length → ZMod 5 := fun i ↦ if i.1 < 3 then 1 else -1
    have h1Q : (1 : ZMod 5) ∈ quadResidues 5 := one_mem_quadResidues 5
    have hn1Q : (-1 : ZMod 5) ∈ quadResidues 5 :=
      neg_mem_quadResidues_of_mod_four_eq_one Nat.prime_five (by decide) h1Q
    refine ⟨by simp [S], a, fun i ↦ ?_, ?_, ?_⟩
    · dsimp [a]
      split_ifs <;> assumption
    · change ∑ i : Fin 6, a i * S[i.1] = 0
      rw [Fin.sum_univ_six]
      dsimp [a, S]
      decide
    · change ∑ i : Fin 6, a i = 0
      rw [Fin.sum_univ_six]
      dsimp [a]
      decide
  exact ⟨hlen, hmode, h0, hadj, hnz, hpat1, hpat2, hdw⟩

end Papers.arxiv_2601_14122

end
