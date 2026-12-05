module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, Suhas B N,
   "Invertibility of Anticommutator and Commutators of Higher Degree of n-potent Elements",
   arXiv:2607.08139 (2026-07-09), https://arxiv.org/abs/2607.08139. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2607_08139.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Higher-Degree Anticommutators, Commutators, and Powers of n-Potent Elements

This module formalizes the first part of Section 2 of Lama and Suhas B N (`arXiv:2607.08139`):
word-sum characterizations of higher-degree anticommutators and left/right commutators, explicit
degree-3 examples, the invertibility correspondence between higher-degree anticommutators and
commutators of `n`-potent elements and its idempotent specialization, periodicity of powers of
`n`-potent elements, the comparison between degree-`n` and degree-`m` invertibility and its
idempotent corollary, together with noncommutative matrix witnesses over `ℚ`.

## Main declarations

- `Papers.arxiv_2607_08139.higherAnticommutator_eq_sum_wordSumAnticomm`: word-sum formula for
  `higherAnticommutator`.
- `Papers.arxiv_2607_08139.higherLeftCommutator_eq_sub_wordSum`,
  `Papers.arxiv_2607_08139.higherRightCommutator_eq_sub_wordSum`,
  `Papers.arxiv_2607_08139.isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two`: word-sum
  formulas for higher left and right commutators and degree-2 unit equivalence.
- `Papers.arxiv_2607_08139.wordSum_degreeThree_eval`: exact degree-3 evaluations of the word sums
  and higher-degree anticommutator and commutators.
- `Papers.arxiv_2607_08139.isUnit_sub_and_higherAnticommutator_iff`: equivalence between
  invertibility of `a - b` and `higherAnticommutator a b n` and invertibility of `a + b`,
  `higherLeftCommutator a b n`, and `higherRightCommutator a b n`.
- `Papers.arxiv_2607_08139.isUnit_add_of_isIdempotentElem_isUnit_sub`,
  `Papers.arxiv_2607_08139.isUnit_higherAnticommutator_two_of_isUnit_higherLeftCommutator`:
  idempotent unit transfer for `a ± b` and degree-2 commutator-to-anticommutator unit implication.
- `Papers.arxiv_2607_08139.IsNPotent.pow_one_add_mul_pred`,
  `Papers.arxiv_2607_08139.IsNPotent.isNPotent_of_modEq`,
  `Papers.arxiv_2607_08139.pow_eq_self_iff_modEq`: periodicity criterion `x ^ m = x` for
  `n`-potent elements.
- `Papers.arxiv_2607_08139.higherAnticommutator_isUnit_higher_iff`,
  `Papers.arxiv_2607_08139.higherCommutators_isUnit_higher_iff`: higher-vs-lower degree
  invertibility characterizations via `∑ k ∈ Finset.range (m - 1), (a + b) ^ k`.
- `Papers.arxiv_2607_08139.idempotent_higherAnticommutator_isUnit_iff`,
  `Papers.arxiv_2607_08139.idempotent_higherCommutators_isUnit_iff`: specialization of the
  higher-vs-lower invertibility characterizations to idempotent elements.
- `Papers.arxiv_2607_08139.matrix2_idempotent_nonvacuity_witness`,
  `Papers.arxiv_2607_08139.matrix2_tripotent_nonvacuity_witness`: noncommutative `2 × 2` rational
  matrix witnesses jointly inhabiting the main theorems.

## Source correspondence

- `main.tex` (`arXiv:2607.08139`):
  - `\label{remark on anti-commutator}` (1):
    `Papers.arxiv_2607_08139.higherAnticommutator_eq_sum_wordSumAnticomm`.
  - `\label{REM: Remark on commutators of higher degree}` (1)–(3):
    `Papers.arxiv_2607_08139.higherLeftCommutator_eq_sub_wordSum`,
    `Papers.arxiv_2607_08139.higherRightCommutator_eq_sub_wordSum`,
    `Papers.arxiv_2607_08139.isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two`.
  - Degree-3 word-sum example (`\label{EG: Example to show definition and remark are same for
    higher degree anticommutators, commutators}`):
    `Papers.arxiv_2607_08139.wordSum_degreeThree_eval`.
  - `\label{THM: Invertability of anticommutator vs commutator}` (Theorem A):
    `Papers.arxiv_2607_08139.isUnit_sub_and_higherAnticommutator_iff`.
  - `\label{COR: Corollary for anticommutator vs commutator for n=2}`:
    `Papers.arxiv_2607_08139.isUnit_add_of_isIdempotentElem_isUnit_sub`,
    `Papers.arxiv_2607_08139.isUnit_higherAnticommutator_two_of_isUnit_higherLeftCommutator`.
  - `\label{LEM: when is x^k=x?}`:
    `Papers.arxiv_2607_08139.IsNPotent.pow_one_add_mul_pred`,
    `Papers.arxiv_2607_08139.IsNPotent.isNPotent_of_modEq`,
    `Papers.arxiv_2607_08139.pow_eq_self_iff_modEq`.
  - `\label{THM: Higher vs Lower}` (Theorem B):
    `Papers.arxiv_2607_08139.higherAnticommutator_isUnit_higher_iff`,
    `Papers.arxiv_2607_08139.higherCommutators_isUnit_higher_iff`.
  - `\label{COR: Higher vs Lower for Idempotents}`:
    `Papers.arxiv_2607_08139.idempotent_higherAnticommutator_isUnit_iff`,
    `Papers.arxiv_2607_08139.idempotent_higherCommutators_isUnit_iff`.
-/

public section

namespace Papers.arxiv_2607_08139

/-! ### Word-Sum Characterizations -/

private lemma sum_Icc_filter_eq_head {S : Type*} [Ring S] (a b : S) (m : ℕ)
    (idx : Fin (m + 1)) (c : Bool) :
    (∑ k ∈ Finset.Icc 1 (m + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
        w idx = c ∧ (Finset.univ.filter fun i ↦ w i = c).card = k), wordProd a b w) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦ w idx = c), wordProd a b w := by
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦ w idx = c),
      (Finset.univ.filter fun i ↦ w i = c).card ∈ Finset.Icc 1 (m + 1) := by
    intro w hw
    have hidx : idx ∈ Finset.univ.filter fun i ↦ w i = c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    refine Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨idx, hidx⟩, ?_⟩
    simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun i ↦ w i = c)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.filter_filter]

private lemma sum_filter_eq_all {S : Type*} [Ring S] (a b : S) (m : ℕ)
    (idx : Fin (m + 1)) (c : Bool) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
        w idx = c ∧ (Finset.univ.filter fun i ↦ w i = c).card = m + 1), wordProd a b w) =
      (if c then a else b) ^ (m + 1) := by
  have hfilt : Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
      w idx = c ∧ (Finset.univ.filter fun i ↦ w i = c).card = m + 1) = {fun _ ↦ c} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
    constructor
    · rintro ⟨_, hcard⟩
      have hcard' : (Finset.univ.filter fun i : Fin (m + 1) ↦ w i = c).card =
          (Finset.univ : Finset (Fin (m + 1))).card := by
        simpa [Finset.card_univ, Fintype.card_fin] using hcard
      rw [Finset.card_filter_eq_iff] at hcard'
      exact fun i ↦ hcard' i (Finset.mem_univ i)
    · intro hw
      refine ⟨hw idx, ?_⟩
      simp [hw, Fintype.card_fin]
  rw [hfilt, Finset.sum_singleton]
  cases c with
  | false => simp [wordProd_const_false]
  | true => simp [wordProd_const_true]

/-- For `2 ≤ n`, the degree-`n` anticommutator of `a` and `b` equals the sum of
`wordSumAnticomm a b n k` over `k ∈ Finset.Icc 1 (n - 1)`. -/
theorem higherAnticommutator_eq_sum_wordSumAnticomm {S : Type*} [Ring S] (a b : S) {n : ℕ}
    (hn : 2 ≤ n) :
    higherAnticommutator a b n = ∑ k ∈ Finset.Icc 1 (n - 1), wordSumAnticomm a b n k := by
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)),
      (Finset.univ.filter fun i ↦ w i = true).card ∈ Finset.Icc 0 n := fun w _ ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun i ↦ w i = true)⟩
  have hsum : (a + b) ^ n = ∑ k ∈ Finset.Icc 0 n, wordSumAnticomm a b n k := by
    rw [add_pow_eq_sum_wordProd, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wordSumAnticomm_def]
  have hzero : wordSumAnticomm a b n 0 = b ^ n := by
    rw [wordSumAnticomm_def]
    have hfilt : (Finset.univ.filter fun w : Fin n → Bool ↦
        (Finset.univ.filter fun i ↦ w i = true).card = 0) = {fun _ ↦ false} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_singleton, funext_iff]
      simp
    rw [hfilt, Finset.sum_singleton, wordProd_const_false]
  have hself : wordSumAnticomm a b n n = a ^ n := by
    rw [wordSumAnticomm_def]
    have hfilt : (Finset.univ.filter fun w : Fin n → Bool ↦
        (Finset.univ.filter fun i ↦ w i = true).card = n) = {fun _ ↦ true} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
      constructor
      · intro hcard
        have hcard' : (Finset.univ.filter fun i : Fin n ↦ w i = true).card =
            (Finset.univ : Finset (Fin n)).card := by
          simpa [Finset.card_univ, Fintype.card_fin] using hcard
        rw [Finset.card_filter_eq_iff] at hcard'
        exact fun i ↦ hcard' i (Finset.mem_univ i)
      · intro hw
        simp [hw, Fintype.card_fin]
    rw [hfilt, Finset.sum_singleton, wordProd_const_true]
  have hn1 : n - 1 + 1 = n := by omega
  rw [← hn1, Finset.sum_Icc_succ_top (by omega), hn1, hself] at hsum
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc, hzero] at hsum
  rw [higherAnticommutator_def, hsum]
  abel

private lemma sum_Icc_wordSumLeftCommA {S : Type*} [Ring S] (a b : S) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, wordSumLeftCommA a b (m + 1) k) + a ^ (m + 1) = a * (a + b) ^ m := by
  have hcongr : ∀ k ∈ Finset.Icc 1 (m + 1),
      wordSumLeftCommA a b (m + 1) k =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
          w 0 = true ∧ (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w := by
    intro k _
    rw [wordSumLeftCommA_def]
    refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
    exact and_congr ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨Nat.succ_pos m, h0⟩⟩ Iff.rfl
  have htop : wordSumLeftCommA a b (m + 1) (m + 1) = a ^ (m + 1) := by
    rw [hcongr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simpa using sum_filter_eq_all a b m 0 true
  rw [← htop, ← Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl hcongr,
    sum_Icc_filter_eq_head a b m 0 true, ← sum_wordProd_cons_eq_filter a b m true,
    ← mul_sum_wordProd a b m true, ← add_pow_eq_sum_wordProd]
  simp

private lemma sum_Icc_wordSumLeftCommB {S : Type*} [Ring S] (a b : S) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, wordSumLeftCommB a b (m + 1) k) + b ^ (m + 1) = b * (a + b) ^ m := by
  have hcongr : ∀ k ∈ Finset.Icc 1 (m + 1),
      wordSumLeftCommB a b (m + 1) k =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
          w 0 = false ∧ (Finset.univ.filter fun i ↦ w i = false).card = k), wordProd a b w := by
    intro k _
    rw [wordSumLeftCommB_def]
    refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
    exact and_congr ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨Nat.succ_pos m, h0⟩⟩ Iff.rfl
  have htop : wordSumLeftCommB a b (m + 1) (m + 1) = b ^ (m + 1) := by
    rw [hcongr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simpa using sum_filter_eq_all a b m 0 false
  rw [← htop, ← Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl hcongr,
    sum_Icc_filter_eq_head a b m 0 false, ← sum_wordProd_cons_eq_filter a b m false,
    ← mul_sum_wordProd a b m false, ← add_pow_eq_sum_wordProd]
  simp

private lemma sum_Icc_wordSumRightCommA {S : Type*} [Ring S] (a b : S) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, wordSumRightCommA a b (m + 1) k) + a ^ (m + 1) = (a + b) ^ m * a := by
  have hcongr : ∀ k ∈ Finset.Icc 1 (m + 1),
      wordSumRightCommA a b (m + 1) k =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
          w (Fin.last m) = true ∧ (Finset.univ.filter fun i ↦ w i = true).card = k),
          wordProd a b w := by
    intro k _
    rw [wordSumRightCommA_def]
    refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
    exact and_congr ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨Nat.succ_pos m, hm⟩⟩ Iff.rfl
  have htop : wordSumRightCommA a b (m + 1) (m + 1) = a ^ (m + 1) := by
    rw [hcongr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simpa using sum_filter_eq_all a b m (Fin.last m) true
  rw [← htop, ← Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl hcongr,
    sum_Icc_filter_eq_head a b m (Fin.last m) true, ← sum_wordProd_snoc_eq_filter a b m true,
    ← sum_wordProd_mul a b m true, ← add_pow_eq_sum_wordProd]
  simp

private lemma sum_Icc_wordSumRightCommB {S : Type*} [Ring S] (a b : S) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, wordSumRightCommB a b (m + 1) k) + b ^ (m + 1) = (a + b) ^ m * b := by
  have hcongr : ∀ k ∈ Finset.Icc 1 (m + 1),
      wordSumRightCommB a b (m + 1) k =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Bool ↦
          w (Fin.last m) = false ∧ (Finset.univ.filter fun i ↦ w i = false).card = k),
          wordProd a b w := by
    intro k _
    rw [wordSumRightCommB_def]
    refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
    exact and_congr ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨Nat.succ_pos m, hm⟩⟩ Iff.rfl
  have htop : wordSumRightCommB a b (m + 1) (m + 1) = b ^ (m + 1) := by
    rw [hcongr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simpa using sum_filter_eq_all a b m (Fin.last m) false
  rw [← htop, ← Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl hcongr,
    sum_Icc_filter_eq_head a b m (Fin.last m) false, ← sum_wordProd_snoc_eq_filter a b m false,
    ← sum_wordProd_mul a b m false, ← add_pow_eq_sum_wordProd]
  simp

/-- For `2 ≤ n`, the degree-`n` left commutator of `a` and `b` equals
`∑ k ∈ Finset.Icc 1 (n - 1), wordSumLeftCommA a b n k` minus
`∑ k ∈ Finset.Icc 1 (n - 1), wordSumLeftCommB a b n k`. -/
theorem higherLeftCommutator_eq_sub_wordSum {S : Type*} [Ring S] (a b : S) {n : ℕ} (hn : 2 ≤ n) :
    higherLeftCommutator a b n =
      (∑ k ∈ Finset.Icc 1 (n - 1), wordSumLeftCommA a b n k) -
        ∑ k ∈ Finset.Icc 1 (n - 1), wordSumLeftCommB a b n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha := sum_Icc_wordSumLeftCommA a b m
  have hb := sum_Icc_wordSumLeftCommB a b m
  rw [higherLeftCommutator_def, Nat.add_sub_cancel, sub_mul, ← ha, ← hb]
  abel

/-- For `2 ≤ n`, the degree-`n` right commutator of `a` and `b` equals
`∑ k ∈ Finset.Icc 1 (n - 1), wordSumRightCommA a b n k` minus
`∑ k ∈ Finset.Icc 1 (n - 1), wordSumRightCommB a b n k`. -/
theorem higherRightCommutator_eq_sub_wordSum {S : Type*} [Ring S] (a b : S) {n : ℕ}
    (hn : 2 ≤ n) :
    higherRightCommutator a b n =
      (∑ k ∈ Finset.Icc 1 (n - 1), wordSumRightCommA a b n k) -
        ∑ k ∈ Finset.Icc 1 (n - 1), wordSumRightCommB a b n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha := sum_Icc_wordSumRightCommA a b m
  have hb := sum_Icc_wordSumRightCommB a b m
  rw [higherRightCommutator_def, Nat.add_sub_cancel, mul_sub, ← ha, ← hb]
  abel

/-- At degree `2`, `higherLeftCommutator a b 2` is a unit if and only if
`higherRightCommutator a b 2` is a unit. -/
theorem isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two {S : Type*} [Ring S]
    (a b : S) :
    IsUnit (higherLeftCommutator a b 2) ↔ IsUnit (higherRightCommutator a b 2) := by
  rw [higherRightCommutator_two_eq_neg_higherLeftCommutator_two, IsUnit.neg_iff]

/-! ### Degree-3 Word-Sum Evaluations -/

private def word3 (c₀ c₁ c₂ : Bool) : Fin 3 → Bool :=
  Fin.cons c₀ (Fin.cons c₁ (Fin.cons c₂ finZeroElim))

private lemma wordProd_three {S : Type*} [Monoid S] (a b : S) (c₀ c₁ c₂ : Bool) :
    wordProd a b (word3 c₀ c₁ c₂) =
      (if c₀ then a else b) * (if c₁ then a else b) * (if c₂ then a else b) := by
  rw [word3, wordProd_succ_cons, wordProd_succ_cons, wordProd_succ_cons, wordProd_zero, mul_one,
    mul_assoc]

private lemma word3_count (c₀ c₁ c₂ c : Bool) :
    (Finset.univ.filter fun i : Fin 3 ↦ word3 c₀ c₁ c₂ i = c).card =
      (if c₀ = c then 1 else 0) + (if c₁ = c then 1 else 0) + (if c₂ = c then 1 else 0) := by
  cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c <;> decide

private lemma word3_last (c₀ c₁ c₂ : Bool) (h : 3 - 1 < 3) :
    word3 c₀ c₁ c₂ ⟨3 - 1, h⟩ = c₂ := rfl

private lemma sum_filter_fin3 {S : Type*} [Ring S] (a b : S) (P : (Fin 3 → Bool) → Prop)
    [DecidablePred P] :
    (∑ w ∈ Finset.univ.filter P, wordProd a b w) =
      ∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool,
        if P (word3 c₀ c₁ c₂) then
          (if c₀ then a else b) * (if c₁ then a else b) * (if c₂ then a else b)
        else 0 := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun w ↦ (w 0, w 1, w 2)
      invFun := fun p ↦ word3 p.1 p.2.1 p.2.2
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨c₀, c₁, c₂⟩; rfl }
  have hsum : (∑ w : Fin 3 → Bool, if P w then wordProd a b w else 0) =
      ∑ p : Bool × Bool × Bool,
        if P (word3 p.1 p.2.1 p.2.2) then
          (if p.1 then a else b) * (if p.2.1 then a else b) * (if p.2.2 then a else b)
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    have hw : word3 (w 0) (w 1) (w 2) = w := by ext i; fin_cases i <;> rfl
    simp only [e, Equiv.coe_fn_mk]
    conv_lhs => rw [← hw, wordProd_three]
  rw [Finset.sum_filter, hsum]
  simp only [Fintype.sum_prod_type]

/-- Explicit degree-3 evaluations of `wordSumAnticomm`, `wordSumLeftCommA`, `wordSumLeftCommB`,
`wordSumRightCommA`, `wordSumRightCommB`, `higherAnticommutator`, `higherLeftCommutator`, and
`higherRightCommutator`. -/
theorem wordSum_degreeThree_eval {S : Type*} [Ring S] (a b : S) :
    wordSumAnticomm a b 3 1 = a * b ^ 2 + b ^ 2 * a + b * a * b ∧
    wordSumAnticomm a b 3 2 = a ^ 2 * b + b * a ^ 2 + a * b * a ∧
    wordSumLeftCommA a b 3 1 = a * b ^ 2 ∧
    wordSumLeftCommA a b 3 2 = a ^ 2 * b + a * b * a ∧
    wordSumLeftCommB a b 3 1 = b * a ^ 2 ∧
    wordSumLeftCommB a b 3 2 = b ^ 2 * a + b * a * b ∧
    wordSumRightCommA a b 3 1 = b ^ 2 * a ∧
    wordSumRightCommA a b 3 2 = b * a ^ 2 + a * b * a ∧
    wordSumRightCommB a b 3 1 = a ^ 2 * b ∧
    wordSumRightCommB a b 3 2 = a * b ^ 2 + b * a * b ∧
    higherAnticommutator a b 3 =
      (a * b ^ 2 + b ^ 2 * a + b * a * b) + (a ^ 2 * b + b * a ^ 2 + a * b * a) ∧
    higherLeftCommutator a b 3 =
      (a * b ^ 2 + a ^ 2 * b + a * b * a) - (b * a ^ 2 + b ^ 2 * a + b * a * b) ∧
    higherRightCommutator a b 3 =
      (b ^ 2 * a + b * a ^ 2 + a * b * a) - (a ^ 2 * b + a * b ^ 2 + b * a * b) := by
  have hW1 : wordSumAnticomm a b 3 1 = a * b ^ 2 + b ^ 2 * a + b * a * b := by
    rw [wordSumAnticomm_def, sum_filter_fin3]
    simp_rw [word3_count]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hW2 : wordSumAnticomm a b 3 2 = a ^ 2 * b + b * a ^ 2 + a * b * a := by
    rw [wordSumAnticomm_def, sum_filter_fin3]
    simp_rw [word3_count]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hLA1 : wordSumLeftCommA a b 3 1 = a * b ^ 2 := by
    rw [wordSumLeftCommA_def, sum_filter_fin3]
    simp_rw [word3_count, show ∀ h : 0 < 3, ∀ c₀ c₁ c₂,
      word3 c₀ c₁ c₂ ⟨0, h⟩ = c₀ from fun _ _ _ _ ↦ rfl]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hLA2 : wordSumLeftCommA a b 3 2 = a ^ 2 * b + a * b * a := by
    rw [wordSumLeftCommA_def, sum_filter_fin3]
    simp_rw [word3_count, show ∀ h : 0 < 3, ∀ c₀ c₁ c₂,
      word3 c₀ c₁ c₂ ⟨0, h⟩ = c₀ from fun _ _ _ _ ↦ rfl]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hLB1 : wordSumLeftCommB a b 3 1 = b * a ^ 2 := by
    rw [wordSumLeftCommB_def, sum_filter_fin3]
    simp_rw [word3_count, show ∀ h : 0 < 3, ∀ c₀ c₁ c₂,
      word3 c₀ c₁ c₂ ⟨0, h⟩ = c₀ from fun _ _ _ _ ↦ rfl]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hLB2 : wordSumLeftCommB a b 3 2 = b ^ 2 * a + b * a * b := by
    rw [wordSumLeftCommB_def, sum_filter_fin3]
    simp_rw [word3_count, show ∀ h : 0 < 3, ∀ c₀ c₁ c₂,
      word3 c₀ c₁ c₂ ⟨0, h⟩ = c₀ from fun _ _ _ _ ↦ rfl]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hRA1 : wordSumRightCommA a b 3 1 = b ^ 2 * a := by
    rw [wordSumRightCommA_def, sum_filter_fin3]
    simp_rw [word3_count, word3_last]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hRA2 : wordSumRightCommA a b 3 2 = b * a ^ 2 + a * b * a := by
    rw [wordSumRightCommA_def, sum_filter_fin3]
    simp_rw [word3_count, word3_last]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hRB1 : wordSumRightCommB a b 3 1 = a ^ 2 * b := by
    rw [wordSumRightCommB_def, sum_filter_fin3]
    simp_rw [word3_count, word3_last]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  have hRB2 : wordSumRightCommB a b 3 2 = a * b ^ 2 + b * a * b := by
    rw [wordSumRightCommB_def, sum_filter_fin3]
    simp_rw [word3_count, word3_last]
    simp only [Fintype.sum_bool, Nat.succ_pos, exists_const, ↓reduceIte, Bool.false_eq_true]
    norm_num; noncomm_ring
  refine ⟨hW1, hW2, hLA1, hLA2, hLB1, hLB2, hRA1, hRA2, hRB1, hRB2, ?_, ?_, ?_⟩
  · rw [higherAnticommutator_eq_sum_wordSumAnticomm a b (by omega),
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
    simp [hW1, hW2]
  · rw [higherLeftCommutator_eq_sub_wordSum a b (by omega),
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
    simp [hLA1, hLA2, hLB1, hLB2, add_assoc]
  · rw [higherRightCommutator_eq_sub_wordSum a b (by omega),
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
    simp [hRA1, hRA2, hRB1, hRB2, add_assoc]

/-! ### Invertibility of Anticommutators vs Commutators -/

private lemma isUnit_of_mul_isUnit_both {S : Type*} [Monoid S] {x y : S}
    (hxy : IsUnit (x * y)) (hyx : IsUnit (y * x)) : IsUnit x ∧ IsUnit y := by
  obtain ⟨r₁, hr₁⟩ := hxy.exists_right_inv
  obtain ⟨l₁, hl₁⟩ := hxy.exists_left_inv
  obtain ⟨r₂, hr₂⟩ := hyx.exists_right_inv
  obtain ⟨l₂, hl₂⟩ := hyx.exists_left_inv
  refine ⟨isUnit_iff_exists_and_exists.mpr ⟨⟨y * r₁, by rw [← mul_assoc, hr₁]⟩,
    ⟨l₂ * y, by rw [mul_assoc, hl₂]⟩⟩,
    isUnit_iff_exists_and_exists.mpr ⟨⟨x * r₂, by rw [← mul_assoc, hr₂]⟩,
    ⟨l₁ * x, by rw [mul_assoc, hl₁]⟩⟩⟩

private lemma commute_add_pow_pred_sub_one {S : Type*} [Ring S] (a b : S) (n : ℕ) :
    Commute (a + b) ((a + b) ^ (n - 1) - 1) :=
  ((Commute.refl (a + b)).pow_right (n - 1)).sub_right (Commute.one_right _)

private lemma isUnit_sub_and_pow_pred_sub_one_of_commutators {S : Type*} [Ring S] {n : ℕ}
    {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hL : IsUnit (higherLeftCommutator a b n)) (hR : IsUnit (higherRightCommutator a b n)) :
    IsUnit (a - b) ∧ IsUnit ((a + b) ^ (n - 1) - 1) := by
  rw [higherLeftCommutator_eq_of_isNPotent ha hb] at hL
  rw [higherRightCommutator_eq_of_isNPotent ha hb] at hR
  exact isUnit_of_mul_isUnit_both hL hR

/-- For `2 ≤ n` and `n`-potent elements `a, b` in a ring `S`, `a - b` and
`higherAnticommutator a b n` are units if and only if `a + b`, `higherLeftCommutator a b n`, and
`higherRightCommutator a b n` are units. -/
theorem isUnit_sub_and_higherAnticommutator_iff {S : Type*} [Ring S] {n : ℕ} (hn : 2 ≤ n)
    {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n) :
    (IsUnit (a - b) ∧ IsUnit (higherAnticommutator a b n)) ↔
      (IsUnit (a + b) ∧ IsUnit (higherLeftCommutator a b n) ∧
        IsUnit (higherRightCommutator a b n)) := by
  constructor
  · rintro ⟨hsub, hanti⟩
    rw [higherAnticommutator_eq_of_isNPotent hn ha hb,
      (commute_add_pow_pred_sub_one a b n).isUnit_mul_iff] at hanti
    refine ⟨hanti.1, ?_, ?_⟩
    · rw [higherLeftCommutator_eq_of_isNPotent ha hb]
      exact hsub.mul hanti.2
    · rw [higherRightCommutator_eq_of_isNPotent ha hb]
      exact hanti.2.mul hsub
  · rintro ⟨hadd, hL, hR⟩
    obtain ⟨hsub, hpow⟩ := isUnit_sub_and_pow_pred_sub_one_of_commutators ha hb hL hR
    refine ⟨hsub, ?_⟩
    rw [higherAnticommutator_eq_of_isNPotent hn ha hb]
    exact hadd.mul hpow

/-- If `a` and `b` are idempotent elements in a ring `S` and `a - b` is a unit, then `a + b` is a
unit. -/
theorem isUnit_add_of_isIdempotentElem_isUnit_sub {S : Type*} [Ring S] {a b : S}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (hsub : IsUnit (a - b)) :
    IsUnit (a + b) := by
  have h1 : (a + b) * (2 - a - b) = (a - b) ^ 2 := by
    calc
      (a + b) * (2 - a - b) = 2 * a - a * a - a * b + 2 * b - b * a - b * b := by noncomm_ring
      _ = 2 * a - a - a * b + 2 * b - b * a - b := by rw [ha.eq, hb.eq]
      _ = a - a * b - b * a + b := by noncomm_ring
      _ = a * a - a * b - b * a + b * b := by rw [ha.eq, hb.eq]
      _ = (a - b) ^ 2 := by noncomm_ring
  have h2 : (2 - a - b) * (a + b) = (a - b) ^ 2 := by
    calc
      (2 - a - b) * (a + b) = 2 * a + 2 * b - a * a - a * b - b * a - b * b := by noncomm_ring
      _ = 2 * a + 2 * b - a - a * b - b * a - b := by rw [ha.eq, hb.eq]
      _ = a - a * b - b * a + b := by noncomm_ring
      _ = a * a - a * b - b * a + b * b := by rw [ha.eq, hb.eq]
      _ = (a - b) ^ 2 := by noncomm_ring
  have hcomm : Commute (a + b) (2 - a - b) := by
    rw [Commute, SemiconjBy, h1, h2]
  have hunit : IsUnit ((a + b) * (2 - a - b)) := by
    rw [h1]
    exact hsub.pow 2
  exact (hcomm.isUnit_mul_iff.mp hunit).1

/-- If `a` and `b` are idempotent elements in a ring `S` such that `higherLeftCommutator a b 2`
is a unit, then `higherAnticommutator a b 2` is a unit. -/
theorem isUnit_higherAnticommutator_two_of_isUnit_higherLeftCommutator {S : Type*} [Ring S]
    {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hcomm : IsUnit (higherLeftCommutator a b 2)) :
    IsUnit (higherAnticommutator a b 2) := by
  have hR : IsUnit (higherRightCommutator a b 2) :=
    (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mp hcomm
  have ha2 : IsNPotent a 2 := (isNPotent_two_iff_isIdempotentElem a).mpr ha
  have hb2 : IsNPotent b 2 := (isNPotent_two_iff_isIdempotentElem b).mpr hb
  have hsub : IsUnit (a - b) :=
    (isUnit_sub_and_pow_pred_sub_one_of_commutators ha2 hb2 hcomm hR).1
  have hadd : IsUnit (a + b) := isUnit_add_of_isIdempotentElem_isUnit_sub ha hb hsub
  exact ((isUnit_sub_and_higherAnticommutator_iff (by omega) ha2 hb2).mpr ⟨hadd, hcomm, hR⟩).2

/-! ### Periodicity of Powers of `n`-Potent Elements -/

namespace IsNPotent

/-- For an `n`-potent element `x` (`1 ≤ n`), `x ^ (1 + k * (n - 1)) = x` for all `k : ℕ`. -/
theorem pow_one_add_mul_pred {S : Type*} [Monoid S] {x : S} {n : ℕ} (hx : IsNPotent x n)
    (hn : 1 ≤ n) (k : ℕ) :
    x ^ (1 + k * (n - 1)) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_add, ih, hx.self_mul_pow_pred hn]

/-- If `x` is `n`-potent with `1 ≤ n` and `1 ≤ m` satisfies `m ≡ 1 [MOD n - 1]`, then `x` is also
`m`-potent. -/
theorem isNPotent_of_modEq {S : Type*} [Monoid S] {x : S} {n m : ℕ} (hx : IsNPotent x n)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmod : m ≡ 1 [MOD n - 1]) :
    IsNPotent x m := by
  rw [isNPotent_iff]
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hm).mp hmod.symm
  have hmk : m = 1 + k * (n - 1) := by
    rw [Nat.mul_comm] at hk
    omega
  rw [hmk]
  exact hx.pow_one_add_mul_pred hn k

end IsNPotent

/-- If `x` is `n`-potent (`2 ≤ n`) and `x, x^2, ..., x^(n-1)` are pairwise distinct, then for
`1 ≤ m`, `x ^ m = x` if and only if `m ≡ 1 [MOD n - 1]`. -/
theorem pow_eq_self_iff_modEq {S : Type*} [Monoid S] {x : S} {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hx : IsNPotent x n)
    (hdist : Set.InjOn (fun k : ℕ ↦ x ^ k) (Set.Icc 1 (n - 1))) :
    x ^ m = x ↔ m ≡ 1 [MOD n - 1] := by
  constructor
  · intro hxm
    have hpos : 0 < n - 1 := by omega
    let q : ℕ := (m - 1) / (n - 1)
    let r₀ : ℕ := (m - 1) % (n - 1)
    have hr₀_lt : r₀ < n - 1 := Nat.mod_lt (m - 1) hpos
    have hdiv : m - 1 = (n - 1) * q + r₀ := (Nat.div_add_mod (m - 1) (n - 1)).symm
    have hm_split : m = (1 + q * (n - 1)) + r₀ := by
      rw [Nat.mul_comm] at hdiv
      omega
    have hpow_r : x ^ m = x ^ (r₀ + 1) := by
      rw [hm_split, pow_add, hx.pow_one_add_mul_pred (by omega) q, ← pow_succ']
    have hr_mem : r₀ + 1 ∈ Set.Icc 1 (n - 1) := ⟨by omega, by omega⟩
    have h1_mem : (1 : ℕ) ∈ Set.Icc 1 (n - 1) := ⟨le_rfl, by omega⟩
    have hr_eq : r₀ + 1 = 1 :=
      hdist hr_mem h1_mem (by dsimp only; rw [← hpow_r, pow_one, hxm])
    have hdvd : n - 1 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.modEq_iff_dvd' hm).mpr hdvd |>.symm
  · intro hmod
    exact (hx.isNPotent_of_modEq (by omega) hm hmod).eq

/-! ### Higher vs Lower Degree Invertibility -/

private lemma isUnit_add_and_sub_one_of_isUnit_higherAnticommutator {S : Type*} [Ring S] {n : ℕ}
    (hn : 2 ≤ n) {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hanti : IsUnit (higherAnticommutator a b n)) :
    IsUnit (a + b) ∧ IsUnit (a + b - 1) := by
  rw [higherAnticommutator_eq_of_isNPotent hn ha hb,
    (commute_add_pow_pred_sub_one a b n).isUnit_mul_iff] at hanti
  have hfac := hanti.2
  rw [pow_sub_one_eq_sub_one_mul_sum_range (a + b) (n - 1),
    (commute_sub_one_sum_range (a + b) (n - 1)).isUnit_mul_iff] at hfac
  exact ⟨hanti.1, hfac.1⟩

/-- If `a, b` are `n`-potent (`2 ≤ n`) and also `m`-potent (`n < m`) with
`higherAnticommutator a b n`, `higherLeftCommutator a b n`, and `higherRightCommutator a b n`
all units, then `higherAnticommutator a b m` is a unit if and only if
`∑ k ∈ Finset.range (m - 1), (a + b) ^ k` is a unit. -/
theorem higherAnticommutator_isUnit_higher_iff {S : Type*} [Ring S] {n m : ℕ} (hn : 2 ≤ n)
    (hmn : n < m) {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hunit : IsUnit (higherAnticommutator a b n) ∧ IsUnit (higherLeftCommutator a b n) ∧
      IsUnit (higherRightCommutator a b n))
    (ham : IsNPotent a m) (hbm : IsNPotent b m) :
    IsUnit (higherAnticommutator a b m) ↔ IsUnit (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hadd, hsub1⟩ := isUnit_add_and_sub_one_of_isUnit_higherAnticommutator hn ha hb hunit.1
  have hcomm : Commute ((a + b) * (a + b - 1)) (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) := by
    refine Commute.mul_left ?_ (commute_sub_one_sum_range (a + b) (m - 1))
    exact Commute.sum_right _ _ _ fun k _ ↦ (Commute.refl (a + b)).pow_right k
  rw [higherAnticommutator_eq_factor_geomSum hm2 ham hbm, hcomm.isUnit_mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hadd.mul hsub1, h⟩⟩

/-- If `a, b` are `n`-potent (`2 ≤ n`) and also `m`-potent with `higherAnticommutator a b n`,
`higherLeftCommutator a b n`, and `higherRightCommutator a b n` all units, then
`higherLeftCommutator a b m` and `higherRightCommutator a b m` are units if and only if
`∑ k ∈ Finset.range (m - 1), (a + b) ^ k` is a unit. -/
theorem higherCommutators_isUnit_higher_iff {S : Type*} [Ring S] {n m : ℕ} (hn : 2 ≤ n)
    {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hunit : IsUnit (higherAnticommutator a b n) ∧ IsUnit (higherLeftCommutator a b n) ∧
      IsUnit (higherRightCommutator a b n))
    (ham : IsNPotent a m) (hbm : IsNPotent b m) :
    (IsUnit (higherLeftCommutator a b m) ∧ IsUnit (higherRightCommutator a b m)) ↔
      IsUnit (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) := by
  have hsub : IsUnit (a - b) :=
    ((isUnit_sub_and_higherAnticommutator_iff hn ha hb).mpr
      ⟨(isUnit_add_and_sub_one_of_isUnit_higherAnticommutator hn ha hb hunit.1).1,
        hunit.2.1, hunit.2.2⟩).1
  have hsub1 : IsUnit (a + b - 1) :=
    (isUnit_add_and_sub_one_of_isUnit_higherAnticommutator hn ha hb hunit.1).2
  have hcomm : Commute (a + b - 1) (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) :=
    commute_sub_one_sum_range (a + b) (m - 1)
  constructor
  · rintro ⟨hLm, hRm⟩
    rw [higherLeftCommutator_eq_factor_geomSum ham hbm] at hLm
    rw [higherRightCommutator_eq_factor_geomSum ham hbm] at hRm
    have hprod : IsUnit ((a + b - 1) * ∑ k ∈ Finset.range (m - 1), (a + b) ^ k) :=
      (isUnit_of_mul_isUnit_both hLm hRm).2
    exact (hcomm.isUnit_mul_iff.mp hprod).2
  · intro hsum
    have hprod : IsUnit ((a + b - 1) * ∑ k ∈ Finset.range (m - 1), (a + b) ^ k) :=
      hsub1.mul hsum
    rw [higherLeftCommutator_eq_factor_geomSum ham hbm,
      higherRightCommutator_eq_factor_geomSum ham hbm]
    exact ⟨hsub.mul hprod, hprod.mul hsub⟩

/-- If `a` and `b` are idempotents such that `higherAnticommutator a b 2` and one of
`higherLeftCommutator a b 2` or `higherRightCommutator a b 2` are units, then for every `m > 2`,
`higherAnticommutator a b m` is a unit if and only if `∑ k ∈ Finset.range (m - 1), (a + b) ^ k`
is a unit. -/
theorem idempotent_higherAnticommutator_isUnit_iff {S : Type*} [Ring S] {m : ℕ} (hm : 2 < m)
    {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hanti : IsUnit (higherAnticommutator a b 2))
    (hcomm : IsUnit (higherLeftCommutator a b 2) ∨ IsUnit (higherRightCommutator a b 2)) :
    IsUnit (higherAnticommutator a b m) ↔ IsUnit (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) := by
  have ha2 : IsNPotent a 2 := (isNPotent_two_iff_isIdempotentElem a).mpr ha
  have hb2 : IsNPotent b 2 := (isNPotent_two_iff_isIdempotentElem b).mpr hb
  have hL : IsUnit (higherLeftCommutator a b 2) :=
    hcomm.elim id (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mpr
  have hR : IsUnit (higherRightCommutator a b 2) :=
    (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mp hL
  have hmod : m ≡ 1 [MOD 2 - 1] := Nat.modEq_one
  have ham : IsNPotent a m := ha2.isNPotent_of_modEq (by omega) (by omega) hmod
  have hbm : IsNPotent b m := hb2.isNPotent_of_modEq (by omega) (by omega) hmod
  exact higherAnticommutator_isUnit_higher_iff (by omega) hm ha2 hb2 ⟨hanti, hL, hR⟩ ham hbm

/-- If `a` and `b` are idempotents such that `higherAnticommutator a b 2` and one of
`higherLeftCommutator a b 2` or `higherRightCommutator a b 2` are units, then for every `m > 2`,
`higherLeftCommutator a b m` and `higherRightCommutator a b m` are units if and only if
`∑ k ∈ Finset.range (m - 1), (a + b) ^ k` is a unit. -/
theorem idempotent_higherCommutators_isUnit_iff {S : Type*} [Ring S] {m : ℕ} (hm : 2 < m)
    {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hanti : IsUnit (higherAnticommutator a b 2))
    (hcomm : IsUnit (higherLeftCommutator a b 2) ∨ IsUnit (higherRightCommutator a b 2)) :
    (IsUnit (higherLeftCommutator a b m) ∧ IsUnit (higherRightCommutator a b m)) ↔
      IsUnit (∑ k ∈ Finset.range (m - 1), (a + b) ^ k) := by
  have ha2 : IsNPotent a 2 := (isNPotent_two_iff_isIdempotentElem a).mpr ha
  have hb2 : IsNPotent b 2 := (isNPotent_two_iff_isIdempotentElem b).mpr hb
  have hL : IsUnit (higherLeftCommutator a b 2) :=
    hcomm.elim id (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mpr
  have hR : IsUnit (higherRightCommutator a b 2) :=
    (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mp hL
  have hmod : m ≡ 1 [MOD 2 - 1] := Nat.modEq_one
  have ham : IsNPotent a m := ha2.isNPotent_of_modEq (by omega) (by omega) hmod
  have hbm : IsNPotent b m := hb2.isNPotent_of_modEq (by omega) (by omega) hmod
  exact higherCommutators_isUnit_higher_iff (by omega) ha2 hb2 ⟨hanti, hL, hR⟩ ham hbm

/-! ### Intended-Domain Non-Vacuity Witnesses in `Matrix (Fin 2) (Fin 2) ℚ` -/

private lemma matrix2_isUnit_of_mul {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (hAB : A * B = 1) (hBA : B * A = 1) : IsUnit A :=
  ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- Noncommutative rational `2 × 2` matrix witness (`a = [[1, 0], [0, 0]]`,
`b = [[1/2, 1/2], [1/2, 1/2]]`) showing joint non-vacuity of the idempotent invertibility
equivalences at degrees `2` and `3`. -/
theorem matrix2_idempotent_nonvacuity_witness :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ,
      a * b ≠ b * a ∧
      IsIdempotentElem a ∧ IsIdempotentElem b ∧
      IsUnit (higherAnticommutator a b 2) ∧
      IsUnit (higherLeftCommutator a b 2) ∧
      IsUnit (higherRightCommutator a b 2) ∧
      IsUnit (a - b) ∧ IsUnit (a + b) ∧
      IsUnit (∑ k ∈ Finset.range 2, (a + b) ^ k) ∧
      IsUnit (higherAnticommutator a b 3) ∧
      IsUnit (higherLeftCommutator a b 3) ∧
      IsUnit (higherRightCommutator a b 3) := by
  let a : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 0
  let b : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ (1 / 2 : ℚ)
  have hne : a * b ≠ b * a := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [a, b, Matrix.mul_apply] at h01
  have ha : IsIdempotentElem a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply]
  have hb : IsIdempotentElem b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [b, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]; norm_num)
  have hL : IsUnit (higherLeftCommutator a b 2) := by
    let invL : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)
    refine matrix2_isUnit_of_mul (B := invL) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invL, higherLeftCommutator_two, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero,
          ↓reduceIte]; norm_num)
  have hanti : IsUnit (higherAnticommutator a b 2) :=
    isUnit_higherAnticommutator_two_of_isUnit_higherLeftCommutator ha hb hL
  have hR : IsUnit (higherRightCommutator a b 2) :=
    (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mp hL
  have ha2 : IsNPotent a 2 := (isNPotent_two_iff_isIdempotentElem a).mpr ha
  have hb2 : IsNPotent b 2 := (isNPotent_two_iff_isIdempotentElem b).mpr hb
  have hsub : IsUnit (a - b) := by
    let invSub : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else -1
    refine matrix2_isUnit_of_mul (B := invSub) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invSub, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
         norm_num)
  have hadd : IsUnit (a + b) :=
    ((isUnit_sub_and_higherAnticommutator_iff (by omega) ha2 hb2).mp ⟨hsub, hanti⟩).1
  have hsum : IsUnit (∑ k ∈ Finset.range 2, (a + b) ^ k) := by
    let invSum : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 3 / 7 else -1 / 7) else (if j = 0 then -1 / 7 else 5 / 7)
    refine matrix2_isUnit_of_mul (B := invSum) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_zero, pow_one, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
         norm_num)
  have hanti3 : IsUnit (higherAnticommutator a b 3) :=
    (idempotent_higherAnticommutator_isUnit_iff (by omega) ha hb hanti (Or.inl hL)).mpr hsum
  have hcomm3 : IsUnit (higherLeftCommutator a b 3) ∧ IsUnit (higherRightCommutator a b 3) :=
    (idempotent_higherCommutators_isUnit_iff (by omega) ha hb hanti (Or.inl hL)).mpr hsum
  exact ⟨a, b, hne, ha, hb, hanti, hL, hR, hsub, hadd, hsum, hanti3, hcomm3.1, hcomm3.2⟩

/-- Noncommutative rational `2 × 2` matrix tripotent witness (`a = [[1, 0], [0, -1]]`,
`b = [[0, 1], [1, 0]]`) showing joint non-vacuity of power periodicity (`n = 3`), the degree-3
invertibility equivalence, and the degree-3 to degree-5 invertibility correspondence. -/
theorem matrix2_tripotent_nonvacuity_witness :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ,
      a * b ≠ b * a ∧
      IsNPotent a 3 ∧ IsNPotent b 3 ∧
      ¬ IsIdempotentElem a ∧ ¬ IsIdempotentElem b ∧
      Set.InjOn (fun k : ℕ ↦ a ^ k) (Set.Icc 1 (3 - 1)) ∧
      Set.InjOn (fun k : ℕ ↦ b ^ k) (Set.Icc 1 (3 - 1)) ∧
      IsNPotent a 5 ∧ IsNPotent b 5 ∧
      IsUnit (a - b) ∧ IsUnit (a + b) ∧
      IsUnit (higherAnticommutator a b 3) ∧
      IsUnit (higherLeftCommutator a b 3) ∧
      IsUnit (higherRightCommutator a b 3) ∧
      IsUnit (∑ k ∈ Finset.range 4, (a + b) ^ k) ∧
      IsUnit (higherAnticommutator a b 5) ∧
      IsUnit (higherLeftCommutator a b 5) ∧
      IsUnit (higherRightCommutator a b 5) := by
  let a : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)
  let b : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)
  have hne : a * b ≠ b * a := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [a, b, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte] at h01
    norm_num at h01
  have ha2_eq : a ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [a, pow_two, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num)
  have hb2_eq : b ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [b, pow_two, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num)
  have ha3 : IsNPotent a 3 := by
    rw [isNPotent_iff, pow_succ, ha2_eq, one_mul]
  have hb3 : IsNPotent b 3 := by
    rw [isNPotent_iff, pow_succ, hb2_eq, one_mul]
  have hna : ¬ IsIdempotentElem a := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [a, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte] at h11
    norm_num at h11
  have hnb : ¬ IsIdempotentElem b := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [b, Matrix.mul_apply] at h00
  have hinj_a : Set.InjOn (fun k : ℕ ↦ a ^ k) (Set.Icc 1 (3 - 1)) := by
    intro i hi j hj hij
    have hi' : i = 1 ∨ i = 2 := by simp only [Set.mem_Icc] at hi; omega
    have hj' : j = 1 ∨ j = 2 := by simp only [Set.mem_Icc] at hj; omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exfalso
      have h11 := congr_fun (congr_fun hij 1) 1
      simp only [a, pow_one, ha2_eq, Matrix.one_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] at h11
      norm_num at h11
    · exfalso
      have h11 := congr_fun (congr_fun hij 1) 1
      simp only [a, pow_one, ha2_eq, Matrix.one_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] at h11
      norm_num at h11
    · rfl
  have hinj_b : Set.InjOn (fun k : ℕ ↦ b ^ k) (Set.Icc 1 (3 - 1)) := by
    intro i hi j hj hij
    have hi' : i = 1 ∨ i = 2 := by simp only [Set.mem_Icc] at hi; omega
    have hj' : j = 1 ∨ j = 2 := by simp only [Set.mem_Icc] at hj; omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exfalso
      have h00 := congr_fun (congr_fun hij 0) 0
      simp [b, pow_one, hb2_eq] at h00
    · exfalso
      have h00 := congr_fun (congr_fun hij 0) 0
      simp [b, pow_one, hb2_eq] at h00
    · rfl
  have ha5 : IsNPotent a 5 := by
    rw [isNPotent_iff]
    exact (pow_eq_self_iff_modEq (by omega) (by omega) ha3 hinj_a).mpr (by decide)
  have hb5 : IsNPotent b 5 := by
    rw [isNPotent_iff]
    exact (pow_eq_self_iff_modEq (by omega) (by omega) hb3 hinj_b).mpr (by decide)
  have hadd : IsUnit (a + b) := by
    let invAdd : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 then (1 / 2 : ℚ) else (if j = 0 then 1 / 2 else -1 / 2)
    refine matrix2_isUnit_of_mul (B := invAdd) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invAdd, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
         norm_num)
  have hsub : IsUnit (a - b) := by
    let invSub : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else -1 / 2) else -1 / 2
    refine matrix2_isUnit_of_mul (B := invSub) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invSub, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
         norm_num)
  have hab2_eq : (a + b) ^ 2 = (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [a, b, pow_two, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, one_ne_zero,
        ↓reduceIte]; norm_num)
  have hab3_eq : (a + b) ^ 3 = (2 : ℚ) • (a + b) := by
    rw [pow_succ, hab2_eq, smul_mul_assoc, one_mul]
  have hanti3 : IsUnit (higherAnticommutator a b 3) := by
    rw [higherAnticommutator_eq_of_isNPotent (by omega) ha3 hb3, show 3 - 1 = 2 by rfl, hab2_eq,
      two_smul, add_sub_cancel_right, mul_one]
    exact hadd
  have hcomm3 : IsUnit (higherLeftCommutator a b 3) ∧ IsUnit (higherRightCommutator a b 3) :=
    ((isUnit_sub_and_higherAnticommutator_iff (by omega) ha3 hb3).mp ⟨hsub, hanti3⟩).2
  have hsum4_eq : (∑ k ∈ Finset.range 4, (a + b) ^ k) =
      (3 : ℚ) • ((1 : Matrix (Fin 2) (Fin 2) ℚ) + (a + b)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, hab2_eq, hab3_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    noncomm_ring
  have hsum4 : IsUnit (∑ k ∈ Finset.range 4, (a + b) ^ k) := by
    rw [hsum4_eq]
    let invSum : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else 1 / 3) else (if j = 0 then 1 / 3 else -2 / 3)
    refine matrix2_isUnit_of_mul (B := invSum) ?_ ?_ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [a, b, invSum, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
          one_ne_zero, ↓reduceIte]; norm_num)
  have hanti5 : IsUnit (higherAnticommutator a b 5) :=
    (higherAnticommutator_isUnit_higher_iff (by omega) (by omega) ha3 hb3
      ⟨hanti3, hcomm3.1, hcomm3.2⟩ ha5 hb5).mpr hsum4
  have hcomm5 : IsUnit (higherLeftCommutator a b 5) ∧ IsUnit (higherRightCommutator a b 5) :=
    (higherCommutators_isUnit_higher_iff (by omega) ha3 hb3
      ⟨hanti3, hcomm3.1, hcomm3.2⟩ ha5 hb5).mpr hsum4
  exact ⟨a, b, hne, ha3, hb3, hna, hnb, hinj_a, hinj_b, ha5, hb5,
    hsub, hadd, hanti3, hcomm3.1, hcomm3.2, hsum4, hanti5, hcomm5.1, hcomm5.2⟩

end Papers.arxiv_2607_08139
