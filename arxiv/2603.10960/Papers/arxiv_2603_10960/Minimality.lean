module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Hariri, Michael Hinczewski, Jing Ma,
   Vipin Chaudhary, "Ranking Reasoning LLMs under Test-Time Scaling", arXiv:2603.10960 (v1),
   https://arxiv.org/abs/2603.10960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10960.Defs
public import PaperLib.Statistics.Estimation.PairedComparison.BradleyTerry
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FinCases

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Minimality of the Eight-Question Counterexample (`M ≥ 8`)

This module formalizes the minimality proposition from Appendix A (`Minimality of the
eight-question construction`) of `arXiv:2603.10960v1` (*Ranking Reasoning LLMs under Test-Time
Scaling*) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Question-permutation classes and dataset count (`6434`)**:
   For `N = 1` and `L = 3`, equivalence classes of `ResponseTensor 3 M 1` modulo question
   permutations correspond bijectively via `questionPermQuotientEquivComp` to outcome-pattern
   count vectors `c : (Fin 3 → Bool) → ℕ` summing to `M`, whose cardinality is
   `Nat.multichoose 8 M = (M + 7).choose 7`, yielding
   `∑ M ∈ Finset.Icc 1 7, Nat.multichoose 8 M = 6434` (`sum_choose_seven_Icc`).
2. **Algebraic proof of minimality (`M ≥ 8`)**:
   Whenever `L = 3`, `N = 1`, `M ≤ 7`, and `meanAccuracy R` is strict (injective on `Fin 3`), any
   positive solution `π` to `bradleyTerryFOC (winCountReal R)` (hence any positive Bradley–Terry
   MLE) induces the exact same strict order as `meanAccuracy R` (`kendallTauB = 1`). When
   `winDigraph (winCountReal R)` is also strongly connected, the unique anchor-normalized positive
   BT-ML maximizer exists and strictly agrees with `meanAccuracy R`. Thus any strict disagreement
   forces `8 ≤ M`.

Instead of brute-force enumeration over all `6434` datasets, the order-agreement proof combines
model sorting, bit-flip plus order-reversal symmetry, and an exact cubic-to-quadratic reduction of
the Zermelo–Ford detailed-balance equations via `W₂₀ ≤ W₂₁ + W₁₀` and `W₀₁ + W₁₂ + W₂₀ ≤ M ≤ 7`.

## Main declarations

- Outcome-pattern classes & counts: `questionPattern`, `patternCount`, `questionPermRel`,
  `questionPermSetoid`, `questionPermQuotientEquivComp`, `nat_card_comp_eq_multichoose`,
  `nat_card_questionPermQuotient`, `card_questionPermQuotient_fin3`, `sum_multichoose_eight_Icc`,
  `sum_choose_seven_Icc`, `sum_nat_card_questionPermQuotient_Icc`.
- Order agreement (`M ≤ 7`) & minimality (`8 ≤ M`): `meanAccuracy_lt_iff_btFOC_lt`,
  `meanAccuracy_le_iff_btFOC_le`, `kendallTauB_meanAccuracy_btFOC_eq_one`,
  `meanAccuracy_lt_iff_btMLE_lt`, `existsUnique_btMLE_agree_of_le_seven`,
  `eight_le_of_btFOC_disagree`, `eight_le_of_btMLE_disagree`,
  `eight_le_of_stronglyConnected_btMLE_disagree`, `eight_le_of_kendallTauB_lt_one`.
-/

public section

open PaperLib

namespace Papers.arxiv_2603_10960

open scoped BigOperators

/-! ### Outcome-pattern count vectors, question-permutation quotient, and count `6434` -/

/-- Binary outcome pattern `l ↦ R l m 0` for question `m` when `N = 1`. -/
def questionPattern {L M : ℕ} (R : ResponseTensor L M 1) (m : Fin M) : Fin L → Bool :=
  fun l ↦ R l m 0

theorem questionPattern_def {L M : ℕ} (R : ResponseTensor L M 1) :
    questionPattern R = fun m l ↦ R l m 0 := by rfl

@[simp]
theorem questionPattern_apply {L M : ℕ} (R : ResponseTensor L M 1) (m : Fin M) (l : Fin L) :
    questionPattern R m l = R l m 0 := by rfl

/-- Number of questions `m : Fin M` producing binary outcome pattern `x : Fin L → Bool`. -/
def patternCount {L M : ℕ} (R : ResponseTensor L M 1) (x : Fin L → Bool) : ℕ :=
  ∑ m : Fin M, if questionPattern R m = x then 1 else 0

theorem patternCount_def {L M : ℕ} (R : ResponseTensor L M 1) :
    patternCount R = fun x ↦ ∑ m : Fin M, if questionPattern R m = x then 1 else 0 := by rfl

@[simp]
theorem patternCount_apply {L M : ℕ} (R : ResponseTensor L M 1) (x : Fin L → Bool) :
    patternCount R x = ∑ m : Fin M, if questionPattern R m = x then 1 else 0 := by rfl

/-- Outcome-pattern counts sum to the total number of questions `M`. -/
theorem sum_patternCount {L M : ℕ} (R : ResponseTensor L M 1) :
    ∑ x : Fin L → Bool, patternCount R x = M := by
  simp only [patternCount_apply]
  rw [Finset.sum_comm]
  simp

/-- Two `N = 1` response tensors are equivalent up to question permutation when one is obtained
from the other by permuting the question index `Fin M`. -/
def questionPermRel {L M : ℕ} (R₁ R₂ : ResponseTensor L M 1) : Prop :=
  ∃ σ : Equiv.Perm (Fin M), ∀ l m n, R₁ l (σ m) n = R₂ l m n

theorem questionPermRel_def {L M : ℕ} (R₁ R₂ : ResponseTensor L M 1) :
    questionPermRel R₁ R₂ = ∃ σ : Equiv.Perm (Fin M), ∀ l m n, R₁ l (σ m) n = R₂ l m n := by
  rfl

/-- Setoid of `N = 1` response tensors modulo question permutations. -/
def questionPermSetoid (L M : ℕ) : Setoid (ResponseTensor L M 1) where
  r := questionPermRel
  iseqv :=
    { refl := fun _ ↦ ⟨Equiv.refl (Fin M), fun _ _ _ ↦ rfl⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, fun l m n ↦ by simpa using (hσ l (σ.symm m) n).symm⟩
      trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂.trans σ₁, fun l m n ↦ (h₁ l (σ₂ m) n).trans (h₂ l m n)⟩ }

theorem questionPermSetoid_r {L M : ℕ} (R₁ R₂ : ResponseTensor L M 1) :
    (questionPermSetoid L M).r R₁ R₂ ↔ questionPermRel R₁ R₂ :=
  Iff.rfl

/-- Two `N = 1` response tensors agree up to question permutation if and only if they have the
same outcome-pattern count vector. -/
theorem questionPermRel_iff_patternCount_eq {L M : ℕ} (R₁ R₂ : ResponseTensor L M 1) :
    questionPermRel R₁ R₂ ↔ patternCount R₁ = patternCount R₂ := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    ext x
    simp only [patternCount_apply]
    have hpat : ∀ m : Fin M, questionPattern R₁ (σ m) = questionPattern R₂ m := fun m ↦ by
      ext l; exact hσ l m 0
    calc
      (∑ m : Fin M, if questionPattern R₁ m = x then 1 else 0)
        = ∑ m : Fin M, if questionPattern R₁ (σ m) = x then 1 else 0 :=
            (Equiv.sum_comp σ fun m ↦ if questionPattern R₁ m = x then 1 else 0).symm
      _ = ∑ m : Fin M, if questionPattern R₂ m = x then 1 else 0 :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hpat m]
  · intro heq
    have hcard : ∀ x : Fin L → Bool,
        Fintype.card {m : Fin M // questionPattern R₁ m = x} =
          Fintype.card {m : Fin M // questionPattern R₂ m = x} := fun x ↦ by
      simp only [Fintype.card_subtype, Finset.card_filter, ← patternCount_apply, heq]
    let e := fun x ↦ Fintype.equivOfCardEq (hcard x)
    let τ : Fin M ≃ Fin M := (Equiv.sigmaFiberEquiv (questionPattern R₁)).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (questionPattern R₂)))
    refine ⟨τ.symm, fun l m n ↦ ?_⟩
    have hn : n = 0 := Fin.eq_zero n
    subst hn
    have hpat : questionPattern R₂ (τ (τ.symm m)) l = questionPattern R₁ (τ.symm m) l :=
      congrFun (e (questionPattern R₁ (τ.symm m)) ⟨τ.symm m, rfl⟩).2 l
    simpa [questionPattern] using hpat.symm

private noncomputable def tensorOfComp {L M : ℕ}
    (c : {c : (Fin L → Bool) → ℕ // ∑ x : Fin L → Bool, c x = M}) :
    ResponseTensor L M 1 := by
  classical
  have hcard : Fintype.card (Σ x : Fin L → Bool, Fin (c.1 x)) = M := by
    rw [Fintype.card_sigma]; simpa using c.2
  exact fun l m _ ↦ ((Fintype.equivFinOfCardEq hcard).symm m).1 l

private theorem patternCount_tensorOfComp {L M : ℕ}
    (c : {c : (Fin L → Bool) → ℕ // ∑ x : Fin L → Bool, c x = M}) :
    patternCount (tensorOfComp c) = c.1 := by
  classical
  dsimp only [tensorOfComp]
  set hcard : Fintype.card (Σ x : Fin L → Bool, Fin (c.1 x)) = M := by
    rw [Fintype.card_sigma]; simpa using c.2
  let e := (Fintype.equivFinOfCardEq hcard).symm
  ext x
  have hpat : ∀ m : Fin M, questionPattern (fun l m _ ↦ (e m).1 l) m = (e m).1 := fun _ ↦ rfl
  calc
    patternCount (fun l m _ ↦ (e m).1 l) x
      = ∑ m : Fin M, if (e m).1 = x then 1 else 0 := by simp only [patternCount_apply, hpat]
    _ = ∑ p : (Σ y : Fin L → Bool, Fin (c.1 y)), if p.1 = x then 1 else 0 :=
          Equiv.sum_comp e fun p : (Σ y : Fin L → Bool, Fin (c.1 y)) ↦
            if p.1 = x then 1 else 0
    _ = ∑ y : Fin L → Bool, if y = x then c.1 y else 0 := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = c.1 x := by simp

/-- Explicit bijection between question-permutation classes of `ResponseTensor L M 1` and
outcome-pattern count vectors `c : (Fin L → Bool) → ℕ` summing to `M`. -/
noncomputable def questionPermQuotientEquivComp (L M : ℕ) :
    Quotient (questionPermSetoid L M) ≃
      {c : (Fin L → Bool) → ℕ // ∑ x : Fin L → Bool, c x = M} where
  toFun := Quotient.lift (fun R ↦ ⟨patternCount R, sum_patternCount R⟩) fun _ _ h ↦ by
    ext x; exact congrFun ((questionPermRel_iff_patternCount_eq _ _).mp h) x
  invFun c := Quotient.mk (questionPermSetoid L M) (tensorOfComp c)
  left_inv q := Quotient.inductionOn q fun R ↦ Quotient.sound <| by
    change questionPermRel (tensorOfComp ⟨patternCount R, sum_patternCount R⟩) R
    rw [questionPermRel_iff_patternCount_eq]
    exact patternCount_tensorOfComp ⟨patternCount R, sum_patternCount R⟩
  right_inv c := by ext x; exact congrFun (patternCount_tensorOfComp c) x

/-- Number of outcome-pattern count vectors `c : (Fin L → Bool) → ℕ` summing to `M` equals
`Nat.multichoose (2 ^ L) M`. -/
theorem nat_card_comp_eq_multichoose (L M : ℕ) :
    Nat.card {c : (Fin L → Bool) → ℕ // ∑ x : Fin L → Bool, c x = M} =
      Nat.multichoose (2 ^ L) M := by
  classical
  have hsym :
      Nat.card {c : (Fin L → Bool) → ℕ // ∑ x : Fin L → Bool, c x = M} =
        Nat.card (Sym (Fin L → Bool) M) :=
    (Nat.card_congr (Sym.equivNatSumOfFintype (α := Fin L → Bool) (n := M))).symm
  rw [hsym, Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Number of question-permutation classes of `ResponseTensor L M 1` equals
`Nat.multichoose (2 ^ L) M`. -/
theorem nat_card_questionPermQuotient (L M : ℕ) :
    Nat.card (Quotient (questionPermSetoid L M)) = Nat.multichoose (2 ^ L) M := by
  rw [Nat.card_congr (questionPermQuotientEquivComp L M), nat_card_comp_eq_multichoose]

private theorem multichoose_eight_eq_choose_seven (M : ℕ) :
    Nat.multichoose 8 M = (M + 7).choose 7 := by
  rw [Nat.multichoose_eq, show 8 + M - 1 = M + 7 by omega, Nat.choose_symm_add]

/-- Finite cardinality of question-permutation classes of `ResponseTensor 3 M 1` equals
`(M + 7).choose 7`. -/
theorem card_questionPermQuotient_fin3 (M : ℕ) [Fintype (Quotient (questionPermSetoid 3 M))] :
    Fintype.card (Quotient (questionPermSetoid 3 M)) = (M + 7).choose 7 := by
  rw [← Nat.card_eq_fintype_card, nat_card_questionPermQuotient 3 M,
    show 2 ^ 3 = 8 by norm_num, multichoose_eight_eq_choose_seven]

/-- Exact total count of `M ≤ 7` datasets (`1 ≤ M ≤ 7`) up to question permutation: `6434`. -/
theorem sum_multichoose_eight_Icc :
    ∑ M ∈ Finset.Icc 1 7, Nat.multichoose 8 M = 6434 := by
  have hsum : (∑ M ∈ Finset.Icc 1 7, Nat.multichoose 8 M) =
      ∑ M ∈ Finset.Icc 1 7, (M + 7).choose 7 :=
    Finset.sum_congr rfl fun M _ ↦ multichoose_eight_eq_choose_seven M
  rw [hsum]
  decide

/-- Binomial-coefficient form of the `M ≤ 7` dataset count: `∑ M ∈ Icc 1 7, (M + 7).choose 7 =
6434`. -/
theorem sum_choose_seven_Icc :
    ∑ M ∈ Finset.Icc 1 7, (M + 7).choose 7 = 6434 := by
  decide

/-- Total number of `N = 1`, `L = 3` datasets with `1 ≤ M ≤ 7` up to question permutation equals
`6434`. -/
theorem sum_nat_card_questionPermQuotient_Icc :
    ∑ M ∈ Finset.Icc 1 7, Nat.card (Quotient (questionPermSetoid 3 M)) = 6434 := by
  have hterm : ∀ M : ℕ, Nat.card (Quotient (questionPermSetoid 3 M)) = Nat.multichoose 8 M :=
    fun M ↦ by rw [nat_card_questionPermQuotient 3 M]; norm_num
  simp_rw [hterm]
  exact sum_multichoose_eight_Icc

/-! ### Structural identities for pairwise wins and `N = 1` solve counts -/

private theorem solveCount_fin_one {L M : ℕ} (R : ResponseTensor L M 1) (l : Fin L) (m : Fin M) :
    solveCount R l m = if R l m 0 then 1 else 0 := by
  rw [solveCount_apply, Fin.sum_univ_one]

private theorem meanAccuracy_eq_div_M {L M : ℕ} (R : ResponseTensor L M 1) (l : Fin L) :
    meanAccuracy R l = (totalSolveCount R l : ℝ) / (M : ℝ) := by
  simp only [meanAccuracy_apply, solveRate_apply, Nat.cast_one, div_one, totalSolveCount_apply,
    ← Nat.cast_sum]

private theorem totalSolveCount_injective_of_meanAccuracy_injective {L M : ℕ}
    (R : ResponseTensor L M 1) (hstrict : Function.Injective (meanAccuracy R)) :
    Function.Injective (totalSolveCount R) := fun _ _ hij ↦
  hstrict (by rw [meanAccuracy_eq_div_M, meanAccuracy_eq_div_M, hij])

private theorem pos_M_of_meanAccuracy_injective {L M : ℕ} [Nontrivial (Fin L)]
    (R : ResponseTensor L M 1) (hstrict : Function.Injective (meanAccuracy R)) : 0 < M := by
  by_contra h0
  have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
  subst hM0
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin L)
  exact hij (hstrict (by simp [meanAccuracy_apply]))

private theorem meanAccuracy_lt_iff_totalSolveCount_lt {L M : ℕ} (hM : 0 < M)
    (R : ResponseTensor L M 1) (i j : Fin L) :
    meanAccuracy R i < meanAccuracy R j ↔ totalSolveCount R i < totalSolveCount R j := by
  rw [meanAccuracy_eq_div_M, meanAccuracy_eq_div_M,
    div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hM), Nat.cast_lt]

private theorem winCount_self {L M N : ℕ} (R : ResponseTensor L M N) (k : Fin L) :
    winCount R k k = 0 := by
  simp [winCount_apply]

private theorem winCount_sub_winCount_eq {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    (winCount R i j : ℤ) - (winCount R j i : ℤ) =
      (totalSolveCount R i : ℤ) - (totalSolveCount R j : ℤ) := by
  simp only [winCount_apply, totalSolveCount_apply, solveCount_apply]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by cases R i m n <;> cases R j m n <;> rfl

private theorem winCount_triangle {L M N : ℕ} (R : ResponseTensor L M N) (i j k : Fin L) :
    winCount R i k ≤ winCount R i j + winCount R j k := by
  simp only [winCount_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  cases R i m n <;> cases R j m n <;> cases R k m n <;> decide

private theorem winCount_cycle_le {M : ℕ} (R : ResponseTensor 3 M 1) :
    winCount R 0 1 + winCount R 1 2 + winCount R 2 0 ≤ M := by
  simp only [winCount_apply, Fin.sum_univ_one, ← Finset.sum_add_distrib]
  calc
    ∑ m : Fin M,
        ((if R 0 m 0 = true ∧ R 1 m 0 = false then 1 else 0) +
          (if R 1 m 0 = true ∧ R 2 m 0 = false then 1 else 0) +
          (if R 2 m 0 = true ∧ R 0 m 0 = false then 1 else 0))
      ≤ ∑ _m : Fin M, 1 := Finset.sum_le_sum fun m _ ↦ by
          cases R 0 m 0 <;> cases R 1 m 0 <;> cases R 2 m 0 <;> decide
    _ = M := by simp

private theorem winCountReal_nonneg {L M N : ℕ} (R : ResponseTensor L M N) (i j : Fin L) :
    0 ≤ winCountReal R i j := by
  rw [winCountReal_apply]; exact Nat.cast_nonneg _

/-! ### Algebraic proof that BT-ML agrees with ordered solve counts for `M ≤ 7` -/

private theorem int_quad_contradiction {w01 w10 w12 w21 w20 w02 d01 d12 : ℤ}
    (hw10 : 0 ≤ w10) (hw20 : 0 ≤ w20) (hd01 : 1 ≤ d01) (hd12 : 1 ≤ d12)
    (h01 : w01 = w10 + d01) (h12 : w12 = w21 + d12) (h02 : w02 = w20 + d01 + d12)
    (htri : w20 ≤ w21 + w10) (hsum : w01 + w12 + w20 ≤ 7)
    (hineq : (2 * w10 + d12) * (2 * w02 + d12) ≤ (2 * w01 - d12) * (2 * w20 - d12)) :
    False := by
  have hid :
      (2 * w10 + d12) * (2 * w02 + d12) - (2 * w01 - d12) * (2 * w20 - d12) =
        4 * w10 * (d01 + 2 * d12) + 4 * (d12 - d01) * w20 + 4 * d01 * d12 + 2 * d12 ^ 2 := by
    rw [h01, h02]; ring
  have hdiff_le :
      4 * w10 * (d01 + 2 * d12) + 4 * (d12 - d01) * w20 + 4 * d01 * d12 + 2 * d12 ^ 2 ≤ 0 := by
    linarith
  by_cases hcmp : d01 ≤ d12
  · have : 0 ≤ 4 * w10 * (d01 + 2 * d12) := by nlinarith
    have : 0 ≤ 4 * (d12 - d01) * w20 := by nlinarith
    have : 0 < 4 * d01 * d12 + 2 * d12 ^ 2 := by nlinarith
    linarith
  · have hlt : d12 < d01 := lt_of_not_ge hcmp
    have h2w20 : 2 * w20 ≤ 7 - d01 - d12 := by linarith
    have hmul : 4 * (d01 - d12) * w20 ≤ 2 * (d01 - d12) * (7 - d01 - d12) := by
      have := Int.mul_le_mul_of_nonneg_left h2w20 (by omega : 0 ≤ 2 * (d01 - d12))
      linarith
    have hw10_term : 0 ≤ 4 * w10 * (d01 + 2 * d12) := by nlinarith
    have hquad_pos : 0 < d01 ^ 2 + (2 * d12 - 7) * d01 + 7 * d12 := by
      by_cases hd1 : d12 = 1
      · subst hd1
        have hstep : 0 ≤ (d01 - 2) * (d01 - 3) := by
          rcases (by omega : d01 ≤ 2 ∨ 3 ≤ d01) with hle | hge <;> nlinarith
        linarith
      · have hd2 : 2 ≤ d12 := by omega
        have : 0 ≤ (d12 - 2) * (2 * d01 + 7) := by nlinarith
        nlinarith
    linarith

private theorem btFOC_fin3_ordered_two_lt_one {M : ℕ} (hM : M ≤ 7)
    (R : ResponseTensor 3 M 1)
    (hS01 : totalSolveCount R 1 < totalSolveCount R 0)
    (hS12 : totalSolveCount R 2 < totalSolveCount R 1)
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π) :
    π 2 < π 1 := by
  have hπ_pos : ∀ i, 0 < π i := ((ProbabilityTheory.bradleyTerryFOC_def _ _).mp hfoc).1
  by_contra hle_pi
  have hpi12 : π 1 ≤ π 2 := le_of_not_gt hle_pi
  let π' : Fin 3 → ℝ := (π 2)⁻¹ • π
  have hfoc' : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π' :=
    (ProbabilityTheory.bradleyTerryFOC_smul_pos (winCountReal R) π (inv_pos.mpr (hπ_pos 2))).mpr
      hfoc
  have hπ'_pos : ∀ i, 0 < π' i := ((ProbabilityTheory.bradleyTerryFOC_def _ _).mp hfoc').1
  have hbal := (ProbabilityTheory.bradleyTerryFOC_iff_balance (winCountReal R) π').mp hfoc'
  let a : ℝ := π' 0
  let b : ℝ := π' 1
  have ha : 0 < a := hπ'_pos 0
  have hb : 0 < b := hπ'_pos 1
  have hc2 : π' 2 = 1 := by simp [π', (hπ_pos 2).ne']
  have hb_le : b ≤ 1 := by
    change (π 2)⁻¹ * π 1 ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_one (hπ_pos 2)).mpr hpi12
  let w01 : ℤ := (winCount R 0 1 : ℤ)
  let w10 : ℤ := (winCount R 1 0 : ℤ)
  let w12 : ℤ := (winCount R 1 2 : ℤ)
  let w21 : ℤ := (winCount R 2 1 : ℤ)
  let w20 : ℤ := (winCount R 2 0 : ℤ)
  let w02 : ℤ := (winCount R 0 2 : ℤ)
  let d01 : ℤ := (totalSolveCount R 0 : ℤ) - (totalSolveCount R 1 : ℤ)
  let d12 : ℤ := (totalSolveCount R 1 : ℤ) - (totalSolveCount R 2 : ℤ)
  have hd01 : 1 ≤ d01 := by dsimp only [d01]; omega
  have hd12 : 1 ≤ d12 := by dsimp only [d12]; omega
  have hw01_eq : w01 = w10 + d01 := by
    have := winCount_sub_winCount_eq R 0 1; dsimp only [w01, w10, d01]; linarith
  have hw12_eq : w12 = w21 + d12 := by
    have := winCount_sub_winCount_eq R 1 2; dsimp only [w12, w21, d12]; linarith
  have hw02_eq : w02 = w20 + d01 + d12 := by
    have := winCount_sub_winCount_eq R 0 2; dsimp only [w02, w20, d01, d12]; linarith
  have hsum : w01 + w12 + w20 ≤ 7 := by
    dsimp only [w01, w12, w20]; exact_mod_cast (winCount_cycle_le R).trans hM
  have hbal1 := hbal.2 1
  have hbal2 := hbal.2 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hbal1 hbal2
  simp only [winCountReal_apply, winCount_self, Nat.cast_zero, zero_mul, add_zero] at hbal1 hbal2
  change (w10 : ℝ) * (a / (b + a)) + (w12 : ℝ) * (π' 2 / (b + π' 2)) =
      (w01 : ℝ) * (b / (b + a)) + (w21 : ℝ) * (b / (b + π' 2)) at hbal1
  change (w20 : ℝ) * (a / (π' 2 + a)) + (w21 : ℝ) * (b / (π' 2 + b)) =
      (w02 : ℝ) * (π' 2 / (π' 2 + a)) + (w12 : ℝ) * (π' 2 / (π' 2 + b)) at hbal2
  rw [hc2] at hbal1 hbal2
  let u : ℝ := ((w12 : ℝ) - (w21 : ℝ) * b) / (1 + b)
  have h1b_pos : 0 < 1 + b := by linarith
  have h1a_pos : 0 < 1 + a := by linarith
  have hab_pos : 0 < a + b := by linarith
  have hu_eq2 : ((w20 : ℝ) * a - (w02 : ℝ)) / (1 + a) = u := by
    have h2 : (w20 : ℝ) * (a / (1 + a)) - (w02 : ℝ) * (1 / (1 + a)) =
        (w12 : ℝ) * (1 / (1 + b)) - (w21 : ℝ) * (b / (1 + b)) := by linarith
    dsimp only [u]; field_simp at h2 ⊢; linarith
  have hu_eq1 : ((w01 : ℝ) * b - (w10 : ℝ) * a) / (a + b) = u := by
    rw [add_comm b a, add_comm b 1] at hbal1
    have h1 : (w01 : ℝ) * (b / (a + b)) - (w10 : ℝ) * (a / (a + b)) =
        (w12 : ℝ) * (1 / (1 + b)) - (w21 : ℝ) * (b / (1 + b)) := by linarith
    dsimp only [u]; field_simp at h1 ⊢; linarith
  have heq_a : ((w20 : ℝ) - u) * a = (w02 : ℝ) + u := by
    have := (div_eq_iff h1a_pos.ne').mp hu_eq2; linarith
  have heq_b : ((w01 : ℝ) - u) * b = ((w10 : ℝ) + u) * a := by
    have := (div_eq_iff hab_pos.ne').mp hu_eq1; linarith
  have heq_c : ((w21 : ℝ) + u) * b = (w12 : ℝ) - u := by
    have : u * (1 + b) = (w12 : ℝ) - (w21 : ℝ) * b := (eq_div_iff h1b_pos.ne').mp rfl
    linarith
  have hw10_nn : (0 : ℝ) ≤ (w10 : ℝ) := Int.cast_nonneg (Int.natCast_nonneg _)
  have hw21_nn : (0 : ℝ) ≤ (w21 : ℝ) := Int.cast_nonneg (Int.natCast_nonneg _)
  have hw02_nn : (0 : ℝ) ≤ (w02 : ℝ) := Int.cast_nonneg (Int.natCast_nonneg _)
  have hd12_pos : (0 : ℝ) < (d12 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < d12)
  have hu_ge : (d12 : ℝ) / 2 ≤ u := by
    have hw12R : (w12 : ℝ) = (w21 : ℝ) + (d12 : ℝ) := by exact_mod_cast hw12_eq
    have hwb : (w21 : ℝ) * b ≤ (w21 : ℝ) * 1 := mul_le_mul_of_nonneg_left hb_le hw21_nn
    calc
      (d12 : ℝ) / 2 ≤ (d12 : ℝ) / (1 + b) :=
        div_le_div_of_nonneg_left hd12_pos.le h1b_pos (by linarith)
      _ ≤ ((w12 : ℝ) - (w21 : ℝ) * b) / (1 + b) :=
        div_le_div_of_nonneg_right (by linarith) h1b_pos.le
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hd12_pos two_pos) hu_ge
  have h20_u : 0 < (w20 : ℝ) - u :=
    pos_of_mul_pos_left (by linarith : 0 < ((w20 : ℝ) - u) * a) ha.le
  have h01_u : 0 < (w01 : ℝ) - u :=
    pos_of_mul_pos_left (by rw [heq_b]; exact mul_pos (by linarith) ha) hb.le
  have h12_u : 0 < (w12 : ℝ) - u := by rw [← heq_c]; exact mul_pos (by linarith) hb
  have hcubic :
      ((w01 : ℝ) - u) * ((w12 : ℝ) - u) * ((w20 : ℝ) - u) =
        ((w10 : ℝ) + u) * ((w21 : ℝ) + u) * ((w02 : ℝ) + u) := by
    apply mul_right_cancel₀ (mul_pos ha hb).ne'
    calc
      ((w01 : ℝ) - u) * ((w12 : ℝ) - u) * ((w20 : ℝ) - u) * (a * b)
        = (((w01 : ℝ) - u) * b) * ((w12 : ℝ) - u) * (((w20 : ℝ) - u) * a) := by ring
      _ = (((w10 : ℝ) + u) * a) * (((w21 : ℝ) + u) * b) * ((w02 : ℝ) + u) := by
          rw [heq_a, heq_b, heq_c]
      _ = ((w10 : ℝ) + u) * ((w21 : ℝ) + u) * ((w02 : ℝ) + u) * (a * b) := by ring
  have hlhs_le :
      ((w01 : ℝ) - u) * ((w12 : ℝ) - u) * ((w20 : ℝ) - u) ≤
        ((w01 : ℝ) - (d12 : ℝ) / 2) * ((w12 : ℝ) - (d12 : ℝ) / 2) *
          ((w20 : ℝ) - (d12 : ℝ) / 2) := by
    have h12_le :
        ((w01 : ℝ) - u) * ((w12 : ℝ) - u) ≤
          ((w01 : ℝ) - (d12 : ℝ) / 2) * ((w12 : ℝ) - (d12 : ℝ) / 2) :=
      mul_le_mul (by linarith) (by linarith) h12_u.le (by linarith)
    exact mul_le_mul h12_le (by linarith) h20_u.le (le_trans (mul_nonneg h01_u.le h12_u.le) h12_le)
  have hrhs_ge :
      ((w10 : ℝ) + (d12 : ℝ) / 2) * ((w21 : ℝ) + (d12 : ℝ) / 2) * ((w02 : ℝ) + (d12 : ℝ) / 2) ≤
        ((w10 : ℝ) + u) * ((w21 : ℝ) + u) * ((w02 : ℝ) + u) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
      (by linarith) (by positivity) (by positivity)
  have h8_le :
      (2 * (w10 : ℝ) + (d12 : ℝ)) * (2 * (w21 : ℝ) + (d12 : ℝ)) * (2 * (w02 : ℝ) + (d12 : ℝ)) ≤
        (2 * (w01 : ℝ) - (d12 : ℝ)) * (2 * (w12 : ℝ) - (d12 : ℝ)) *
          (2 * (w20 : ℝ) - (d12 : ℝ)) := by
    linarith [hcubic, hlhs_le, hrhs_ge]
  have h8Z :
      (2 * w10 + d12) * (2 * w21 + d12) * (2 * w02 + d12) ≤
        (2 * w01 - d12) * (2 * w12 - d12) * (2 * w20 - d12) := by exact_mod_cast h8_le
  rw [show (2 * w12 - d12 : ℤ) = w12 + w21 by omega,
    show (2 * w21 + d12 : ℤ) = w12 + w21 by omega] at h8Z
  have hquadZ : (2 * w10 + d12) * (2 * w02 + d12) ≤ (2 * w01 - d12) * (2 * w20 - d12) :=
    le_of_mul_le_mul_left (by linarith :
      (w12 + w21) * ((2 * w10 + d12) * (2 * w02 + d12)) ≤
        (w12 + w21) * ((2 * w01 - d12) * (2 * w20 - d12))) (by omega : (0 : ℤ) < w12 + w21)
  have htri : w20 ≤ w21 + w10 := by
    dsimp only [w20, w21, w10]; exact_mod_cast winCount_triangle R 2 1 0
  exact int_quad_contradiction (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    hd01 hd12 hw01_eq hw12_eq hw02_eq htri hsum hquadZ

private theorem btFOC_fin3_ordered_one_lt_zero {M : ℕ} (hM : M ≤ 7)
    (R : ResponseTensor 3 M 1)
    (hS01 : totalSolveCount R 1 < totalSolveCount R 0)
    (hS12 : totalSolveCount R 2 < totalSolveCount R 1)
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π) :
    π 1 < π 0 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let R' : ResponseTensor 3 M 1 := fun l m n ↦ !(R (τ l) m n)
  let π' : Fin 3 → ℝ := fun l ↦ (π (τ l))⁻¹
  have hsolve' : ∀ l m, solveCount R' l m = 1 - solveCount R (τ l) m := fun l m ↦ by
    rw [solveCount_fin_one, solveCount_fin_one]
    dsimp only [R']
    rcases Bool.dichotomy (R (τ l) m 0) with h | h <;> simp [h]
  have htot' : ∀ l, totalSolveCount R' l = M - totalSolveCount R (τ l) := fun l ↦ by
    simp only [totalSolveCount_apply, hsolve']
    have hle : ∀ m : Fin M, solveCount R (τ l) m ≤ 1 := fun m ↦ solveCount_le R (τ l) m
    have hsum_le : (∑ m : Fin M, solveCount R (τ l) m) ≤ M := by
      calc
        ∑ m : Fin M, solveCount R (τ l) m ≤ ∑ _m : Fin M, 1 := Finset.sum_le_sum fun m _ ↦ hle m
        _ = M := by simp
    zify [hle, hsum_le]
    simp [Finset.sum_sub_distrib]
  have hle_M : ∀ l, totalSolveCount R l ≤ M := fun l ↦ by
    rw [totalSolveCount_apply]
    calc
      ∑ m : Fin M, solveCount R l m ≤ ∑ _m : Fin M, 1 :=
        Finset.sum_le_sum fun m _ ↦ solveCount_le R l m
      _ = M := by simp
  have hτ0 : τ 0 = 2 := by decide
  have hτ1 : τ 1 = 1 := by decide
  have hτ2 : τ 2 = 0 := by decide
  have hS01' : totalSolveCount R' 1 < totalSolveCount R' 0 := by
    rw [htot' 1, htot' 0, hτ1, hτ0]; have := hle_M 2; have := hle_M 1; omega
  have hS12' : totalSolveCount R' 2 < totalSolveCount R' 1 := by
    rw [htot' 2, htot' 1, hτ2, hτ1]; have := hle_M 0; have := hle_M 1; omega
  have hwin' : ∀ i j : Fin 3, winCountReal R' i j = winCountReal R (τ j) (τ i) := fun i j ↦ by
    simp only [winCountReal_apply, winCount_apply, Nat.cast_inj]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [R']
    rcases Bool.dichotomy (R (τ i) m n) with h₁ | h₁ <;>
      rcases Bool.dichotomy (R (τ j) m n) with h₂ | h₂ <;> simp [h₁, h₂]
  have hπ_pos : ∀ i, 0 < π i := ((ProbabilityTheory.bradleyTerryFOC_def _ _).mp hfoc).1
  have hbal := (ProbabilityTheory.bradleyTerryFOC_iff_balance (winCountReal R) π).mp hfoc
  have hfoc' : ProbabilityTheory.bradleyTerryFOC (winCountReal R') π' := by
    rw [ProbabilityTheory.bradleyTerryFOC_iff_balance]
    refine ⟨fun i ↦ inv_pos.mpr (hπ_pos (τ i)), fun k ↦ ?_⟩
    have hinv_ratio : ∀ i j : Fin 3,
        π' j / (π' k + π' j) = π (τ k) / (π (τ k) + π (τ j)) ∧
          π' k / (π' k + π' j) = π (τ j) / (π (τ k) + π (τ j)) := fun i j ↦ by
      dsimp only [π']
      have hk_ne : π (τ k) ≠ 0 := (hπ_pos (τ k)).ne'
      have hj_ne : π (τ j) ≠ 0 := (hπ_pos (τ j)).ne'
      have hsum_ne : π (τ k) + π (τ j) ≠ 0 := (add_pos (hπ_pos (τ k)) (hπ_pos (τ j))).ne'
      have hsum_ne' : π (τ j) + π (τ k) ≠ 0 := (add_pos (hπ_pos (τ j)) (hπ_pos (τ k))).ne'
      constructor <;> · field_simp; rw [add_comm (π (τ j)) (π (τ k))]
    have hterm1 :
        ∑ j : Fin 3, winCountReal R' k j * (π' j / (π' k + π' j)) =
          ∑ j : Fin 3, winCountReal R (τ j) (τ k) * (π (τ k) / (π (τ k) + π (τ j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hwin' k j, (hinv_ratio k j).1]
    have hterm2 :
        ∑ j : Fin 3, winCountReal R' j k * (π' k / (π' k + π' j)) =
          ∑ j : Fin 3, winCountReal R (τ k) (τ j) * (π (τ j) / (π (τ k) + π (τ j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hwin' j k, (hinv_ratio k j).2]
    rw [hterm1, hterm2,
      Equiv.sum_comp τ (fun j ↦ winCountReal R j (τ k) * (π (τ k) / (π (τ k) + π j))),
      Equiv.sum_comp τ (fun j ↦ winCountReal R (τ k) j * (π j / (π (τ k) + π j)))]
    exact (hbal.2 (τ k)).symm
  have hlt' : π' 2 < π' 1 := btFOC_fin3_ordered_two_lt_one hM R' hS01' hS12' hfoc'
  change (π (τ 2))⁻¹ < (π (τ 1))⁻¹ at hlt'
  rw [hτ2, hτ1] at hlt'
  exact (inv_lt_inv₀ (hπ_pos 0) (hπ_pos 1)).mp hlt'

private theorem exists_perm_strict_desc (f : Fin 3 → ℕ) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) < f (σ 1) ∧ f (σ 1) < f (σ 0) := by
  have h01 : f 0 ≠ f 1 := fun h ↦ by cases hf h
  have ⟨σ₁, hσ₁⟩ : ∃ σ₁ : Equiv.Perm (Fin 3), f (σ₁ 1) < f (σ₁ 0) := by
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · exact ⟨Equiv.swap 0 1, by simpa using hlt⟩
    · exact ⟨1, by simpa using hgt⟩
  have hg02 : f (σ₁ 0) ≠ f (σ₁ 2) := fun h ↦ by have := σ₁.injective (hf h); omega
  have hg12 : f (σ₁ 1) ≠ f (σ₁ 2) := fun h ↦ by have := σ₁.injective (hf h); omega
  rcases lt_or_gt_of_ne hg12 with h12 | h21
  · rcases lt_or_gt_of_ne hg02 with h02 | h20
    · refine ⟨((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)).trans σ₁, ?_, ?_⟩
      · dsimp [Equiv.trans_apply]
        rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide,
          show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
        exact hσ₁
      · dsimp [Equiv.trans_apply]
        rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
          show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
        exact h02
    · refine ⟨(Equiv.swap (1 : Fin 3) 2).trans σ₁, ?_, ?_⟩
      · dsimp [Equiv.trans_apply]
        rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
        exact h12
      · dsimp [Equiv.trans_apply]
        rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
        exact h20
  · exact ⟨σ₁, h21, hσ₁⟩

private theorem totalSolveCount_comp_perm {L M N : ℕ} (R : ResponseTensor L M N)
    (σ : Equiv.Perm (Fin L)) (l : Fin L) :
    totalSolveCount (fun i m n ↦ R (σ i) m n) l = totalSolveCount R (σ l) := by
  simp [totalSolveCount_apply, solveCount_apply]

private theorem winCountReal_comp_perm {L M N : ℕ} (R : ResponseTensor L M N)
    (σ : Equiv.Perm (Fin L)) :
    winCountReal (fun i m n ↦ R (σ i) m n) = fun i j ↦ winCountReal R (σ i) (σ j) := by
  ext i j; simp [winCountReal_apply, winCount_apply]

private theorem bradleyTerryFOC_comp_perm {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    (π : ι → ℝ) (σ : Equiv.Perm ι) :
    ProbabilityTheory.bradleyTerryFOC (fun i j ↦ W (σ i) (σ j)) (π ∘ σ) ↔
      ProbabilityTheory.bradleyTerryFOC W π := by
  rw [ProbabilityTheory.bradleyTerryFOC_def, ProbabilityTheory.bradleyTerryFOC_def]
  refine and_congr (Equiv.forall_congr σ fun _ ↦ Iff.rfl) ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (σ.symm k)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hk
    rwa [Equiv.sum_comp σ (fun j ↦ W k j),
      Equiv.sum_comp σ (fun j ↦ (W k j + W j k) * (π k / (π k + π j)))] at hk
  · have hk := h (σ k)
    rwa [← Equiv.sum_comp σ (fun j ↦ W (σ k) j),
      ← Equiv.sum_comp σ (fun j ↦ (W (σ k) j + W j (σ k)) * (π (σ k) / (π (σ k) + π j)))]
      at hk

/-! ### Main order-agreement and `M ≥ 8` minimality theorems -/

/-- For `L = 3`, `N = 1`, and `M ≤ 7`, if `meanAccuracy R` is strict (all three average scores
distinct), then any positive solution `π` to `ProbabilityTheory.bradleyTerryFOC (winCountReal R)`
induces the exact same strict ranking as `meanAccuracy R`. -/
theorem meanAccuracy_lt_iff_btFOC_lt {M : ℕ} (hM : M ≤ 7) (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π) :
    ∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j := by
  have hM_pos : 0 < M := pos_M_of_meanAccuracy_injective R hstrict
  have hS_inj : Function.Injective (totalSolveCount R) :=
    totalSolveCount_injective_of_meanAccuracy_injective R hstrict
  obtain ⟨σ, h21, h10⟩ := exists_perm_strict_desc (totalSolveCount R) hS_inj
  let Rσ : ResponseTensor 3 M 1 := fun l m n ↦ R (σ l) m n
  let πσ : Fin 3 → ℝ := π ∘ σ
  have hS01 : totalSolveCount Rσ 1 < totalSolveCount Rσ 0 := by
    change totalSolveCount (fun l m n ↦ R (σ l) m n) 1 <
      totalSolveCount (fun l m n ↦ R (σ l) m n) 0
    rwa [totalSolveCount_comp_perm, totalSolveCount_comp_perm]
  have hS12 : totalSolveCount Rσ 2 < totalSolveCount Rσ 1 := by
    change totalSolveCount (fun l m n ↦ R (σ l) m n) 2 <
      totalSolveCount (fun l m n ↦ R (σ l) m n) 1
    rwa [totalSolveCount_comp_perm, totalSolveCount_comp_perm]
  have hfocσ : ProbabilityTheory.bradleyTerryFOC (winCountReal Rσ) πσ := by
    change ProbabilityTheory.bradleyTerryFOC (winCountReal (fun l m n ↦ R (σ l) m n)) (π ∘ σ)
    rw [winCountReal_comp_perm]
    exact (bradleyTerryFOC_comp_perm (winCountReal R) π σ).mpr hfoc
  have hπ21 : πσ 2 < πσ 1 := btFOC_fin3_ordered_two_lt_one hM Rσ hS01 hS12 hfocσ
  have hπ10 : πσ 1 < πσ 0 := btFOC_fin3_ordered_one_lt_zero hM Rσ hS01 hS12 hfocσ
  have hordσ : ∀ i j : Fin 3, totalSolveCount Rσ i < totalSolveCount Rσ j ↔ πσ i < πσ j := by
    intro i j
    have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
      constructor <;> intro h <;> linarith
  intro i j
  rw [meanAccuracy_lt_iff_totalSolveCount_lt hM_pos]
  have hS_eq :
      (totalSolveCount R i < totalSolveCount R j) ↔
        (totalSolveCount Rσ (σ.symm i) < totalSolveCount Rσ (σ.symm j)) := by
    dsimp only [Rσ]
    rw [totalSolveCount_comp_perm, totalSolveCount_comp_perm, σ.apply_symm_apply,
      σ.apply_symm_apply]
  have hπ_eq : (π i < π j) ↔ (πσ (σ.symm i) < πσ (σ.symm j)) := by dsimp only [πσ]; simp
  rw [hS_eq, hπ_eq]
  exact hordσ (σ.symm i) (σ.symm j)

/-- Weak-order agreement between `meanAccuracy R` and any positive Bradley–Terry FOC solution `π`
when `L = 3`, `N = 1`, `M ≤ 7`, and `meanAccuracy R` is strict. -/
theorem meanAccuracy_le_iff_btFOC_le {M : ℕ} (hM : M ≤ 7) (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π) :
    ∀ i j : Fin 3, meanAccuracy R i ≤ meanAccuracy R j ↔ π i ≤ π j := by
  have hlt := meanAccuracy_lt_iff_btFOC_lt hM R hstrict hfoc
  intro i j
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact le_rfl
    · exact ((hlt i j).mp (lt_of_le_of_ne hle (fun h ↦ hij (hstrict h)))).le
  · by_contra hgt
    exact ((hlt j i).mp (lt_of_not_ge hgt)).not_ge hle

/-- Under strict `meanAccuracy R` at `L = 3, N = 1, M ≤ 7`, any positive Bradley–Terry FOC
solution `π` achieves `ProbabilityTheory.kendallTauB (meanAccuracy R) π = 1`. -/
theorem kendallTauB_meanAccuracy_btFOC_eq_one {M : ℕ} (hM : M ≤ 7) (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π) :
    ProbabilityTheory.kendallTauB (meanAccuracy R) π = 1 := by
  have hlt := meanAccuracy_lt_iff_btFOC_lt hM R hstrict hfoc
  have hle := meanAccuracy_le_iff_btFOC_le hM R hstrict hfoc
  have hne_mean : meanAccuracy R 0 ≠ meanAccuracy R 1 := fun h ↦ by
    have : (0 : Fin 3) = 1 := hstrict h; omega
  have hne_pi : π 0 ≠ π 1 := fun h ↦ by
    rcases lt_or_gt_of_ne hne_mean with hlt01 | hlt10
    · exact ((hlt 0 1).mp hlt01).ne h
    · exact ((hlt 1 0).mp hlt10).ne h.symm
  have hx : 0 < ProbabilityTheory.kendallPairNonTies (meanAccuracy R) :=
    (ProbabilityTheory.kendallPairNonTies_pos_iff _).mpr ⟨0, 1, hne_mean⟩
  have hy : 0 < ProbabilityTheory.kendallPairNonTies π :=
    (ProbabilityTheory.kendallPairNonTies_pos_iff _).mpr ⟨0, 1, hne_pi⟩
  exact (ProbabilityTheory.kendallTauB_eq_one_iff hx hy).mpr hle

/-- Agreement between `meanAccuracy R` and any positive Bradley–Terry MLE maximizer `π` when
`L = 3`, `N = 1`, `M ≤ 7`, and `meanAccuracy R` is strict. -/
theorem meanAccuracy_lt_iff_btMLE_lt {M : ℕ} (hM : M ≤ 7) (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal R))
      {p | ∀ i, 0 < p i} π) :
    (∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j) ∧
      ProbabilityTheory.kendallTauB (meanAccuracy R) π = 1 := by
  have hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π :=
    (ProbabilityTheory.isMaxOn_pos_bradleyTerryLogLik_iff_foc
      (winCountReal_nonneg R) hπ_pos).mp hmax
  exact ⟨meanAccuracy_lt_iff_btFOC_lt hM R hstrict hfoc,
    kendallTauB_meanAccuracy_btFOC_eq_one hM R hstrict hfoc⟩

/-- Under strict `meanAccuracy R` and strong connectivity of `winDigraph (winCountReal R)` at
`L = 3, N = 1, M ≤ 7`, the unique anchor-normalized positive Bradley–Terry MLE exists and induces
the exact same strict ranking as `meanAccuracy R` (`kendallTauB = 1`). -/
theorem existsUnique_btMLE_agree_of_le_seven {M : ℕ} (hM : M ≤ 7) (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    (hsc : (ProbabilityTheory.winDigraph (winCountReal R)).IsStronglyConnected) :
    ∃! π : Fin 3 → ℝ,
      (∀ i, 0 < π i) ∧ π 0 = 1 ∧
        IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π ∧
        (∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j) ∧
        ProbabilityTheory.kendallTauB (meanAccuracy R) π = 1 := by
  obtain ⟨πStar, ⟨hpos, hanc, hmax⟩, huniq⟩ :=
    ProbabilityTheory.existsUnique_bradleyTerry_maximizer_at_anchor (winCountReal_nonneg R) hsc 0
  obtain ⟨hord, htau⟩ := meanAccuracy_lt_iff_btMLE_lt hM R hstrict hpos hmax
  refine ⟨πStar, ⟨hpos, hanc, hmax, hord, htau⟩, fun π ⟨hp, ha, hm, _, _⟩ ↦ huniq π ⟨hp, ha, hm⟩⟩

/-- Minimality (`8 ≤ M`): if `R : ResponseTensor 3 M 1` has strict `meanAccuracy R` and a positive
Bradley–Terry FOC solution `π` strictly disagrees with `meanAccuracy R`, then `8 ≤ M`. -/
theorem eight_le_of_btFOC_disagree {M : ℕ} (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hfoc : ProbabilityTheory.bradleyTerryFOC (winCountReal R) π)
    (hdis : ¬ (∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j)) :
    8 ≤ M := by
  by_contra hlt
  exact hdis (meanAccuracy_lt_iff_btFOC_lt (by omega) R hstrict hfoc)

/-- Minimality (`8 ≤ M`): under `L = 3`, `N = 1`, and strict `meanAccuracy R`, if a positive
Bradley–Terry MLE `π` strictly disagrees with `meanAccuracy R`, then `8 ≤ M`. -/
theorem eight_le_of_btMLE_disagree {M : ℕ} (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal R))
      {p | ∀ i, 0 < p i} π)
    (hdis : ¬ (∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j)) :
    8 ≤ M := by
  by_contra hlt
  exact hdis (meanAccuracy_lt_iff_btMLE_lt (by omega) R hstrict hπ_pos hmax).1

/-- Minimality (`8 ≤ M`): under `L = 3`, `N = 1`, strict `meanAccuracy R`, and strong
connectivity of `winDigraph (winCountReal R)`, if no anchor-normalized positive Bradley–Terry MLE
strictly agrees with `meanAccuracy R`, then `8 ≤ M`. -/
theorem eight_le_of_stronglyConnected_btMLE_disagree {M : ℕ} (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    (hsc : (ProbabilityTheory.winDigraph (winCountReal R)).IsStronglyConnected)
    (hdis : ¬ ∃ π : Fin 3 → ℝ,
      (∀ i, 0 < π i) ∧ π 0 = 1 ∧
        IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π ∧
        (∀ i j : Fin 3, meanAccuracy R i < meanAccuracy R j ↔ π i < π j)) :
    8 ≤ M := by
  by_contra hlt
  obtain ⟨π, ⟨hp, ha, hm, hord, _⟩, _⟩ :=
    existsUnique_btMLE_agree_of_le_seven (by omega) R hstrict hsc
  exact hdis ⟨π, hp, ha, hm, hord⟩

/-- Minimality (`8 ≤ M`): under `L = 3`, `N = 1`, and strict `meanAccuracy R`, if
`kendallTauB (meanAccuracy R) π < 1` for a positive Bradley–Terry MLE `π`, then `8 ≤ M`. -/
theorem eight_le_of_kendallTauB_lt_one {M : ℕ} (R : ResponseTensor 3 M 1)
    (hstrict : Function.Injective (meanAccuracy R))
    {π : Fin 3 → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hmax : IsMaxOn (ProbabilityTheory.bradleyTerryLogLik (winCountReal R))
      {p | ∀ i, 0 < p i} π)
    (hlt : ProbabilityTheory.kendallTauB (meanAccuracy R) π < 1) :
    8 ≤ M := by
  by_contra hle
  have h1 := (meanAccuracy_lt_iff_btMLE_lt (by omega) R hstrict hπ_pos hmax).2
  linarith

end Papers.arxiv_2603_10960
