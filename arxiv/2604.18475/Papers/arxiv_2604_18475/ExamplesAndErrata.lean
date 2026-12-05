module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18475.GeneralBound
public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Concrete Cyclic Examples and Source Discrepancies for Prime-Coprime Graphs

This module formalizes the two strict-inequality cyclic examples ($\mathbb{Z}_{900}$ and
$\mathbb{Z}_{1155}$) from Section 3 of Ranjan, Singh, Kumari, and Jamil, *On the Independence
Number of the Prime-Coprime Graph of a Finite Group* (`arXiv:2604.18475`), together with
genuine-carrier counterexamples and sharp repairs for two errata in the compiled source, proved
under standard Lean axioms.

## Main declarations

- `sup_card_semiprimeOrderSet_zmod_900`, `paperOrders900`, `paperIndepSet900`,
  `orderOf_eq_125_zmod_900_empty`, `natCard_paperIndepSet900`, `erratum_zmod_900_literal_set`,
  `repairedOrders900`, `repairedIndepSet900`, `isIndepSet_repairedIndepSet900`,
  `natCard_repairedIndepSet900`, `indepNum_primeCoprimeGraph_zmod_900_ge`,
  `sup_lt_indepNum_primeCoprimeGraph_zmod_900`: general lower bound (`768`), counterexample to the
  literal `125` order-set claim (`676`), and repaired independent set (`225` in place of `125`,
  size `796 > 768`) in `ℤ_{900}`.
- `sup_card_semiprimeOrderSet_zmod_1155`, `exampleOrders1155`, `exampleIndepSet1155`,
  `isIndepSet_exampleIndepSet1155`, `natCard_exampleIndepSet1155`,
  `indepNum_primeCoprimeGraph_zmod_1155_ge`, `sup_lt_indepNum_primeCoprimeGraph_zmod_1155`:
  general lower bound (`900`) and independent set of size `968 > 900` in `ℤ_{1155}`.
- `isEmpty_cycleGraph_four_iso_twoK2`, `induce_four_iso_cycleGraph_four`,
  `isEmpty_induce_four_iso_twoK2`, `erratum_split_proof_case1_zmod30`,
  `erratum_split_proof_case2_zmod12`: proof that `{u, v, x, y}` induces `C_4` rather than
  `2K_2` in both cases of the split-graph proof, instantiated on `ℤ_{30}` and `ℤ_{12}`.

## Source correspondence

- `p2-rr-sns-arxiv-version.tex`:
  - Lines 375–379 (first example, $\mathbb{Z}_{900}$): `sup_card_semiprimeOrderSet_zmod_900`,
    `paperOrders900`, `paperIndepSet900`, `erratum_zmod_900_literal_set`, `repairedOrders900`,
    `repairedIndepSet900`, `isIndepSet_repairedIndepSet900`, `natCard_repairedIndepSet900`,
    `indepNum_primeCoprimeGraph_zmod_900_ge`, `sup_lt_indepNum_primeCoprimeGraph_zmod_900`.
  - Lines 384–388 (second example, $\mathbb{Z}_{1155}$): `sup_card_semiprimeOrderSet_zmod_1155`,
    `exampleOrders1155`, `exampleIndepSet1155`, `isIndepSet_exampleIndepSet1155`,
    `natCard_exampleIndepSet1155`, `indepNum_primeCoprimeGraph_zmod_1155_ge`,
    `sup_lt_indepNum_primeCoprimeGraph_zmod_1155`.
  - Lines 170–171 (proof of `\label{th_complete-split-grph-class}`):
    `isEmpty_cycleGraph_four_iso_twoK2`, `induce_four_iso_cycleGraph_four`,
    `isEmpty_induce_four_iso_twoK2`, `erratum_split_proof_case1_zmod30`,
    `erratum_split_proof_case2_zmod12`.

## Formalization Notes

1. In the $\mathbb{Z}_{900}$ example (lines 375–379), the source lists order `125` instead of
   `225 = 3^2 \cdot 5^2`. Since `125 \nmid 900`, no element of `ℤ_{900}` has order `125`, and the
   literal set has cardinality `676 < 768` rather than `796`. Replacing `125` with `225` gives an
   independent set of cardinality `796 > 768`.
2. In the proof of `\label{th_complete-split-grph-class}` (lines 170–171), the source asserts that
   `{u, v, x, y}` induces `2K_2` when `|u| = |v| = d_1` and `|x| = |y| = d_2` are composite with
   prime gcd. In reality, `(u, v)` and `(x, y)` are non-adjacent while all four cross-pairs are
   adjacent, so `{u, v, x, y}` induces `C_4` (not `2K_2`), witnessed in `ℤ_{30}` and `ℤ_{12}`.
-/

public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Private Helpers for Cyclic Order Counts and Totient Evaluation -/

section Helpers

private lemma natCard_orderOf_mem_zmod {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) :
    Nat.card {g : Multiplicative (ZMod n) | orderOf g ∈ S} =
      ∑ d ∈ S with d ∣ n, Nat.totient d := by
  have : NeZero n := ⟨hn⟩
  let A : Finset (Multiplicative (ZMod n)) := Finset.univ.filter fun g ↦ orderOf g ∈ S
  have hcoe : (A : Set (Multiplicative (ZMod n))) =
      {g : Multiplicative (ZMod n) | orderOf g ∈ S} := by ext g; simp [A]
  rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hsum := IsCyclic.card_filter_orderOf_eq_sum_totient (α := Multiplicative (ZMod n)) (· ∈ S)
  rw [hcard] at hsum
  have hfilt : n.divisors.filter (· ∈ S) = S.filter (· ∣ n) := by
    ext d; simp [Nat.mem_divisors, hn, and_comm]
  simpa [A, hfilt] using hsum

private lemma not_one_and_not_prime_of_mod {m k : ℕ} (hk : 1 < k) (hkm : k < m)
    (hd : m % k = 0) : m ≠ 1 ∧ ¬ m.Prime :=
  ⟨by omega, fun hp ↦ by
    rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega⟩

private lemma isIndepSet_orderOf_mem {G : Type*} [Group G] {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S,
      (2 < Nat.gcd a b ∧ Nat.gcd a b % 2 = 0) ∨ (3 < Nat.gcd a b ∧ Nat.gcd a b % 3 = 0) ∨
      (5 < Nat.gcd a b ∧ Nat.gcd a b % 5 = 0) ∨ (7 < Nat.gcd a b ∧ Nat.gcd a b % 7 = 0)) :
    (Group.primeCoprimeGraph G).IsIndepSet {g : G | orderOf g ∈ S} := by
  intro x hx y hy _ hadj
  rw [Group.primeCoprimeGraph_adj] at hadj
  have h : Nat.gcd (orderOf x) (orderOf y) ≠ 1 ∧ ¬ (Nat.gcd (orderOf x) (orderOf y)).Prime := by
    rcases hS (orderOf x) hx (orderOf y) hy with
      ⟨hgt, hd⟩ | ⟨hgt, hd⟩ | ⟨hgt, hd⟩ | ⟨hgt, hd⟩
    · exact not_one_and_not_prime_of_mod (by decide) hgt hd
    · exact not_one_and_not_prime_of_mod (by decide) hgt hd
    · exact not_one_and_not_prime_of_mod (by decide) hgt hd
    · exact not_one_and_not_prime_of_mod (by decide) hgt hd
  exact hadj.2.elim h.1 h.2

private lemma natCard_le_indepNum_of_isIndepSet {V : Type*} [Finite V] {H : SimpleGraph V}
    {s : Set V} (hs : H.IsIndepSet s) : Nat.card s ≤ H.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F : Finset V := Finset.univ.filter (· ∈ s)
  have hcoe : (F : Set V) = s := by ext v; simp [F]
  rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact (hcoe ▸ hs).card_le_indepNum

private lemma totient_2 : Nat.totient 2 = 1 := by decide
private lemma totient_3 : Nat.totient 3 = 2 := by decide
private lemma totient_4 : Nat.totient 4 = 2 := by decide
private lemma totient_5 : Nat.totient 5 = 4 := by decide
private lemma totient_7 : Nat.totient 7 = 6 := by decide
private lemma totient_9 : Nat.totient 9 = 6 := by decide
private lemma totient_11 : Nat.totient 11 = 10 := by decide
private lemma totient_25 : Nat.totient 25 = 20 := by decide

private lemma totient_mul2 {n a b : ℕ} (hn : n = a * b) (hab : a.Coprime b) :
    n.totient = a.totient * b.totient := by rw [hn, Nat.totient_mul hab]

private lemma totient_mul3 {n a b c : ℕ} (hn : n = a * b * c) (hab : a.Coprime b)
    (hac : a.Coprime c) (hbc : b.Coprime c) :
    n.totient = a.totient * b.totient * c.totient := by
  rw [hn, Nat.totient_mul (hac.mul_left hbc), Nat.totient_mul hab]

private lemma totient_30 : Nat.totient 30 = 8 := by
  rw [totient_mul3 (a := 2) (b := 3) (c := 5) rfl (by decide) (by decide) (by decide),
    totient_2, totient_3, totient_5]
private lemma totient_50 : Nat.totient 50 = 20 := by
  rw [totient_mul2 (a := 2) (b := 25) rfl (by decide), totient_2, totient_25]
private lemma totient_60 : Nat.totient 60 = 16 := by
  rw [totient_mul3 (a := 4) (b := 3) (c := 5) rfl (by decide) (by decide) (by decide),
    totient_4, totient_3, totient_5]
private lemma totient_75 : Nat.totient 75 = 40 := by
  rw [totient_mul2 (a := 3) (b := 25) rfl (by decide), totient_3, totient_25]
private lemma totient_90 : Nat.totient 90 = 24 := by
  rw [totient_mul3 (a := 2) (b := 9) (c := 5) rfl (by decide) (by decide) (by decide),
    totient_2, totient_9, totient_5]
private lemma totient_100 : Nat.totient 100 = 40 := by
  rw [totient_mul2 (a := 4) (b := 25) rfl (by decide), totient_4, totient_25]
private lemma totient_150 : Nat.totient 150 = 40 := by
  rw [totient_mul3 (a := 2) (b := 3) (c := 25) rfl (by decide) (by decide) (by decide),
    totient_2, totient_3, totient_25]
private lemma totient_180 : Nat.totient 180 = 48 := by
  rw [totient_mul3 (a := 4) (b := 9) (c := 5) rfl (by decide) (by decide) (by decide),
    totient_4, totient_9, totient_5]
private lemma totient_225 : Nat.totient 225 = 120 := by
  rw [totient_mul2 (a := 9) (b := 25) rfl (by decide), totient_9, totient_25]
private lemma totient_300 : Nat.totient 300 = 80 := by
  rw [totient_mul3 (a := 4) (b := 3) (c := 25) rfl (by decide) (by decide) (by decide),
    totient_4, totient_3, totient_25]
private lemma totient_450 : Nat.totient 450 = 120 := by
  rw [totient_mul3 (a := 2) (b := 9) (c := 25) rfl (by decide) (by decide) (by decide),
    totient_2, totient_9, totient_25]
private lemma totient_900 : Nat.totient 900 = 240 := by
  rw [totient_mul3 (a := 4) (b := 9) (c := 25) rfl (by decide) (by decide) (by decide),
    totient_4, totient_9, totient_25]
private lemma totient_105 : Nat.totient 105 = 48 := by
  rw [totient_mul3 (a := 3) (b := 5) (c := 7) rfl (by decide) (by decide) (by decide),
    totient_3, totient_5, totient_7]
private lemma totient_165 : Nat.totient 165 = 80 := by
  rw [totient_mul3 (a := 3) (b := 5) (c := 11) rfl (by decide) (by decide) (by decide),
    totient_3, totient_5, totient_11]
private lemma totient_231 : Nat.totient 231 = 120 := by
  rw [totient_mul3 (a := 3) (b := 7) (c := 11) rfl (by decide) (by decide) (by decide),
    totient_3, totient_7, totient_11]
private lemma totient_385 : Nat.totient 385 = 240 := by
  rw [totient_mul3 (a := 5) (b := 7) (c := 11) rfl (by decide) (by decide) (by decide),
    totient_5, totient_7, totient_11]
private lemma totient_1155 : Nat.totient 1155 = 480 := by
  rw [totient_mul2 (a := 105) (b := 11) rfl (by decide), totient_105, totient_11]

private lemma orderOf_ofAdd_zmod {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    orderOf (Multiplicative.ofAdd (a : ZMod n)) = n / n.gcd a := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe a hn]

end Helpers

/-! ### Example `ℤ_{900}`: Lower Bound, Literal-Text Erratum, and Sharp Repair -/

section Example900

private lemma isCanonicalFactorization_900 :
    IsCanonicalFactorization 900 3 ![2, 3, 5] ![2, 2, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro r; fin_cases r <;> decide
  · intro r; fin_cases r <;> decide
  · simp [Fin.prod_univ_three]

/-- For `ℤ_{900}` (`900 = 2^2 * 3^2 * 5^2`), the semiprime-divisor lower bound equals `768`. -/
theorem sup_card_semiprimeOrderSet_zmod_900 :
    (semiprimeDivisors 900).sup
      (fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod 900)) d)) = 768 := by
  rw [sup_card_semiprimeOrderSet_zmod_eq isCanonicalFactorization_900]
  decide

/-- The literal order set `{30, 50, 60, 75, 90, 100, 125, 150, 180, 300, 450, 900}` written in
the source example for `ℤ_{900}` (containing the non-divisor `125` in place of `225`). -/
def paperOrders900 : Finset ℕ := {30, 50, 60, 75, 90, 100, 125, 150, 180, 300, 450, 900}

/-- Definitional expansion of `paperOrders900`. -/
lemma paperOrders900_def :
    paperOrders900 = {30, 50, 60, 75, 90, 100, 125, 150, 180, 300, 450, 900} := by rfl

/-- The subset of `Multiplicative (ZMod 900)` defined by the literal order set `paperOrders900`. -/
def paperIndepSet900 : Set (Multiplicative (ZMod 900)) := {g | orderOf g ∈ paperOrders900}

/-- Definitional expansion of `paperIndepSet900`. -/
lemma paperIndepSet900_def :
    paperIndepSet900 = {g : Multiplicative (ZMod 900) | orderOf g ∈ paperOrders900} := by rfl

/-- Membership characterization for `paperIndepSet900`. -/
@[simp, grind =]
theorem mem_paperIndepSet900_iff {g : Multiplicative (ZMod 900)} :
    g ∈ paperIndepSet900 ↔ orderOf g ∈ paperOrders900 := by rfl

/-- No element of `Multiplicative (ZMod 900)` has order `125`, since `125 ∤ 900`. -/
theorem orderOf_eq_125_zmod_900_empty :
    {g : Multiplicative (ZMod 900) | orderOf g = 125} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_
  have hdvd : orderOf g ∣ Fintype.card (Multiplicative (ZMod 900)) := orderOf_dvd_card
  rw [Fintype.card_multiplicative, ZMod.card, Set.mem_ofPred_eq.mp hg] at hdvd
  exact absurd hdvd (by decide)

/-- The literal order-defined subset `paperIndepSet900` of `ℤ_{900}` has cardinality `676`. -/
theorem natCard_paperIndepSet900 : Nat.card paperIndepSet900 = 676 := by
  rw [paperIndepSet900_def, natCard_orderOf_mem_zmod (by decide)]
  have hfilt : paperOrders900.filter (· ∣ 900) =
      {30, 50, 60, 75, 90, 100, 150, 180, 300, 450, 900} := by decide
  rw [hfilt]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, totient_30, totient_50, totient_60, totient_75, totient_90,
    totient_100, totient_150, totient_180, totient_300, totient_450, totient_900]
  rfl

/-- **Source erratum counterexample (`ℤ_{900}` example)**: `125` does not divide `900`, so
`ℤ_{900}` has no elements of order `125`, and the literal set `paperIndepSet900` has cardinality
`676` (neither `796` nor larger than the lower bound `768`). -/
theorem erratum_zmod_900_literal_set :
    ¬ 125 ∣ 900 ∧
      {g : Multiplicative (ZMod 900) | orderOf g = 125} = ∅ ∧
      Nat.card paperIndepSet900 = 676 ∧
      Nat.card paperIndepSet900 ≠ 796 ∧
      Nat.card paperIndepSet900 < 768 := by
  refine ⟨by decide, orderOf_eq_125_zmod_900_empty, natCard_paperIndepSet900, ?_, ?_⟩ <;>
    rw [natCard_paperIndepSet900] <;> decide

/-- The repaired order set for `ℤ_{900}`, replacing `125` with `225 = 3^2 * 5^2`. -/
def repairedOrders900 : Finset ℕ := {30, 50, 60, 75, 90, 100, 150, 180, 225, 300, 450, 900}

/-- Definitional expansion of `repairedOrders900`. -/
lemma repairedOrders900_def :
    repairedOrders900 = {30, 50, 60, 75, 90, 100, 150, 180, 225, 300, 450, 900} := by rfl

/-- The repaired independent set of `Multiplicative (ZMod 900)` using `repairedOrders900`. -/
def repairedIndepSet900 : Set (Multiplicative (ZMod 900)) := {g | orderOf g ∈ repairedOrders900}

/-- Definitional expansion of `repairedIndepSet900`. -/
lemma repairedIndepSet900_def :
    repairedIndepSet900 = {g : Multiplicative (ZMod 900) | orderOf g ∈ repairedOrders900} := by rfl

/-- Membership characterization for `repairedIndepSet900`. -/
@[simp, grind =]
theorem mem_repairedIndepSet900_iff {g : Multiplicative (ZMod 900)} :
    g ∈ repairedIndepSet900 ↔ orderOf g ∈ repairedOrders900 := by rfl

/-- The repaired set `repairedIndepSet900` is an independent set of `Θ(ℤ_{900})`. -/
theorem isIndepSet_repairedIndepSet900 :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 900))).IsIndepSet repairedIndepSet900 := by
  rw [repairedIndepSet900_def]
  exact isIndepSet_orderOf_mem (by decide)

/-- The repaired independent set `repairedIndepSet900` has cardinality `796`. -/
theorem natCard_repairedIndepSet900 : Nat.card repairedIndepSet900 = 796 := by
  rw [repairedIndepSet900_def, natCard_orderOf_mem_zmod (by decide)]
  have hfilt : repairedOrders900.filter (· ∣ 900) =
      {30, 50, 60, 75, 90, 100, 150, 180, 225, 300, 450, 900} := by decide
  rw [hfilt]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, totient_30, totient_50, totient_60, totient_75, totient_90,
    totient_100, totient_150, totient_180, totient_225, totient_300, totient_450, totient_900]
  rfl

/-- The independence number of `Θ(ℤ_{900})` is at least `796`. -/
theorem indepNum_primeCoprimeGraph_zmod_900_ge :
    796 ≤ (Group.primeCoprimeGraph (Multiplicative (ZMod 900))).indepNum := by
  rw [← natCard_repairedIndepSet900]
  exact natCard_le_indepNum_of_isIndepSet isIndepSet_repairedIndepSet900

/-- For `ℤ_{900}`, the semiprime-divisor lower bound (`768`) is strictly less than
`α(Θ(ℤ_{900}))`. -/
theorem sup_lt_indepNum_primeCoprimeGraph_zmod_900 :
    (semiprimeDivisors 900).sup
      (fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod 900)) d)) <
        (Group.primeCoprimeGraph (Multiplicative (ZMod 900))).indepNum := by
  rw [sup_card_semiprimeOrderSet_zmod_900]
  exact lt_of_lt_of_le (by decide) indepNum_primeCoprimeGraph_zmod_900_ge

end Example900

/-! ### Example `ℤ_{1155}`: Strict Inequality in the Squarefree Case -/

section Example1155

private lemma isCanonicalFactorization_1155 :
    IsCanonicalFactorization 1155 4 ![3, 5, 7, 11] ![1, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro r; fin_cases r <;> decide
  · intro r; fin_cases r <;> decide
  · simp [Fin.prod_univ_four]

/-- For `ℤ_{1155}` (`1155 = 3 * 5 * 7 * 11`), the semiprime-divisor lower bound equals `900`. -/
theorem sup_card_semiprimeOrderSet_zmod_1155 :
    (semiprimeDivisors 1155).sup
      (fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod 1155)) d)) = 900 := by
  rw [sup_card_semiprimeOrderSet_zmod_eq isCanonicalFactorization_1155]
  decide

/-- The order set `{105, 165, 231, 385, 1155}` for the `ℤ_{1155}` example. -/
def exampleOrders1155 : Finset ℕ := {105, 165, 231, 385, 1155}

/-- Definitional expansion of `exampleOrders1155`. -/
lemma exampleOrders1155_def : exampleOrders1155 = {105, 165, 231, 385, 1155} := by rfl

/-- The independent set of `Multiplicative (ZMod 1155)` defined by `exampleOrders1155`. -/
def exampleIndepSet1155 : Set (Multiplicative (ZMod 1155)) := {g | orderOf g ∈ exampleOrders1155}

/-- Definitional expansion of `exampleIndepSet1155`. -/
lemma exampleIndepSet1155_def :
    exampleIndepSet1155 = {g : Multiplicative (ZMod 1155) | orderOf g ∈ exampleOrders1155} := by rfl

/-- Membership characterization for `exampleIndepSet1155`. -/
@[simp, grind =]
theorem mem_exampleIndepSet1155_iff {g : Multiplicative (ZMod 1155)} :
    g ∈ exampleIndepSet1155 ↔ orderOf g ∈ exampleOrders1155 := by rfl

/-- The set `exampleIndepSet1155` is an independent set of `Θ(ℤ_{1155})`. -/
theorem isIndepSet_exampleIndepSet1155 :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 1155))).IsIndepSet exampleIndepSet1155 := by
  rw [exampleIndepSet1155_def]
  exact isIndepSet_orderOf_mem (by decide)

/-- The independent set `exampleIndepSet1155` has cardinality `968`. -/
theorem natCard_exampleIndepSet1155 : Nat.card exampleIndepSet1155 = 968 := by
  rw [exampleIndepSet1155_def, natCard_orderOf_mem_zmod (by decide)]
  have hfilt : exampleOrders1155.filter (· ∣ 1155) = {105, 165, 231, 385, 1155} := by decide
  rw [hfilt]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, totient_105, totient_165, totient_231, totient_385, totient_1155]
  rfl

/-- The independence number of `Θ(ℤ_{1155})` is at least `968`. -/
theorem indepNum_primeCoprimeGraph_zmod_1155_ge :
    968 ≤ (Group.primeCoprimeGraph (Multiplicative (ZMod 1155))).indepNum := by
  rw [← natCard_exampleIndepSet1155]
  exact natCard_le_indepNum_of_isIndepSet isIndepSet_exampleIndepSet1155

/-- For `ℤ_{1155}`, the semiprime-divisor lower bound (`900`) is strictly less than
`α(Θ(ℤ_{1155}))`. -/
theorem sup_lt_indepNum_primeCoprimeGraph_zmod_1155 :
    (semiprimeDivisors 1155).sup
      (fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod 1155)) d)) <
        (Group.primeCoprimeGraph (Multiplicative (ZMod 1155))).indepNum := by
  rw [sup_card_semiprimeOrderSet_zmod_1155]
  exact lt_of_lt_of_le (by decide) indepNum_primeCoprimeGraph_zmod_1155_ge

end Example1155

/-! ### Split-Graph Proof Erratum: Induced `C_4` versus `2K_2` -/

section SplitProofErratum

/-- The `4`-cycle `C_4` is not isomorphic to `2K_2` (`SimpleGraph.twoK2Graph`, i.e.
`(⊤ : SimpleGraph (Fin 2)).sum (⊤ : SimpleGraph (Fin 2))`). -/
theorem isEmpty_cycleGraph_four_iso_twoK2 :
    IsEmpty (SimpleGraph.cycleGraph 4 ≃g SimpleGraph.twoK2Graph) :=
  ⟨fun e ↦ SimpleGraph.isEmpty_cycleGraph_four_embedding_twoK2Graph.false e.toEmbedding⟩

/-- In any group `G`, if `u ≠ v` have equal composite order, `x ≠ y` have equal composite order,
and `gcd(|u|, |x|)` is prime, then `{u, v, x, y}` induces a subgraph of `Θ(G)` isomorphic to
`C_4` (sending `u ↦ 0`, `x ↦ 1`, `v ↦ 2`, `y ↦ 3`). -/
noncomputable def induce_four_iso_cycleGraph_four {G : Type*} [Group G] {u v x y : G}
    (huv : u ≠ v) (hxy : x ≠ y) (hord_uv : orderOf u = orderOf v)
    (hord_xy : orderOf x = orderOf y) (hu_gt : 1 < orderOf u) (hu_np : ¬ (orderOf u).Prime)
    (hx_gt : 1 < orderOf x) (hx_np : ¬ (orderOf x).Prime)
    (hgcd : Nat.Prime (Nat.gcd (orderOf u) (orderOf x))) :
    (Group.primeCoprimeGraph G).induce ({u, v, x, y} : Set G) ≃g SimpleGraph.cycleGraph 4 := by
  classical
  have hord_ne : orderOf u ≠ orderOf x := fun heq ↦ by
    rw [heq, Nat.gcd_self] at hgcd; exact hx_np hgcd
  have hux_ne : u ≠ x := fun h ↦ hord_ne (congrArg orderOf h)
  have huy_ne : u ≠ y := fun h ↦ hord_ne (by rw [h, hord_xy])
  have hvx_ne : v ≠ x := fun h ↦ hord_ne (by rw [hord_uv, h])
  have hvy_ne : v ≠ y := fun h ↦ hord_ne (by rw [hord_uv, h, hord_xy])
  have hnuv : ¬ (Group.primeCoprimeGraph G).Adj u v := fun h ↦ by
    rw [Group.primeCoprimeGraph_adj, ← hord_uv, Nat.gcd_self] at h
    exact h.2.elim hu_gt.ne' hu_np
  have hnxy : ¬ (Group.primeCoprimeGraph G).Adj x y := fun h ↦ by
    rw [Group.primeCoprimeGraph_adj, ← hord_xy, Nat.gcd_self] at h
    exact h.2.elim hx_gt.ne' hx_np
  have hux : (Group.primeCoprimeGraph G).Adj u x :=
    Group.primeCoprimeGraph_adj.mpr ⟨hux_ne, Or.inr hgcd⟩
  have huy : (Group.primeCoprimeGraph G).Adj u y :=
    Group.primeCoprimeGraph_adj.mpr ⟨huy_ne, Or.inr (hord_xy ▸ hgcd)⟩
  have hvx : (Group.primeCoprimeGraph G).Adj v x :=
    Group.primeCoprimeGraph_adj.mpr ⟨hvx_ne, Or.inr (hord_uv ▸ hgcd)⟩
  have hvy : (Group.primeCoprimeGraph G).Adj v y :=
    Group.primeCoprimeGraph_adj.mpr ⟨hvy_ne, Or.inr (hord_uv ▸ hord_xy ▸ hgcd)⟩
  let S : Set G := {u, v, x, y}
  let toVert : Fin 4 → S := fun
    | 0 => ⟨u, by simp [S]⟩
    | 1 => ⟨x, by simp [S]⟩
    | 2 => ⟨v, by simp [S]⟩
    | 3 => ⟨y, by simp [S]⟩
  let ofVert : S → Fin 4 := fun z ↦
    if z.1 = u then 0 else if z.1 = x then 1 else if z.1 = v then 2 else 3
  have e0 : SimpleGraph.cycleGraph 4 ≃g (Group.primeCoprimeGraph G).induce S :=
    { toFun := toVert
      invFun := ofVert
      left_inv := fun i ↦ by
        fin_cases i <;> simp [toVert, ofVert, huv.symm, hux_ne.symm, huy_ne.symm,
          hvx_ne, hvy_ne.symm, hxy.symm]
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [toVert, ofVert, huv.symm, hux_ne.symm, huy_ne.symm,
            hvx_ne, hvy_ne.symm, hxy.symm]
      map_rel_iff' := fun {i j} ↦ by
        have h10 := hux.symm; have h21 := hvx.symm; have h32 := hvy.symm; have h03 := huy.symm
        have hnvu : ¬ (Group.primeCoprimeGraph G).Adj v u := fun h ↦ hnuv h.symm
        have hnyx : ¬ (Group.primeCoprimeGraph G).Adj y x := fun h ↦ hnxy h.symm
        fin_cases i <;> fin_cases j <;> simp only [SimpleGraph.induce_adj, toVert] <;>
          first
          | exact ⟨fun h ↦ ((Group.primeCoprimeGraph G).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          | exact ⟨fun _ ↦ by decide, fun _ ↦ ‹_›⟩
          | exact ⟨fun h ↦ absurd h ‹_›, fun h ↦ absurd h (by decide)⟩ }
  exact e0.symm

/-- Under the hypotheses of `induce_four_iso_cycleGraph_four`, the induced subgraph on
`{u, v, x, y}` is never isomorphic to `2K_2`. -/
theorem isEmpty_induce_four_iso_twoK2 {G : Type*} [Group G] {u v x y : G}
    (huv : u ≠ v) (hxy : x ≠ y) (hord_uv : orderOf u = orderOf v)
    (hord_xy : orderOf x = orderOf y) (hu_gt : 1 < orderOf u) (hu_np : ¬ (orderOf u).Prime)
    (hx_gt : 1 < orderOf x) (hx_np : ¬ (orderOf x).Prime)
    (hgcd : Nat.Prime (Nat.gcd (orderOf u) (orderOf x))) :
    IsEmpty ((Group.primeCoprimeGraph G).induce ({u, v, x, y} : Set G) ≃g
      SimpleGraph.twoK2Graph) :=
  ⟨fun e ↦ isEmpty_cycleGraph_four_iso_twoK2.false
    ((induce_four_iso_cycleGraph_four huv hxy hord_uv hord_xy hu_gt hu_np hx_gt hx_np
      hgcd).symm.trans e)⟩

private lemma erratum_split_proof_zmod {n a b c d d₁ d₂ : ℕ} (hn : n ≠ 0)
    (ha : n / n.gcd a = d₁) (hb : n / n.gcd b = d₁)
    (hc : n / n.gcd c = d₂) (hd : n / n.gcd d = d₂)
    (hab : (a : ZMod n) ≠ (b : ZMod n)) (hcd : (c : ZMod n) ≠ (d : ZMod n))
    (hd1_gt : 1 < d₁) (hd1_np : ¬ d₁.Prime) (hd2_gt : 1 < d₂) (hd2_np : ¬ d₂.Prime)
    (hgcd : Nat.Prime (Nat.gcd d₁ d₂)) :
    orderOf (Multiplicative.ofAdd (a : ZMod n)) = d₁ ∧
      orderOf (Multiplicative.ofAdd (b : ZMod n)) = d₁ ∧
      orderOf (Multiplicative.ofAdd (c : ZMod n)) = d₂ ∧
      orderOf (Multiplicative.ofAdd (d : ZMod n)) = d₂ ∧
      Multiplicative.ofAdd (a : ZMod n) ≠ Multiplicative.ofAdd (b : ZMod n) ∧
      Multiplicative.ofAdd (c : ZMod n) ≠ Multiplicative.ofAdd (d : ZMod n) ∧
      Nonempty ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).induce
        ({Multiplicative.ofAdd (a : ZMod n), Multiplicative.ofAdd (b : ZMod n),
          Multiplicative.ofAdd (c : ZMod n), Multiplicative.ofAdd (d : ZMod n)} :
            Set (Multiplicative (ZMod n))) ≃g SimpleGraph.cycleGraph 4) ∧
      IsEmpty ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).induce
        ({Multiplicative.ofAdd (a : ZMod n), Multiplicative.ofAdd (b : ZMod n),
          Multiplicative.ofAdd (c : ZMod n), Multiplicative.ofAdd (d : ZMod n)} :
            Set (Multiplicative (ZMod n))) ≃g SimpleGraph.twoK2Graph) := by
  have hu : orderOf (Multiplicative.ofAdd (a : ZMod n)) = d₁ := (orderOf_ofAdd_zmod hn a).trans ha
  have hv : orderOf (Multiplicative.ofAdd (b : ZMod n)) = d₁ := (orderOf_ofAdd_zmod hn b).trans hb
  have hx : orderOf (Multiplicative.ofAdd (c : ZMod n)) = d₂ := (orderOf_ofAdd_zmod hn c).trans hc
  have hy : orderOf (Multiplicative.ofAdd (d : ZMod n)) = d₂ := (orderOf_ofAdd_zmod hn d).trans hd
  have huv : Multiplicative.ofAdd (a : ZMod n) ≠ Multiplicative.ofAdd (b : ZMod n) :=
    fun h ↦ hab (congrArg Multiplicative.toAdd h)
  have hxy : Multiplicative.ofAdd (c : ZMod n) ≠ Multiplicative.ofAdd (d : ZMod n) :=
    fun h ↦ hcd (congrArg Multiplicative.toAdd h)
  exact ⟨hu, hv, hx, hy, huv, hxy,
    ⟨induce_four_iso_cycleGraph_four huv hxy (hu.trans hv.symm) (hx.trans hy.symm)
      (hu ▸ hd1_gt) (hu ▸ hd1_np) (hx ▸ hd2_gt) (hx ▸ hd2_np) (hu ▸ hx ▸ hgcd)⟩,
    isEmpty_induce_four_iso_twoK2 huv hxy (hu.trans hv.symm) (hx.trans hy.symm)
      (hu ▸ hd1_gt) (hu ▸ hd1_np) (hx ▸ hd2_gt) (hx ▸ hd2_np) (hu ▸ hx ▸ hgcd)⟩

/-- **Source erratum counterexample (split-graph proof, Case 1)**: in `ℤ_{30}` (`30 = 2 * 3 * 5`,
`ω(30) = 3`), the elements `u = 5, v = 25` (order `6 = 2 * 3`) and `x = 3, y = 27` (order
`10 = 2 * 5`) induce `C_4`, not `2K_2`, in `Θ(ℤ_{30})`. -/
theorem erratum_split_proof_case1_zmod30 :
    orderOf (Multiplicative.ofAdd (5 : ZMod 30)) = 6 ∧
      orderOf (Multiplicative.ofAdd (25 : ZMod 30)) = 6 ∧
      orderOf (Multiplicative.ofAdd (3 : ZMod 30)) = 10 ∧
      orderOf (Multiplicative.ofAdd (27 : ZMod 30)) = 10 ∧
      Multiplicative.ofAdd (5 : ZMod 30) ≠ Multiplicative.ofAdd (25 : ZMod 30) ∧
      Multiplicative.ofAdd (3 : ZMod 30) ≠ Multiplicative.ofAdd (27 : ZMod 30) ∧
      Nonempty ((Group.primeCoprimeGraph (Multiplicative (ZMod 30))).induce
        ({Multiplicative.ofAdd (5 : ZMod 30), Multiplicative.ofAdd (25 : ZMod 30),
          Multiplicative.ofAdd (3 : ZMod 30), Multiplicative.ofAdd (27 : ZMod 30)} :
            Set (Multiplicative (ZMod 30))) ≃g SimpleGraph.cycleGraph 4) ∧
      IsEmpty ((Group.primeCoprimeGraph (Multiplicative (ZMod 30))).induce
        ({Multiplicative.ofAdd (5 : ZMod 30), Multiplicative.ofAdd (25 : ZMod 30),
          Multiplicative.ofAdd (3 : ZMod 30), Multiplicative.ofAdd (27 : ZMod 30)} :
            Set (Multiplicative (ZMod 30))) ≃g SimpleGraph.twoK2Graph) :=
  erratum_split_proof_zmod (n := 30) (a := 5) (b := 25) (c := 3) (d := 27) (d₁ := 6) (d₂ := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Source erratum counterexample (split-graph proof, Case 2)**: in `ℤ_{12}` (`12 = 2^2 * 3`,
`ω(12) = 2` with `a = 2`), the elements `u = 3, v = 9` (order `4 = 2^2`) and `x = 2, y = 10`
(order `6 = 2 * 3`) induce `C_4`, not `2K_2`, in `Θ(ℤ_{12})`. -/
theorem erratum_split_proof_case2_zmod12 :
    orderOf (Multiplicative.ofAdd (3 : ZMod 12)) = 4 ∧
      orderOf (Multiplicative.ofAdd (9 : ZMod 12)) = 4 ∧
      orderOf (Multiplicative.ofAdd (2 : ZMod 12)) = 6 ∧
      orderOf (Multiplicative.ofAdd (10 : ZMod 12)) = 6 ∧
      Multiplicative.ofAdd (3 : ZMod 12) ≠ Multiplicative.ofAdd (9 : ZMod 12) ∧
      Multiplicative.ofAdd (2 : ZMod 12) ≠ Multiplicative.ofAdd (10 : ZMod 12) ∧
      Nonempty ((Group.primeCoprimeGraph (Multiplicative (ZMod 12))).induce
        ({Multiplicative.ofAdd (3 : ZMod 12), Multiplicative.ofAdd (9 : ZMod 12),
          Multiplicative.ofAdd (2 : ZMod 12), Multiplicative.ofAdd (10 : ZMod 12)} :
            Set (Multiplicative (ZMod 12))) ≃g SimpleGraph.cycleGraph 4) ∧
      IsEmpty ((Group.primeCoprimeGraph (Multiplicative (ZMod 12))).induce
        ({Multiplicative.ofAdd (3 : ZMod 12), Multiplicative.ofAdd (9 : ZMod 12),
          Multiplicative.ofAdd (2 : ZMod 12), Multiplicative.ofAdd (10 : ZMod 12)} :
            Set (Multiplicative (ZMod 12))) ≃g SimpleGraph.twoK2Graph) :=
  erratum_split_proof_zmod (n := 12) (a := 3) (b := 9) (c := 2) (d := 10) (d₁ := 4) (d₂ := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end SplitProofErratum

end Papers.arxiv_2604_18475
