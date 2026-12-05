/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16255.FunctionalCyclic
public import Papers.arxiv_2604_16255.MatrixTreeCalc
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FinCases

/-!
# Multisymmetric Generating Polynomials and Enumeration of Eventually N-Cyclic k-Tuples

Derives the closed-form multisymmetric generating polynomial `ecNPoly X N` for eventually
$N$-cyclic cyclic $k$-tuples in both the interior regime (`∀ i, N + 1 ≤ |X i|`) and the boundary
regime (`∃ j, |X j| = N` or `∃ j, |X j| < N`), proves the geometric and algebraic cardinality
formulas for `eventuallyNCyclicSet X N` and fixed-$U$ fibers, establishes the uniform probability
formulas, asymptotic expansion `p_{k,N}(n) = k / n + O(1 / n ^ 2)`, and proportional scaling
limit `p_{c*n, N}(n) → (1 / N) * exp (-c * choose N 2) * (1 - exp (-c * N))`, and records the
repaired `k = 2` and `k = 3` specializations together with the concrete `fig_00015` witness.

## Main declarations

- `Papers.arxiv_2604_16255.factorial_pow_div_eq`
- `Papers.arxiv_2604_16255.sum_nChoiceSets_prod_compEsymm_one`,
  `Papers.arxiv_2604_16255.sum_nChoiceSets_prod_compl_compEsymm`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_multisymm`
- `Papers.arxiv_2604_16255.prod_compEsymm_succ_eq_zero_of_exists_card_lt`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_of_exists_card_eq`,
  `Papers.arxiv_2604_16255.ecNPoly_eq_zero_of_exists_card_lt`
- `Papers.arxiv_2604_16255.card_eventuallyNCyclicSet_geometric`,
  `Papers.arxiv_2604_16255.mul_card_eventuallyNCyclicSet_factorial`,
  `Papers.arxiv_2604_16255.card_eventuallyNCyclicSet_algebraic_mul`,
  `Papers.arxiv_2604_16255.card_eventuallyNCyclicSet_algebraic`,
  `Papers.arxiv_2604_16255.card_functionalWithCyclicOn_n_of_isNChoiceSet`
- `Papers.arxiv_2604_16255.card_uniform_eventuallyNCyclicSet`,
  `Papers.arxiv_2604_16255.uniformECNProb`, `Papers.arxiv_2604_16255.uniformECNProb_def`,
  `Papers.arxiv_2604_16255.uniformECNProb_eq`,
  `Papers.arxiv_2604_16255.uniformECNProb_eq_prod`,
  `Papers.arxiv_2604_16255.uniformECNProb_isBigO`,
  `Papers.arxiv_2604_16255.uniformECNProb_proportional_tendsto`
- `Papers.arxiv_2604_16255.ecNPoly_k2`, `Papers.arxiv_2604_16255.card_ecN_k2`,
  `Papers.arxiv_2604_16255.ecNPoly_k3`, `Papers.arxiv_2604_16255.card_ecN_k3`,
  `Papers.arxiv_2604_16255.ecPoly_eq_multisymm_of_one`,
  `Papers.arxiv_2604_16255.card_eventuallyConstantSet_of_one`,
  `Papers.arxiv_2604_16255.fig00015RightX`, `Papers.arxiv_2604_16255.fig00015RightTuple`,
  `Papers.arxiv_2604_16255.fig00015_right_witness`

## Source correspondence

`main.tex` (`arXiv:2604.16255`) and `fig_00015.tex`:
- §1 (`L411-421`), §4.2 (`L1116-1163`): `ecNPoly_eq_multisymm`.
- §4.2 Remark (`L1165-1169`, fixing `e_{n+1}` to `e_{N+1}`):
  `prod_compEsymm_succ_eq_zero_of_exists_card_lt`, `ecNPoly_eq_of_exists_card_eq`,
  `ecNPoly_eq_zero_of_exists_card_lt`.
- §1 (`L442-461`), §4.3 (`L1275-1372`): `card_eventuallyNCyclicSet_geometric`,
  `mul_card_eventuallyNCyclicSet_factorial`, `card_eventuallyNCyclicSet_algebraic_mul`,
  `card_eventuallyNCyclicSet_algebraic`, `card_functionalWithCyclicOn_n_of_isNChoiceSet`,
  `card_uniform_eventuallyNCyclicSet`, `uniformECNProb_eq`, `uniformECNProb_eq_prod`,
  `uniformECNProb_isBigO`, `uniformECNProb_proportional_tendsto`.
- §4.4 (`L1382-1455`, excl. representation theory) and `fig_00015.tex`: `ecNPoly_k2`,
  `card_ecN_k2`, `ecNPoly_k3`, `card_ecN_k3`, `ecPoly_eq_multisymm_of_one`,
  `card_eventuallyConstantSet_of_one`, `fig00015_right_witness`.

## Formalization Notes

In `main.tex`, `L1166` writes `e_{n+1}(X_i)` instead of `e_{N+1}(X_i)`; `L1278-1281` and
`L1445` place `(N !)^k / N` inside `∏_{i=1}^k`; `L1392` and `L1407` swap the exponents
`n_1 - (N + 1)` and `n_2 - (N + 1)`; and `L1422` and `L1446` write `n_i - (N + 1)` instead of
`n_{i-1} - (N + 1)`. This file formalizes the repaired statements; the literal published
expressions are refuted separately.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_16255

section EventuallyNCyclicWeight

private def nChoiceSetsEquivPiPowersetCard {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ) :
    ↥(nChoiceSets X N) ≃ ∀ i : Fin k, ↥((Finset.univ : Finset (X i)).powersetCard N) where
  toFun U i := ⟨compSlice U.1 i, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (isNChoiceSet_def N U.1).mp ((mem_nChoiceSets N U.1).mp U.2) i⟩⟩
  invFun S := ⟨(finsetSigmaEquivPi X).symm (fun i ↦ (S i).1),
    (mem_nChoiceSets N _).mpr ((isNChoiceSet_def _ _).mpr fun i ↦ by
      rw [← finsetSigmaEquivPi_apply X, (finsetSigmaEquivPi X).apply_symm_apply]
      exact (Finset.mem_powersetCard.mp (S i).2).2)⟩
  left_inv U := Subtype.ext <| Finset.ext fun ⟨i, x⟩ ↦ by simp
  right_inv S := funext fun i ↦ Subtype.ext <| Finset.ext fun x ↦ by simp

private lemma prod_finset_eq_prod_compSlice {k : ℕ} {X : Fin k → Type*} {R : Type*}
    [CommMonoid R] (U : Finset (Σ i : Fin k, X i)) (g : (Σ i : Fin k, X i) → R) :
    ∏ u ∈ U, g u = ∏ j : Fin k, ∏ u ∈ compSlice U j, g ⟨j, u⟩ := by
  classical
  have hU : U = (Finset.univ : Finset (Fin k)).sigma (compSlice U) := by
    ext ⟨j, x⟩; simp [Finset.mem_sigma, mem_compSlice]
  nth_rw 1 [hU]
  rw [Finset.prod_sigma]

private lemma sum_nChoiceSets_prod_factor {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {R : Type*} [CommSemiring R]
    (N : ℕ) (f : ∀ j : Fin k, Finset (X j) → R) :
    ∑ U ∈ nChoiceSets X N, ∏ j : Fin k, f j (compSlice U j) =
      ∏ j : Fin k, ∑ S ∈ (Finset.univ : Finset (X j)).powersetCard N, f j S := by
  classical
  rw [← Finset.sum_coe_sort (nChoiceSets X N),
    Fintype.sum_equiv (nChoiceSetsEquivPiPowersetCard X N)
      (fun U ↦ ∏ j : Fin k, f j (compSlice U.1 j))
      (fun S ↦ ∏ j : Fin k, f j (S j).1) (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun j (S : ↥((Finset.univ : Finset (X j)).powersetCard N)) ↦
      f j S.1)]
  exact Finset.prod_congr rfl fun j _ ↦ Finset.sum_coe_sort _ _

private lemma sum_powersetCard_compl_mul_prod {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (j : Fin k) (N : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (X j)).powersetCard N,
        compSubsetEsymm (Finset.univ \ S) ℤ 1 * ∏ u ∈ S, MvPolynomial.X ⟨j, u⟩ =
      ((N : ℤ) + 1) * compEsymm X j ℤ (N + 1) := by
  classical
  have hL :
      ∑ S ∈ (Finset.univ : Finset (X j)).powersetCard N,
          compSubsetEsymm (Finset.univ \ S) ℤ 1 * ∏ u ∈ S, MvPolynomial.X ⟨j, u⟩ =
        ∑ p ∈ ((Finset.univ : Finset (X j)).powersetCard N).sigma (fun S ↦ Finset.univ \ S),
          ∏ w ∈ insert p.2 p.1, (MvPolynomial.X ⟨j, w⟩ : MvPolynomial (Σ l, X l) ℤ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [compSubsetEsymm_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    dsimp only
    exact (Finset.prod_insert (f := fun w ↦ (MvPolynomial.X ⟨j, w⟩ : MvPolynomial (Σ l, X l) ℤ))
      (Finset.mem_sdiff.mp hv).2).symm
  have hR :
      ((N : ℤ) + 1) * compEsymm X j ℤ (N + 1) =
        ∑ q ∈ ((Finset.univ : Finset (X j)).powersetCard (N + 1)).sigma (fun T ↦ T),
          ∏ w ∈ q.1, (MvPolynomial.X ⟨j, w⟩ : MvPolynomial (Σ l, X l) ℤ) := by
    rw [compEsymm_def, compSubsetEsymm_eq_sum, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
    simp
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨S, v⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hp.2).2
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v S⟩
    rw [Finset.card_insert_of_notMem hvS, (Finset.mem_powersetCard.mp hp.1).2]
  · rintro ⟨S₁, v₁⟩ h₁ ⟨S₂, v₂⟩ h₂ heq
    rw [Finset.mem_sigma] at h₁ h₂
    have hv1 : v₁ ∉ S₁ := (Finset.mem_sdiff.mp h₁.2).2
    have hv2 : v₂ ∉ S₂ := (Finset.mem_sdiff.mp h₂.2).2
    have hv : v₁ = v₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hT : insert v₁ S₁ = insert v₂ S₂ := congrArg Sigma.fst heq
    subst hv
    have hS : S₁ = S₂ := by
      have h' := congrArg (fun A : Finset (X j) ↦ A.erase v₁) hT
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h'
    subst hS
    rfl
  · rintro ⟨T, v⟩ hq
    rw [Finset.mem_sigma] at hq
    refine ⟨⟨T.erase v, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.notMem_erase v T⟩⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hq.2, (Finset.mem_powersetCard.mp hq.1).2, Nat.add_sub_cancel]
    · simp only [Finset.insert_erase hq.2]

/-- Integer division identity `(N ! : ℤ) ^ k / (N : ℤ) = (((N !) ^ (k - 1) * (N - 1)! : ℕ) : ℤ)`
for `k ≥ 1` and `N > 0`. -/
theorem factorial_pow_div_eq {k N : ℕ} [NeZero k] (hN : 0 < N) :
    (N ! : ℤ) ^ k / (N : ℤ) = (((N !) ^ (k - 1) * (N - 1)! : ℕ) : ℤ) := by
  have hmul : (N !) ^ k = ((N !) ^ (k - 1) * (N - 1)!) * N := by
    have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos k)).symm
    nth_rewrite 1 [hk]
    rw [pow_succ, mul_assoc, ← Nat.mul_factorial_pred hN.ne', mul_comm N ((N - 1)!)]
  have hmulZ : (N ! : ℤ) ^ k = (((N !) ^ (k - 1) * (N - 1)! : ℕ) : ℤ) * (N : ℤ) := by
    exact_mod_cast hmul
  rw [hmulZ, Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Distributing the sum over $N$-choice sets on the `e_1(X_j)` factor gives
`∏ j, e_1(X_j) * e_N(X_j)`. -/
theorem sum_nChoiceSets_prod_compEsymm_one {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] (N : ℕ) :
    ∑ U ∈ nChoiceSets X N,
        ∏ j : Fin k, compEsymm X j ℤ 1 * ∏ u ∈ compSlice U j, MvPolynomial.X ⟨j, u⟩ =
      ∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N := by
  classical
  let f : ∀ j : Fin k, Finset (X j) → MvPolynomial (Σ l, X l) ℤ :=
    fun j S ↦ compEsymm X j ℤ 1 * ∏ u ∈ S, MvPolynomial.X ⟨j, u⟩
  change (∑ U ∈ nChoiceSets X N, ∏ j : Fin k, f j (compSlice U j)) = _
  rw [sum_nChoiceSets_prod_factor X N f]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [f]
  rw [← Finset.mul_sum, ← compSubsetEsymm_eq_sum, ← compEsymm_def]

/-- Double counting `(U_j, v)` with `|U_j| = N` and `v ∉ U_j` against `(T, v)` with `|T| = N + 1`
and `v ∈ T` evaluates the complement sum over $N$-choice sets to
`((N : ℤ) + 1) ^ k * ∏ j, e_{N+1}(X_j)`. -/
theorem sum_nChoiceSets_prod_compl_compEsymm {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ) :
    ∑ U ∈ nChoiceSets X N,
        ∏ j : Fin k,
          compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1 *
            ∏ u ∈ compSlice U j, MvPolynomial.X ⟨j, u⟩ =
      ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1) := by
  let f : ∀ j : Fin k, Finset (X j) → MvPolynomial (Σ l, X l) ℤ :=
    fun j S ↦ compSubsetEsymm (Finset.univ \ S) ℤ 1 * ∏ u ∈ S, MvPolynomial.X ⟨j, u⟩
  change (∑ U ∈ nChoiceSets X N, ∏ j : Fin k, f j (compSlice U j)) = _
  rw [sum_nChoiceSets_prod_factor X N f]
  simp_rw [f, sum_powersetCard_compl_mul_prod X _ N, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Multisymmetric polynomial weight formula for eventually $N$-cyclic $k$-tuples when `0 < N`
and every component has cardinality at least `N + 1`. -/
theorem ecNPoly_eq_multisymm {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ecNPoly X N =
      ((↑((N ! : ℤ) ^ k / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
        ∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
          (∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
            ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1)) := by
  rw [ecNPoly_eq_sum_nChoiceSets X hN]
  have hsum :
      (∑ U ∈ nChoiceSets X N,
        (∏ u ∈ U, MvPolynomial.X u) *
          ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F) =
      (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ k * ∏ j : Fin k, compEsymm X j ℤ (N + 1)) := by
    have hterm :
        ∀ U ∈ nChoiceSets X N,
          (∏ u ∈ U, MvPolynomial.X u) *
            ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F =
          (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
            (∏ j : Fin k, compEsymm X j ℤ 1 * ∏ u ∈ compSlice U j, MvPolynomial.X ⟨j, u⟩ -
              ∏ j : Fin k,
                compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1 *
                  ∏ u ∈ compSlice U j, MvPolynomial.X ⟨j, u⟩) := by
      intro U hU
      rw [sum_digraphWeight_rootedForestsOn_of_isNChoiceSet X ((mem_nChoiceSets N U).mp hU) hcard,
        prod_finset_eq_prod_compSlice U MvPolynomial.X, mul_left_comm, mul_sub]
      congr 1
      · congr 1 <;> rw [mul_comm, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_nChoiceSets_prod_compEsymm_one, sum_nChoiceSets_prod_compl_compEsymm]
  rw [hsum, ← mul_assoc]
  congr 2
  exact congrArg Int.cast (factorial_pow_div_eq hN).symm

/-- When some component has cardinality strictly less than `N + 1`, the product
`∏ i, compEsymm X i ℤ (N + 1)` vanishes. -/
theorem prod_compEsymm_succ_eq_zero_of_exists_card_lt {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] (N : ℕ) (hj : ∃ j : Fin k, Fintype.card (X j) < N + 1) :
    ∏ i : Fin k, compEsymm X i ℤ (N + 1) = 0 := by
  obtain ⟨j, hj⟩ := hj
  exact Finset.prod_eq_zero (Finset.mem_univ j) (compEsymm_eq_zero_of_lt X j ℤ hj)

/-- Boundary weight formula: when `0 < N`, every component has cardinality at least `N`, and some
component has cardinality equal to `N`, `ecNPoly X N` reduces to a single product. -/
theorem ecNPoly_eq_of_exists_card_eq {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i))
    (hj : ∃ j : Fin k, Fintype.card (X j) = N) :
    ecNPoly X N =
      (((N !) ^ (k - 1) * (N - 1)! : ℕ) : ℤ) *
        ∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - N) * compEsymm X i ℤ N := by
  have hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i) := fun i ↦ hN.trans_le (hcard i)
  rw [ecNPoly_eq_sum_nChoiceSets X hN]
  congr 1
  have hterm :
      ∀ U ∈ nChoiceSets X N,
        (∏ u ∈ U, MvPolynomial.X u) *
          ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F =
        (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - N)) *
          ∏ j : Fin k, ∏ u ∈ compSlice U j, MvPolynomial.X ⟨j, u⟩ := by
    intro U hU
    rw [sum_digraphWeight_rootedForestsOn_of_exists_card_eq X
        ((mem_nChoiceSets N U).mp hU) hne hj,
      prod_finset_eq_prod_compSlice U MvPolynomial.X, mul_comm]
  let f : ∀ j : Fin k, Finset (X j) → MvPolynomial (Σ l, X l) ℤ :=
    fun j S ↦ ∏ u ∈ S, MvPolynomial.X ⟨j, u⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change _ * (∑ U ∈ nChoiceSets X N, ∏ j : Fin k, f j (compSlice U j)) = _
  rw [sum_nChoiceSets_prod_factor X N f]
  have heN :
      (∏ j : Fin k, ∑ S ∈ (Finset.univ : Finset (X j)).powersetCard N, f j S) =
        ∏ j : Fin k, compEsymm X j ℤ N :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← compSubsetEsymm_eq_sum, compEsymm_def]
  rw [heN, ← Finset.prod_mul_distrib]

/-- When some component has cardinality strictly less than `N`, there are no eventually $N$-cyclic
$k$-tuples and `ecNPoly X N` vanishes. -/
theorem ecNPoly_eq_zero_of_exists_card_lt {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ)
    (hj : ∃ j : Fin k, Fintype.card (X j) < N) :
    eventuallyNCyclicSet X N = ∅ ∧ ecNPoly X N = 0 := by
  obtain ⟨j, hj⟩ := hj
  have hnc : nChoiceSets X N = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    have hcardU := (isNChoiceSet_def N U).mp ((mem_nChoiceSets N U).mp hU) j
    have hle : (compSlice U j).card ≤ Fintype.card (X j) := Finset.card_le_univ _
    omega
  have hev : eventuallyNCyclicSet X N = ∅ := by
    rw [eventuallyNCyclicSet_eq_biUnion, hnc, Finset.biUnion_empty]
  refine ⟨hev, ?_⟩
  rw [ecNPoly_def, hev, Finset.sum_empty]

end EventuallyNCyclicWeight

section EventuallyNCyclicEnumeration

private lemma card_rootedForestsOn_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} {U : Finset (Σ i : Fin k, X i)}
    (hU : IsNChoiceSet N U) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ((rootedForestsOn X U).card : ℤ) =
      (∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
  classical
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
    (sum_digraphWeight_rootedForestsOn_of_isNChoiceSet X hU hcard)
  have hlhs :
      MvPolynomial.eval (fun _ ↦ (1 : ℤ))
          (∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F) =
        ((rootedForestsOn X U).card : ℤ) := by
    rw [map_sum]
    have h1 : ∀ F ∈ rootedForestsOn X U,
        MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (digraphWeight X MvPolynomial.X F) = (1 : ℤ) := by
      intro F _; rw [digraphWeight_def, map_prod]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcompl :
      ∀ j : Fin k,
        MvPolynomial.eval (fun _ ↦ (1 : ℤ))
            (compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1) =
          (Fintype.card (X j) : ℤ) - N := by
    intro j
    rw [eval_compSubsetEsymm_one, Nat.choose_one_right,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      (isNChoiceSet_def N U).mp hU j]
    exact Nat.cast_sub (by have := hcard j; omega)
  rw [hlhs, map_mul, map_sub, map_prod, map_prod, map_prod] at hev
  simp only [map_pow, eval_compEsymm_one, Nat.choose_one_right] at hev
  rw [Finset.prod_congr rfl fun j _ ↦ hcompl j] at hev
  exact hev

/-- Geometric cardinality formula for `eventuallyNCyclicSet X N` when `0 < N` and every component
has cardinality at least `N + 1`, with `(N !)^k / N` outside the component product. -/
theorem card_eventuallyNCyclicSet_geometric {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ((eventuallyNCyclicSet X N).card : ℤ) =
      ((N ! : ℤ) ^ k / (N : ℤ)) *
        (∏ i : Fin k,
          ((Fintype.card (X i)).choose N : ℤ) *
            (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
          (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
    (ecNPoly_eq_multisymm X hN hcard)
  simp only [eval_ecNPoly_one, map_mul, map_sub, map_prod, map_pow, map_add, map_one,
    map_intCast, eval_compEsymm_one, Nat.choose_one_right, Int.cast_id] at hev
  have hbinom :
      ∀ j : Fin k,
        ((N : ℤ) + 1) * ((Fintype.card (X j)).choose (N + 1) : ℤ) =
          ((Fintype.card (X j) : ℤ) - N) * ((Fintype.card (X j)).choose N : ℤ) := by
    intro j
    have hNj : N ≤ Fintype.card (X j) := by have := hcard j; omega
    have hcast : ((Fintype.card (X j)).choose (N + 1) : ℤ) * ((N : ℤ) + 1) =
        ((Fintype.card (X j)).choose N : ℤ) * ((Fintype.card (X j) : ℤ) - N) := by
      rw [← Nat.cast_sub hNj]
      exact_mod_cast Nat.choose_succ_right_eq (Fintype.card (X j)) N
    linarith
  have hfac :
      (∏ j : Fin k, (Fintype.card (X j) : ℤ) * ((Fintype.card (X j)).choose N : ℤ)) -
          ((N : ℤ) + 1) ^ k * ∏ j : Fin k, ((Fintype.card (X j)).choose (N + 1) : ℤ) =
        (∏ j : Fin k, ((Fintype.card (X j)).choose N : ℤ)) *
          (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
    have h1 :
        ((N : ℤ) + 1) ^ k * ∏ j : Fin k, ((Fintype.card (X j)).choose (N + 1) : ℤ) =
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N) * ((Fintype.card (X j)).choose N : ℤ) := by
      have hpow : ((N : ℤ) + 1) ^ k = ∏ _j : Fin k, ((N : ℤ) + 1) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ hbinom j
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hfac] at hev
  rw [hev]
  simp only [Finset.prod_mul_distrib]
  ring

/-- Factorial cardinality identity for `N * (eventuallyNCyclicSet X N).card` when `0 < N` and
every component has cardinality at least `N + 1`. -/
theorem mul_card_eventuallyNCyclicSet_factorial {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    N * (eventuallyNCyclicSet X N).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - (N + 1)) *
        ((Fintype.card (X i))! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N)) := by
  have hgeom := card_eventuallyNCyclicSet_geometric X hN hcard
  have hmul : ((N : ℤ) * ((eventuallyNCyclicSet X N).card : ℤ)) =
      (N ! : ℤ) ^ k *
        (∏ i : Fin k, ((Fintype.card (X i)).choose N : ℤ) *
          (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
    rw [hgeom, ← mul_assoc, ← mul_assoc]
    congr 2
    rw [factorial_pow_div_eq hN]
    have hnat : N * ((N !) ^ (k - 1) * (N - 1)!) = (N !) ^ k := by
      have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos k)).symm
      rw [mul_left_comm, Nat.mul_factorial_pred hN.ne', ← pow_succ, ← hk]
    exact_mod_cast hnat
  have hle : ∏ j : Fin k, (Fintype.card (X j) - N) ≤ ∏ j : Fin k, Fintype.card (X j) :=
    Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ _
  have hp :
      ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N) =
        ∏ j : Fin k, ((Fintype.card (X j) - N : ℕ) : ℤ) :=
    Finset.prod_congr rfl fun j _ ↦ (Nat.cast_sub (by have := hcard j; omega)).symm
  rw [hp, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_sub hle] at hmul
  have hnat_mul : N * (eventuallyNCyclicSet X N).card =
      (N !) ^ k *
        (∏ i : Fin k, (Fintype.card (X i)).choose N *
          Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N)) := by
    exact_mod_cast hmul
  rw [hnat_mul]
  congr 1
  have hkprod : (N !) ^ k = ∏ _i : Fin k, N ! := by simp
  rw [hkprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hNi : N ≤ Fintype.card (X i) := by have := hcard i; omega
  rw [← mul_assoc, Nat.mul_comm (N !) ((Fintype.card (X i)).choose N), mul_comm _ (N !),
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_div hNi, mul_comm]

/-- Algebraic cardinality identity for `N * (eventuallyNCyclicSet X N).card` valid for all
`0 < N` and `∀ i, N ≤ Fintype.card (X i)`, including boundary components of size `N`. -/
theorem card_eventuallyNCyclicSet_algebraic_mul {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i)) :
    N * (eventuallyNCyclicSet X N).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
        ((Fintype.card (X i) - 1)! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N)) := by
  have hfac_split : ∀ i : Fin k,
      (Fintype.card (X i))! / (Fintype.card (X i) - N)! =
        Fintype.card (X i) * ((Fintype.card (X i) - 1)! / (Fintype.card (X i) - N)!) := by
    intro i
    have h1i : 1 ≤ Fintype.card (X i) := hN.trans_le (hcard i)
    have hdvd : (Fintype.card (X i) - N)! ∣ (Fintype.card (X i) - 1)! :=
      Nat.factorial_dvd_factorial (Nat.sub_le_sub_left hN _)
    rw [← Nat.mul_factorial_pred (by omega), Nat.mul_div_assoc _ hdvd]
  by_cases hgt : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)
  · rw [mul_card_eventuallyNCyclicSet_factorial X hN hgt]
    congr 1
    simp_rw [hfac_split, ← mul_assoc, Finset.prod_mul_distrib]
    have hshift :
        (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
            ∏ i : Fin k, Fintype.card (X i) =
          ∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : N + 1 ≤ Fintype.card (X (i - 1)) := hgt (i - 1)
      rw [← pow_succ, show Fintype.card (X (i - 1)) - (N + 1) + 1 =
        Fintype.card (X (i - 1)) - N by omega]
    rw [hshift]
  · push Not at hgt
    obtain ⟨j₀, hj₀lt⟩ := hgt
    have hj₀ : Fintype.card (X j₀) = N := le_antisymm (by omega) (hcard j₀)
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
      (ecNPoly_eq_of_exists_card_eq X hN hcard ⟨j₀, hj₀⟩)
    simp only [eval_ecNPoly_one, map_mul, map_intCast, map_prod, map_pow, eval_compEsymm_one,
      Nat.choose_one_right, Int.cast_id] at hev
    have hnat : (eventuallyNCyclicSet X N).card =
        ((N !) ^ (k - 1) * (N - 1)!) *
          ∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
            (Fintype.card (X i)).choose N := by
      exact_mod_cast hev
    have hmul : N * (eventuallyNCyclicSet X N).card =
        ∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
          ((Fintype.card (X i))! / (Fintype.card (X i) - N)!) := by
      rw [hnat, ← mul_assoc]
      have hNfac : N * ((N !) ^ (k - 1) * (N - 1)!) = (N !) ^ k := by
        have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos k)).symm
        rw [mul_left_comm, Nat.mul_factorial_pred hN.ne', ← pow_succ, ← hk]
      have hkprod : (N !) ^ k = ∏ _i : Fin k, N ! := by simp
      rw [hNfac, hkprod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_div (hcard i)]
    have hzero : ∏ j : Fin k, (Fintype.card (X j) - N) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, Nat.sub_self])
    rw [hmul, hzero, Nat.sub_zero]
    simp_rw [hfac_split, mul_left_comm (Fintype.card (X _) ^ _), Finset.prod_mul_distrib]
    ring

/-- Algebraic cardinality formula for `eventuallyNCyclicSet X N` valid for all `0 < N` and
`∀ i, N ≤ Fintype.card (X i)`. -/
theorem card_eventuallyNCyclicSet_algebraic {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    (hcard : ∀ i : Fin k, N ≤ Fintype.card (X i)) :
    (eventuallyNCyclicSet X N).card =
      ((∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - N) *
        ((Fintype.card (X i) - 1)! / (Fintype.card (X i) - N)!)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - N))) / N :=
  Nat.eq_div_of_mul_eq_right hN.ne' (card_eventuallyNCyclicSet_algebraic_mul X hN hcard)

/-- Number of eventually $N$-cyclic $k$-tuples stabilizing to a given $N$-choice set `U` when
`0 < N` and every component has cardinality at least `N + 1`. -/
theorem card_functionalWithCyclicOn_n_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N)
    {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet N U)
    (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    (((functionalWithCyclicOn X U).filter
        (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X N U)).card : ℤ) =
      ((N ! : ℤ) ^ k / (N : ℤ)) *
        (∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
          (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
            ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - N)) := by
  rw [card_functionalWithCyclicOn_subset U (cyclicNSubgraphsOn_subset X N U),
    card_cyclicNSubgraphsOn X hN hU, Nat.cast_mul,
    card_rootedForestsOn_of_isNChoiceSet X hU hcard, factorial_pow_div_eq hN, mul_assoc]

/-- Number of eventually $N$-cyclic $k$-tuples between `k` sets of equal cardinality `n` when
`0 < N` and `N ≤ n`. -/
theorem card_uniform_eventuallyNCyclicSet {k N n : ℕ} [NeZero k] (hN : 0 < N) (hn : N ≤ n) :
    (eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card =
      (n ^ (k * (n - N)) * ((n - 1)! / (n - N)!) ^ k * (n ^ k - (n - N) ^ k)) / N := by
  rw [card_eventuallyNCyclicSet_algebraic (fun _ : Fin k ↦ Fin n) hN (fun _ ↦ by simpa using hn)]
  simp only [Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← pow_mul, mul_comm (n - N) k]

private lemma card_cyclicTuple_uniform (k n : ℕ) [NeZero k] :
    Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) = n ^ (k * n) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_mul,
    mul_comm n k]

/-- Probability `p_{k,N}(n)` that a uniformly random cyclic $k$-tuple between `k` sets of
cardinality `n` is eventually $N$-cyclic. -/
noncomputable def uniformECNProb (k N n : ℕ) [NeZero k] : ℝ :=
  ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ) /
    (Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) : ℝ)

/-- Definitional expansion of `uniformECNProb`. -/
theorem uniformECNProb_def (k N n : ℕ) [NeZero k] :
    uniformECNProb k N n =
      ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ) /
        (Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) : ℝ) := by
  rfl

private lemma prod_Ico_sub_eq_div_factorial {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) :
    ∏ j ∈ Finset.Ico 1 N, ((n : ℝ) - j) = ((n - 1)! : ℝ) / ((n - N)! : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  | succ m hm ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hn
    rw [Finset.prod_Ico_succ_top hm, ih hmn]
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hcast : ((n - (m + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - m := by
      rw [← hsub, Nat.cast_sub hmn]
    have hm1 : ((n - m)! : ℝ) = ((n : ℝ) - m) * ((n - (m + 1))! : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, hcast]
    have hne : (n : ℝ) - m ≠ 0 := by
      have : (m : ℝ) < n := Nat.cast_lt.mpr hn
      linarith
    rw [hm1]
    field_simp [hne, Nat.factorial_ne_zero]

/-- Exact factorial expression for `uniformECNProb k N n` when `0 < N` and `N + 1 ≤ n`. -/
theorem uniformECNProb_eq {k N n : ℕ} [NeZero k] (hN : 0 < N) (hn : N + 1 ≤ n) :
    uniformECNProb k N n =
      (1 / (N : ℝ)) * (n : ℝ) ^ (-((k * (N - 1) : ℕ) : ℤ)) *
        (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k * (1 - (1 - (N : ℝ) / n) ^ k) := by
  have hn_pos : 0 < n := by omega
  have hNn : N ≤ n := by omega
  have hcard_mul := card_eventuallyNCyclicSet_algebraic_mul
    (fun _ : Fin k ↦ Fin n) hN (fun _ ↦ by simpa using hNn)
  simp only [Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← pow_mul, mul_comm (n - N) k] at hcard_mul
  have hdvd : (n - N)! ∣ (n - 1)! := Nat.factorial_dvd_factorial (by omega)
  have hdiv_cast : (((n - 1)! / (n - N)! : ℕ) : ℝ) = ((n - 1)! : ℝ) / ((n - N)! : ℝ) :=
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hsub_le : (n - N) ^ k ≤ n ^ k := Nat.pow_le_pow_left (Nat.sub_le n N) k
  have hcard_real :
      ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ) =
        (1 / (N : ℝ)) * (n : ℝ) ^ (k * (n - N)) *
          (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k * ((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) := by
    have hmulR : (N : ℝ) * ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ) =
        (n : ℝ) ^ (k * (n - N)) * (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k *
          ((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hcard_mul
      push_cast [Nat.cast_sub hsub_le, hdiv_cast] at hc
      exact hc
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ)
      _ = (1 / (N : ℝ)) *
          ((N : ℝ) * ((eventuallyNCyclicSet (fun _ : Fin k ↦ Fin n) N).card : ℝ)) := by
            field_simp [hNne]
      _ = (1 / (N : ℝ)) * (n : ℝ) ^ (k * (n - N)) *
            (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k * ((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) := by
          rw [hmulR]; ring
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hpow_split : (n : ℝ) ^ (k * n) =
      (n : ℝ) ^ (k * (n - N)) * (n : ℝ) ^ (k * (N - 1)) * (n : ℝ) ^ k := by
    rw [← pow_add, ← pow_add]
    congr 1
    have hkn : k * n = k * (n - N) + k * N := by rw [← mul_add, Nat.sub_add_cancel hNn]
    have hkN : k * N = k * (N - 1) + k := by
      nth_rewrite 1 [show N = (N - 1) + 1 by omega]
      rw [mul_add, mul_one]
    omega
  have hsub_div : ((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) / (n : ℝ) ^ k =
      1 - (1 - (N : ℝ) / n) ^ k := by
    rw [Nat.cast_sub hNn, sub_div, div_self (pow_ne_zero k hnne), ← div_pow, sub_div,
      div_self hnne]
  rw [uniformECNProb_def, card_cyclicTuple_uniform, hcard_real, Nat.cast_pow, hpow_split,
    zpow_neg, zpow_natCast]
  calc
    (1 / (N : ℝ)) * (n : ℝ) ^ (k * (n - N)) * (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k *
        ((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) /
      ((n : ℝ) ^ (k * (n - N)) * (n : ℝ) ^ (k * (N - 1)) * (n : ℝ) ^ k)
    _ = (1 / (N : ℝ)) * ((n : ℝ) ^ (k * (N - 1)))⁻¹ * (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k *
          (((n : ℝ) ^ k - ((n - N : ℕ) : ℝ) ^ k) / (n : ℝ) ^ k) := by
        have h1 : (n : ℝ) ^ (k * (n - N)) ≠ 0 := pow_ne_zero _ hnne
        have h2 : (n : ℝ) ^ (k * (N - 1)) ≠ 0 := pow_ne_zero _ hnne
        have h3 : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hnne
        field_simp [h1, h2, h3]
    _ = _ := by rw [hsub_div]

/-- Product form of `uniformECNProb k N n` over `1 ≤ j < N` when `0 < N` and `N + 1 ≤ n`. -/
theorem uniformECNProb_eq_prod {k N n : ℕ} [NeZero k] (hN : 0 < N) (hn : N + 1 ≤ n) :
    uniformECNProb k N n =
      (1 / (N : ℝ)) * (∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k *
        (1 - (1 - (N : ℝ) / n) ^ k) := by
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNn : N ≤ n := by omega
  have hfactor :
      ((n : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) * (((n - 1)! : ℝ) / ((n - N)! : ℝ)) =
        ∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n) := by
    rw [← prod_Ico_sub_eq_div_factorial hN hNn, zpow_neg, zpow_natCast]
    have hinv : ((n : ℝ) ^ (N - 1))⁻¹ = ∏ _j ∈ Finset.Ico 1 N, (n : ℝ)⁻¹ := by
      rw [Finset.prod_const, Nat.card_Ico, inv_pow]
    rw [hinv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [inv_mul_eq_div, sub_div, div_self hnne]
  have hk :
      (n : ℝ) ^ (-((k * (N - 1) : ℕ) : ℤ)) * (((n - 1)! : ℝ) / ((n - N)! : ℝ)) ^ k =
        (∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k := by
    rw [← hfactor, mul_pow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
      mul_comm (N - 1) k]
  rw [uniformECNProb_eq hN hn, mul_assoc (1 / (N : ℝ)), hk]

private lemma norm_prod_sub_one_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf1 : ∀ j ∈ S, ‖f j‖ ≤ 1) :
    ‖(∏ j ∈ S, f j) - 1‖ ≤ ∑ j ∈ S, ‖f j - 1‖ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ihs := ih (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))
    have hprod1 : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        (fun j hj ↦ by simpa [Real.norm_eq_abs] using hf1 j (Finset.mem_insert_of_mem hj))
    calc ‖f a * ∏ j ∈ s, f j - 1‖
      _ = ‖(f a - 1) * ∏ j ∈ s, f j + ((∏ j ∈ s, f j) - 1)‖ := by ring_nf
      _ ≤ ‖(f a - 1) * ∏ j ∈ s, f j‖ + ‖(∏ j ∈ s, f j) - 1‖ := norm_add_le _ _
      _ ≤ ‖f a - 1‖ * ‖∏ j ∈ s, f j‖ + ∑ j ∈ s, ‖f j - 1‖ := by
          rw [norm_mul]; exact add_le_add_right ihs _
      _ ≤ ‖f a - 1‖ * 1 + ∑ j ∈ s, ‖f j - 1‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)) _
      _ = ‖f a - 1‖ + ∑ j ∈ s, ‖f j - 1‖ := by rw [mul_one]

private lemma prod_Ico_one_sub_pow_isBigO (k N : ℕ) :
    (fun n : ℕ ↦ (∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k - 1) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  let C : ℝ := (k : ℝ) * ∑ j ∈ Finset.Ico 1 N, (j : ℝ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf1 : ∀ j ∈ Finset.Ico 1 N, ‖1 - (j : ℝ) / n‖ ≤ 1 := by
    intro j hj
    have hjN : (j : ℝ) ≤ n := Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hj).2; omega)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have : (j : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hjN; linarith,
      by have : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg j) hnpos.le; linarith⟩
  have hprod_le : ‖(∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) - 1‖ ≤
      (∑ j ∈ Finset.Ico 1 N, (j : ℝ)) / n := by
    have h0 := norm_prod_sub_one_le (Finset.Ico 1 N) (fun j ↦ 1 - (j : ℝ) / n) hf1
    have hsum : (∑ j ∈ Finset.Ico 1 N, ‖(1 - (j : ℝ) / n) - 1‖) =
        (∑ j ∈ Finset.Ico 1 N, (j : ℝ)) / n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg j) hnpos.le)]
    exact h0.trans_eq hsum
  have hprod_abs : ‖∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      (fun j hj ↦ by simpa [Real.norm_eq_abs] using hf1 j hj)
  have hpow_le : ‖(∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k - 1‖ ≤
      (k : ℝ) * ‖(∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) - 1‖ := by
    let p : ℝ := ∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)
    have hgeom : p ^ k - 1 = (p - 1) * ∑ r ∈ Finset.range k, p ^ r := (mul_geom_sum p k).symm
    change ‖p ^ k - 1‖ ≤ (k : ℝ) * ‖p - 1‖
    rw [hgeom, norm_mul, mul_comm (k : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ r ∈ Finset.range k, p ^ r‖
      _ ≤ ∑ r ∈ Finset.range k, ‖p ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦
            (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) hprod_abs)
      _ = k := by simp
  have hnorm_inv : ‖1 / (n : ℝ)‖ = 1 / (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hnpos.le)]
  rw [hnorm_inv]
  calc ‖(∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k - 1‖
    _ ≤ (k : ℝ) * ((∑ j ∈ Finset.Ico 1 N, (j : ℝ)) / n) :=
        hpow_le.trans (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg k))
    _ = C * (1 / (n : ℝ)) := by dsimp only [C]; ring

private lemma one_sub_pow_sub_linear_isBigO (k N : ℕ) :
    (fun n : ℕ ↦ (1 - (1 - (N : ℝ) / n) ^ k) - ((k : ℝ) * N) / n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  let C : ℝ := ∑ r ∈ Finset.Ico 2 (k + 1), (k.choose r : ℝ) * (N : ℝ) ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnorm_x : ‖-(N : ℝ) / n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hnpos.le)]
    exact (div_le_one hnpos).mpr (Nat.cast_le.mpr (by omega))
  have hexpand :
      (1 - (1 - (N : ℝ) / n) ^ k) - ((k : ℝ) * N) / n =
        -∑ r ∈ Finset.Ico 2 (k + 1), (k.choose r : ℝ) * (-(N : ℝ) / n) ^ r := by
    have hpow : (1 - (N : ℝ) / n) ^ k =
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (-(N : ℝ) / n) ^ r := by
      rw [sub_eq_add_neg, add_comm 1, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, mul_comm, neg_div]
    rw [hpow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [Finset.sum_range_succ]; ring
      · have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
          pow_one]
        ring
  have hnorm_inv2 : ‖1 / (n : ℝ) ^ 2‖ = 1 / (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hexpand, norm_neg, hnorm_inv2]
  calc ‖∑ r ∈ Finset.Ico 2 (k + 1), (k.choose r : ℝ) * (-(N : ℝ) / n) ^ r‖
    _ ≤ ∑ r ∈ Finset.Ico 2 (k + 1), ‖(k.choose r : ℝ) * (-(N : ℝ) / n) ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Ico 2 (k + 1), (k.choose r : ℝ) * (N : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        rw [norm_mul, norm_pow, Real.norm_eq_abs (k.choose r : ℝ),
          abs_of_nonneg (Nat.cast_nonneg _)]
        nth_rw 2 [show r = (r - 2) + 2 by omega]
        rw [pow_add, ← mul_assoc]
        have hpow_le : ‖-(N : ℝ) / n‖ ^ (r - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm_x
        calc (k.choose r : ℝ) * ‖-(N : ℝ) / n‖ ^ (r - 2) * ‖-(N : ℝ) / n‖ ^ 2
          _ ≤ (k.choose r : ℝ) * 1 * ‖-(N : ℝ) / n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (by positivity)
          _ = (k.choose r : ℝ) * (N : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
              rw [mul_one, Real.norm_eq_abs, neg_div, abs_neg, sq_abs, div_pow]; ring
    _ = C * (1 / (n : ℝ) ^ 2) := by rw [← Finset.sum_mul]

/-- First-order asymptotic expansion `uniformECNProb k N n = k / n + O(1 / n ^ 2)` for fixed
`k ≥ 1` and `N > 0`. -/
theorem uniformECNProb_isBigO (k N : ℕ) [NeZero k] (hN : 0 < N) :
    (fun n : ℕ ↦ uniformECNProb k N n - (k : ℝ) / n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  have h1 := prod_Ico_one_sub_pow_isBigO k N
  have h2 := one_sub_pow_sub_linear_isBigO k N
  have hinv2_le_inv :
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, one_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hlin : (fun n : ℕ ↦ ((k : ℝ) * N) / n) =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((k : ℝ) * N) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hkN : (0 : ℝ) ≤ ((k : ℝ) * N) / n :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) hnpos.le
    have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) := one_div_nonneg.mpr hnpos.le
    rw [Real.norm_eq_abs (((k : ℝ) * N) / n), Real.norm_eq_abs (1 / (n : ℝ)),
      abs_of_nonneg hkN, abs_of_nonneg hinv, mul_one_div]
  have hB : (fun n : ℕ ↦ 1 - (1 - (N : ℝ) / n) ^ k) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    simpa only [sub_add_cancel] using (h2.trans hinv2_le_inv).add hlin
  have hmul :
      (fun n : ℕ ↦ ((∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k - 1) *
          (1 - (1 - (N : ℝ) / n) ^ k)) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    refine (h1.mul hB).congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards with n; ring
  have hcomb :
      (fun n : ℕ ↦
        (1 / (N : ℝ)) *
          (((∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ k - 1) *
            (1 - (1 - (N : ℝ) / n) ^ k) +
            ((1 - (1 - (N : ℝ) / n) ^ k) - ((k : ℝ) * N) / n))) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (hmul.add h2).const_mul_left (1 / (N : ℝ))
  refine hcomb.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  rw [uniformECNProb_eq_prod hN hn]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]
  ring

private lemma sum_Ico_one_nat_eq_choose_two (N : ℕ) :
    ∑ j ∈ Finset.Ico 1 N, j = N.choose 2 := by
  have hsum : ∑ j ∈ Finset.Ico 1 N, j = ∑ j ∈ Finset.range N, j := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), zero_add]
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right, mul_comm]

private lemma tendsto_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ j ∈ S, Filter.Tendsto (f j) Filter.atTop (nhds (a j))) :
    Filter.Tendsto (fun n ↦ ∏ j ∈ S, f j n) Filter.atTop (nhds (∏ j ∈ S, a j)) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Proportional scaling limit of `uniformECNProb (c * n) N n` as `n → ∞` for fixed `c > 0`
and `N > 0`. -/
theorem uniformECNProb_proportional_tendsto {c N : ℕ} (hc : 0 < c) (hN : 0 < N) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if h : n = 0 then 0
        else
          let _ : NeZero (c * n) := ⟨Nat.mul_ne_zero hc.ne' h⟩
          uniformECNProb (c * n) N n)
      Filter.atTop
      (nhds ((1 / (N : ℝ)) * Real.exp (-(c : ℝ) * (N.choose 2 : ℝ)) *
        (1 - Real.exp (-(c : ℝ) * N)))) := by
  have hpow_lim : ∀ x : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (1 - x / n) ^ (c * n)) Filter.atTop
        (nhds (Real.exp (-(c : ℝ) * x))) := by
    intro x
    have hbase : Filter.Tendsto (fun n : ℕ ↦ ((1 + (-x) / n) ^ n) ^ c) Filter.atTop
        (nhds ((Real.exp (-x)) ^ c)) :=
      (Real.tendsto_one_add_div_pow_exp (-x)).pow c
    have hexp : (Real.exp (-x)) ^ c = Real.exp (-(c : ℝ) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp] at hbase
    refine hbase.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [neg_div, ← sub_eq_add_neg, ← pow_mul, mul_comm n c]
  have hprod_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ (∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ (c * n))
        Filter.atTop
        (nhds (Real.exp (-(c : ℝ) * (N.choose 2 : ℝ)))) := by
    have hfin :
        Filter.Tendsto
          (fun n : ℕ ↦ ∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n) ^ (c * n))
          Filter.atTop
          (nhds (∏ j ∈ Finset.Ico 1 N, Real.exp (-(c : ℝ) * j))) :=
      tendsto_finset_prod (Finset.Ico 1 N) _ _ fun j _ ↦ hpow_lim (j : ℝ)
    have hsumR : ∑ j ∈ Finset.Ico 1 N, (j : ℝ) = (N.choose 2 : ℝ) := by
      rw [← Nat.cast_sum, sum_Ico_one_nat_eq_choose_two]
    have hexp_prod :
        ∏ j ∈ Finset.Ico 1 N, Real.exp (-(c : ℝ) * j) =
          Real.exp (-(c : ℝ) * (N.choose 2 : ℝ)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, hsumR]
    rw [hexp_prod] at hfin
    exact hfin.congr (fun n ↦ Finset.prod_pow _ _ _)
  have hright_lim :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (1 - (N : ℝ) / n) ^ (c * n)) Filter.atTop
        (nhds (1 - Real.exp (-(c : ℝ) * N))) :=
    tendsto_const_nhds.sub (hpow_lim (N : ℝ))
  have hfull :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (N : ℝ)) * (∏ j ∈ Finset.Ico 1 N, (1 - (j : ℝ) / n)) ^ (c * n) *
            (1 - (1 - (N : ℝ) / n) ^ (c * n)))
        Filter.atTop
        (nhds ((1 / (N : ℝ)) * Real.exp (-(c : ℝ) * (N.choose 2 : ℝ)) *
          (1 - Real.exp (-(c : ℝ) * N)))) :=
    (tendsto_const_nhds.mul hprod_lim).mul hright_lim
  refine hfull.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  have hne : n ≠ 0 := by omega
  rw [dite_eq_right hne]
  let _ : NeZero (c * n) := ⟨Nat.mul_ne_zero hc.ne' hne⟩
  exact (uniformECNProb_eq_prod hN hn).symm

end EventuallyNCyclicEnumeration

section ExamplesAndWitness

/-- Repaired multisymmetric polynomial weight formula for eventually $N$-cyclic pairs (`k = 2`),
with exponent `n_1 - (N + 1)` on `e_1(X_0)` and `n_0 - (N + 1)` on `e_1(X_1)`. -/
theorem ecNPoly_k2 (X : Fin 2 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {N : ℕ} (hN : 0 < N) (h0 : N + 1 ≤ Fintype.card (X 0))
    (h1 : N + 1 ≤ Fintype.card (X 1)) :
    ecNPoly X N =
      ((↑((N ! : ℤ) ^ 2 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
        (compEsymm X 0 ℤ 1 ^ (Fintype.card (X 1) - (N + 1)) *
          compEsymm X 1 ℤ 1 ^ (Fintype.card (X 0) - (N + 1)))) *
        (compEsymm X 0 ℤ 1 * compEsymm X 0 ℤ N * (compEsymm X 1 ℤ 1 * compEsymm X 1 ℤ N) -
          ((N : ℤ) + 1) ^ 2 * (compEsymm X 0 ℤ (N + 1) * compEsymm X 1 ℤ (N + 1))) := by
  have hcard : ∀ i : Fin 2, N + 1 ≤ Fintype.card (X i) := fun i ↦ by
    fin_cases i <;> [exact h0; exact h1]
  rw [ecNPoly_eq_multisymm X hN hcard, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  rfl

/-- Repaired cardinality formula for eventually $N$-cyclic pairs (`k = 2`), with `(N !)^2 / N`
outside the product and unswapped exponents `n_1 - (N + 1)` and `n_0 - (N + 1)`. -/
theorem card_ecN_k2 (X : Fin 2 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {N : ℕ} (hN : 0 < N) (h0 : N + 1 ≤ Fintype.card (X 0))
    (h1 : N + 1 ≤ Fintype.card (X 1)) :
    ((eventuallyNCyclicSet X N).card : ℤ) =
      ((N ! : ℤ) ^ 2 / (N : ℤ)) *
        (((Fintype.card (X 0)).choose N : ℤ) * ((Fintype.card (X 1)).choose N : ℤ)) *
        ((Fintype.card (X 0) : ℤ) ^ (Fintype.card (X 1) - (N + 1)) *
          (Fintype.card (X 1) : ℤ) ^ (Fintype.card (X 0) - (N + 1))) *
        ((Fintype.card (X 0) : ℤ) * (Fintype.card (X 1) : ℤ) -
          ((Fintype.card (X 0) : ℤ) - N) * ((Fintype.card (X 1) : ℤ) - N)) := by
  have hcard : ∀ i : Fin 2, N + 1 ≤ Fintype.card (X i) := fun i ↦ by
    fin_cases i <;> [exact h0; exact h1]
  rw [card_eventuallyNCyclicSet_geometric X hN hcard, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  have h01 : (0 : Fin 2) - 1 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  rw [h01, h11]
  ring

/-- Repaired multisymmetric polynomial weight formula for eventually $N$-cyclic triples (`k = 3`),
with cyclic predecessor exponents `n_{i-1} - (N + 1)`. -/
theorem ecNPoly_k3 (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {N : ℕ} (hN : 0 < N) (hcard : ∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) :
    ecNPoly X N =
      ((↑((N ! : ℤ) ^ 3 / (N : ℤ)) : MvPolynomial (Σ l, X l) ℤ) *
        (compEsymm X 0 ℤ 1 ^ (Fintype.card (X 2) - (N + 1)) *
          compEsymm X 1 ℤ 1 ^ (Fintype.card (X 0) - (N + 1)) *
          compEsymm X 2 ℤ 1 ^ (Fintype.card (X 1) - (N + 1)))) *
        (∏ j : Fin 3, compEsymm X j ℤ 1 * compEsymm X j ℤ N -
          ((N : ℤ) + 1) ^ 3 * ∏ j : Fin 3, compEsymm X j ℤ (N + 1)) := by
  rw [ecNPoly_eq_multisymm X hN hcard, Fin.prod_univ_three]
  rfl

/-- Repaired cardinality formula for eventually $N$-cyclic triples (`k = 3`), with `(N !)^3 / N`
outside the component product and cyclic predecessor exponents `n_{i-1} - (N + 1)`. -/
theorem card_ecN_k3 (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {N : ℕ} (hN : 0 < N) (hcard : ∀ i : Fin 3, N + 1 ≤ Fintype.card (X i)) :
    ((eventuallyNCyclicSet X N).card : ℤ) =
      ((N ! : ℤ) ^ 3 / (N : ℤ)) *
        (∏ i : Fin 3,
          ((Fintype.card (X i)).choose N : ℤ) *
            (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin 3, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin 3, ((Fintype.card (X j) : ℤ) - N)) :=
  card_eventuallyNCyclicSet_geometric X hN hcard

/-- Specialization of `ecNPoly_eq_multisymm` to `N = 1`, recovering the eventually constant
multisymmetric generating polynomial `ecPoly X` when every component has cardinality `≥ 2`. -/
theorem ecPoly_eq_multisymm_of_one {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hcard : ∀ i : Fin k, 2 ≤ Fintype.card (X i)) :
    ecPoly X =
      (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - 2)) *
        (∏ j : Fin k, compEsymm X j ℤ 1 ^ 2 - (2 : ℤ) ^ k * ∏ j : Fin k, compEsymm X j ℤ 2) := by
  rw [ecPoly_eq_ecNPoly_one, ecNPoly_eq_multisymm X Nat.one_pos hcard]
  have h1 : (↑(((1 : ℕ)! : ℤ) ^ k / ((1 : ℕ) : ℤ)) : MvPolynomial (Σ l, X l) ℤ) = 1 := by
    norm_num
  have h2 : (((1 : ℕ) : ℤ) + 1 : MvPolynomial (Σ l, X l) ℤ) = ((2 : ℤ) : MvPolynomial _ ℤ) := by
    norm_num
  rw [h1, one_mul]
  simp_rw [← sq]
  congr 1
  rw [h2]

/-- Specialization of `card_eventuallyNCyclicSet_algebraic_mul` to `N = 1`, recovering the
eventually constant cardinality formula whenever every component is nonempty. -/
theorem card_eventuallyConstantSet_of_one {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hcard : ∀ i : Fin k, 1 ≤ Fintype.card (X i)) :
    (eventuallyConstantSet X).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - 1)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - 1)) := by
  have h := card_eventuallyNCyclicSet_algebraic_mul X Nat.one_pos hcard
  simp only [one_mul, Nat.div_self (Nat.factorial_pos _), mul_one] at h
  rwa [eventuallyConstantSet_eq_one]

/-- Component family `X_0 = Fin 4`, `X_1 = Fin 5` for the right-hand `fig_00015` example. -/
abbrev fig00015RightX (i : Fin 2) : Type :=
  Fin (if i = 0 then 4 else 5)

/-- Explicit cyclic pair `(f, g)` depicted on the right of `fig_00015` (`x_1 ↦ y_2 ↦ x_3 ↦ y_4 ↦
x_2 ↦ y_3 ↦ x_1`, with tails `x_4 ↦ y_5 ↦ x_2` and `y_1 ↦ x_1`). -/
def fig00015RightTuple : CyclicTuple fig00015RightX
  | ⟨0, _⟩ => ![1, 2, 3, 4]
  | ⟨1, _⟩ => ![0, 2, 0, 1, 1]

/-- Definitional values of `fig00015RightTuple` on component `0` and component `1`. -/
theorem fig00015RightTuple_def :
    fig00015RightTuple 0 = ![1, 2, 3, 4] ∧ fig00015RightTuple 1 = ![0, 2, 0, 1, 1] :=
  ⟨rfl, rfl⟩

/-- Concrete witness from the right-hand diagram of `fig_00015`: `k = 2`, `N = 3`, `|X_0| = 4`,
`|X_1| = 5` belongs to `eventuallyNCyclicSet fig00015RightX 3`. -/
theorem fig00015_right_witness :
    fig00015RightTuple ∈ eventuallyNCyclicSet fig00015RightX 3 ∧
      Fintype.card (fig00015RightX 0) = 4 ∧ Fintype.card (fig00015RightX 1) = 5 := by
  refine ⟨(mem_eventuallyNCyclicSet 3 _).mpr ?_, by simp, by simp⟩
  have hcomp : ∀ x : Fin 4, compFirst fig00015RightTuple x = ![2, 0, 1, 1] x := by
    intro x
    have hs := sigma_compFirst fig00015RightTuple x
    rw [Function.iterate_succ_apply' (toEndo fig00015RightTuple) 1,
      Function.iterate_one, toEndo_apply, toEndo_apply, fig00015RightTuple_def.1] at hs
    dsimp only at hs
    rw [show (0 : Fin 2) + 1 = 1 from rfl, fig00015RightTuple_def.2] at hs
    have heq : compFirst fig00015RightTuple x = ![0, 2, 0, 1, 1] (![1, 2, 3, 4] x) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    rw [heq]
    fin_cases x <;> rfl
  let U₀ : Finset (Fin 4) := {0, 1, 2}
  have hU₀_img : U₀.image (compFirst fig00015RightTuple) = U₀ := by
    ext y
    simp only [U₀, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp [hcomp]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, Or.inr (Or.inl rfl), hcomp 1⟩
      · exact ⟨2, Or.inr (Or.inr rfl), hcomp 2⟩
      · exact ⟨0, Or.inl rfl, hcomp 0⟩
  have himg1 : Finset.univ.image (compFirst fig00015RightTuple) = U₀ := by
    ext y
    simp only [U₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x <;> simp [hcomp]
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, hcomp 1⟩
      · exact ⟨2, hcomp 2⟩
      · exact ⟨0, hcomp 0⟩
  have hstab : ∀ r ≥ 1, Finset.univ.image ((compFirst fig00015RightTuple)^[r]) = U₀ := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
    induction d with
    | zero => simpa using himg1
    | succ d ih =>
      rw [Function.iterate_succ', ← Finset.image_image, ih (by omega), hU₀_img]
  let σ : Equiv.Perm U₀ :=
    { toFun := fun x ↦ ⟨compFirst fig00015RightTuple x.1, by
        rcases x with ⟨x, hx⟩; fin_cases x <;> simp [U₀, hcomp] at hx ⊢⟩
      invFun := fun x ↦ ⟨![1, 2, 0, 0] x.1, by
        rcases x with ⟨x, hx⟩; fin_cases x <;> simp [U₀] at hx ⊢⟩
      left_inv := fun x ↦ Subtype.ext (by
        rcases x with ⟨x, hx⟩; fin_cases x <;> simp [U₀, hcomp] at hx ⊢)
      right_inv := fun x ↦ Subtype.ext (by
        rcases x with ⟨x, hx⟩; fin_cases x <;> simp [U₀, hcomp] at hx ⊢) }
  have hsame : ∀ y : U₀, σ.SameCycle ⟨0, by simp [U₀]⟩ y := by
    rintro ⟨y, hy⟩
    simp only [U₀, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · refine ⟨2, Subtype.ext ?_⟩
      change (σ (σ ⟨0, by simp [U₀]⟩)).1 = 1
      simp [σ, hcomp]
    · refine ⟨1, Subtype.ext ?_⟩
      change (σ ⟨0, by simp [U₀]⟩).1 = 2
      simp [σ, hcomp]
  have hcardU₀ : Fintype.card U₀ = 3 := by decide
  rw [isEventuallyNCyclic_def]
  refine ⟨by norm_num, U₀, by decide, 1, hstab, σ, fun _ ↦ rfl, ?_⟩
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle σ hsame, hcardU₀]

end ExamplesAndWitness

end Papers.arxiv_2604_16255
