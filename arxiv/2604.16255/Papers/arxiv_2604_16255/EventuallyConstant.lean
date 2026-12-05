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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2604_16255.FunctionalCyclic
public import Papers.arxiv_2604_16255.MatrixTreeCalc

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Ring

/-!
# Multisymmetric Polynomials and Enumeration of Eventually Constant Cyclic Tuples

Establishes the choice-set decomposition, multisymmetric generating-polynomial formula
(`ecPoly_eq_multisymm`), boundary reduction when some component has cardinality `1`, cardinality
formula (`card_eventuallyConstantSet`), uniform probability exact expression and asymptotics
(`uniformECProb_eq`, `uniformECProb_isBigO`, `uniformECProb_tendsto_of_one_le`,
`uniformECProb_tendsto_of_two_le`, `uniformECProb_proportional_tendsto`), and the `k = 2, 3`
specializations together with concrete witnesses from Figures 1 and 2.

## Main declarations

- `Papers.arxiv_2604_16255.oneChoiceSetsEquivPi`,
  `Papers.arxiv_2604_16255.functionalWithCyclicOn_subset_eventuallyConstantSet`,
  `Papers.arxiv_2604_16255.eventuallyConstantSet_eq_biUnion`,
  `Papers.arxiv_2604_16255.sum_tupleWeight_functionalWithCyclicOn_one`
- `Papers.arxiv_2604_16255.sum_choiceSets_prod_compEsymm_one`,
  `Papers.arxiv_2604_16255.sum_choiceSets_prod_compl_compEsymm_one`,
  `Papers.arxiv_2604_16255.ecPoly_eq_multisymm`
- `Papers.arxiv_2604_16255.eventuallyConstantSet_eq_univ_of_exists_card_one`,
  `Papers.arxiv_2604_16255.prod_compEsymm_two_eq_zero_of_exists_card_one`,
  `Papers.arxiv_2604_16255.ecPoly_eq_of_exists_card_one`
- `Papers.arxiv_2604_16255.card_eventuallyConstantSet`,
  `Papers.arxiv_2604_16255.card_functionalWithCyclicOn_one_of_isChoiceSet`,
  `Papers.arxiv_2604_16255.card_uniform_eventuallyConstantSet`
- `Papers.arxiv_2604_16255.uniformECProb`, `Papers.arxiv_2604_16255.uniformECProb_def`,
  `Papers.arxiv_2604_16255.uniformECProb_eq`,
  `Papers.arxiv_2604_16255.uniformECProb_isBigO`,
  `Papers.arxiv_2604_16255.uniformECProb_tendsto_of_one_le`,
  `Papers.arxiv_2604_16255.uniformECProb_tendsto_of_two_le`,
  `Papers.arxiv_2604_16255.uniformECProb_proportional_tendsto`
- `Papers.arxiv_2604_16255.ecPoly_k2`, `Papers.arxiv_2604_16255.card_ec_k2`,
  `Papers.arxiv_2604_16255.ecPoly_k3`, `Papers.arxiv_2604_16255.card_ec_k3`,
  `Papers.arxiv_2604_16255.fig00001RightX`, `Papers.arxiv_2604_16255.fig00001RightTuple`,
  `Papers.arxiv_2604_16255.fig00001_right_witness`,
  `Papers.arxiv_2604_16255.fig00002RightX`, `Papers.arxiv_2604_16255.fig00002RightTuple`,
  `Papers.arxiv_2604_16255.fig00002_right_witness`

## Source correspondence

`main.tex` (`arXiv:2604.16255`):
- §1 (`L352–364`, `L388–398`, `L402–404`) and §3.1–§3.4 (`L732–825`, `L899–901`, `L908–1043`,
  excluding representation-theoretic reformulations) and `fig_00001.tex`, `fig_00002.tex`.

## Formalization Notes

None in §3.1–§3.4 (the formula `ecPoly_eq_multisymm` uses natural-number exponents requiring
`∀ i, 2 ≤ |X i|`, while Remark `L899–901` handles `∃ j, |X j| = 1`; `card_eventuallyConstantSet`
unifies both regimes for all `∀ i, 1 ≤ |X i|`).
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2604_16255

section ChoiceSetDecomposition

private lemma compSlice_singleton_map {k : ℕ} {X : Fin k → Type*} (u : ∀ i : Fin k, X i)
    (i : Fin k) :
    compSlice ((Finset.univ : Finset (Fin k)).map
      ⟨fun j ↦ (⟨j, u j⟩ : Σ l, X l), fun _ _ h ↦ congrArg Sigma.fst h⟩) i = {u i} := by
  ext x
  simp only [mem_compSlice, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj⟩
    obtain rfl : j = i := congrArg Sigma.fst hj
    exact eq_of_heq (Sigma.mk.inj_iff.mp hj).2.symm
  · intro hx
    exact ⟨i, by subst hx; rfl⟩

private def piToChoiceSet {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (u : ∀ i : Fin k, X i) : ↥(nChoiceSets X 1) :=
  ⟨(Finset.univ : Finset (Fin k)).map
    ⟨fun i ↦ (⟨i, u i⟩ : Σ l, X l), fun _ _ h ↦ congrArg Sigma.fst h⟩,
    (mem_nChoiceSets 1 _).mpr ((isNChoiceSet_def 1 _).mpr fun i ↦ by
      rw [compSlice_singleton_map, Finset.card_singleton])⟩

/-- Canonical equivalence identifying $1$-choice sets `U ∈ nChoiceSets X 1` with componentwise
choice tuples `∀ i : Fin k, X i`. -/
noncomputable def oneChoiceSetsEquivPi {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)] :
    ↥(nChoiceSets X 1) ≃ ∀ i : Fin k, X i where
  toFun U i :=
    Classical.choose (Finset.card_eq_one.mp ((isNChoiceSet_def 1 U.1).mp
      ((mem_nChoiceSets 1 U.1).mp U.2) i))
  invFun := piToChoiceSet X
  left_inv U := Subtype.ext <| Finset.ext fun ⟨i, x⟩ ↦ by
    have hslice := Classical.choose_spec (Finset.card_eq_one.mp
      ((isNChoiceSet_def 1 U.1).mp ((mem_nChoiceSets 1 U.1).mp U.2) i))
    change (⟨i, x⟩ : Σ l, X l) ∈ (piToChoiceSet X _).1 ↔ ⟨i, x⟩ ∈ U.1
    rw [← mem_compSlice U.1 i x, hslice, Finset.mem_singleton]
    simp only [piToChoiceSet, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      obtain rfl : j = i := congrArg Sigma.fst hj
      exact eq_of_heq (Sigma.mk.inj_iff.mp hj).2.symm
    · intro hx
      exact ⟨i, congrArg (Sigma.mk i) hx.symm⟩
  right_inv u := funext fun i ↦ by
    have hslice := Classical.choose_spec (Finset.card_eq_one.mp
      ((isNChoiceSet_def 1 (piToChoiceSet X u).1).mp
        ((mem_nChoiceSets 1 _).mp (piToChoiceSet X u).2) i))
    have hmap : compSlice (piToChoiceSet X u).1 i = {u i} := compSlice_singleton_map u i
    exact Finset.singleton_injective (hslice.symm.trans hmap)

@[simp]
theorem compSlice_oneChoiceSetsEquivPi_symm {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (u : ∀ i : Fin k, X i) (i : Fin k) :
    compSlice ((oneChoiceSetsEquivPi X).symm u).1 i = {u i} :=
  compSlice_singleton_map u i

@[simp]
theorem mem_oneChoiceSetsEquivPi_symm {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (u : ∀ i : Fin k, X i) (i : Fin k) (x : X i) :
    (⟨i, x⟩ : Σ l, X l) ∈ ((oneChoiceSetsEquivPi X).symm u).1 ↔ x = u i := by
  rw [← mem_compSlice, compSlice_oneChoiceSetsEquivPi_symm, Finset.mem_singleton]

theorem compSlice_oneChoiceSetsEquivPi_apply {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (U : ↥(nChoiceSets X 1)) (i : Fin k) :
    compSlice U.1 i = {oneChoiceSetsEquivPi X U i} := by
  have h : ((oneChoiceSetsEquivPi X).symm (oneChoiceSetsEquivPi X U)).1 = U.1 :=
    congrArg Subtype.val ((oneChoiceSetsEquivPi X).symm_apply_apply U)
  rw [← h, compSlice_oneChoiceSetsEquivPi_symm]

@[simp]
theorem prod_oneChoiceSetsEquivPi_symm {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {R : Type*} [CommMonoid R] (f : (Σ i : Fin k, X i) → R) (u : ∀ i : Fin k, X i) :
    ∏ v ∈ ((oneChoiceSetsEquivPi X).symm u).1, f v = ∏ i : Fin k, f ⟨i, u i⟩ := by
  change ∏ v ∈ (Finset.univ : Finset (Fin k)).map _, f v = _
  rw [Finset.prod_map]
  rfl

private theorem cyclicNSubgraphsOn_one_eq_cyclicSubgraphsOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet 1 U) :
    cyclicNSubgraphsOn X 1 U = cyclicSubgraphsOn X U := by
  refine Finset.eq_of_subset_of_card_le (cyclicNSubgraphsOn_subset X 1 U) ?_
  rw [card_cyclicNSubgraphsOn_one X hU, card_cyclicSubgraphsOn_of_isNChoiceSet X hU,
    Nat.factorial_one, one_pow]

/-- Every `f ∈ functionalWithCyclicOn X U` for a $1$-choice set `U` is eventually constant. -/
theorem functionalWithCyclicOn_subset_eventuallyConstantSet {k : ℕ} [NeZero k]
    (X : Fin k → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet 1 U) :
    functionalWithCyclicOn X U ⊆ eventuallyConstantSet X := by
  intro f hf
  rw [eventuallyConstantSet_eq_one, eventuallyNCyclicSet_eq_biUnion]
  refine Finset.mem_biUnion.mpr ⟨U, (mem_nChoiceSets 1 U).mpr hU, Finset.mem_filter.mpr ⟨hf, ?_⟩⟩
  rw [cyclicNSubgraphsOn_one_eq_cyclicSubgraphsOn X hU,
    ← (mem_functionalWithCyclicOn U f).mp hf]
  exact functional_cyclicPart_mem f

/-- Disjoint partition of `eventuallyConstantSet X` over $1$-choice sets
(`Lemma EC cycle lemma`). -/
theorem eventuallyConstantSet_eq_biUnion {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    eventuallyConstantSet X = (nChoiceSets X 1).biUnion fun U ↦ functionalWithCyclicOn X U := by
  rw [eventuallyConstantSet_eq_one, eventuallyNCyclicSet_eq_biUnion]
  refine Finset.biUnion_congr rfl fun U hU ↦ ?_
  rw [cyclicNSubgraphsOn_one_eq_cyclicSubgraphsOn X ((mem_nChoiceSets 1 U).mp hU)]
  ext f
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hf
  rw [← (mem_functionalWithCyclicOn U f).mp hf]
  exact functional_cyclicPart_mem f

/-- Weight of `functionalWithCyclicOn X U` for a $1$-choice set `U` (`eq (DU weight)`). -/
theorem sum_tupleWeight_functionalWithCyclicOn_one {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {U : Finset (Σ i : Fin k, X i)}
    (hU : IsNChoiceSet 1 U) (hcard : ∀ i : Fin k, 2 ≤ Fintype.card (X i)) :
    ∑ f ∈ functionalWithCyclicOn X U, tupleWeight X MvPolynomial.X f =
      (∏ u ∈ U, MvPolynomial.X u) *
        (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - 2)) *
          (∏ j : Fin k, compEsymm X j ℤ 1 -
            ∏ j : Fin k, compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1) := by
  have hfilt : (functionalWithCyclicOn X U).filter
      (fun f ↦ cyclicPart X (tupleEdges f) ∈ cyclicNSubgraphsOn X 1 U) =
      functionalWithCyclicOn X U := by
    rw [cyclicNSubgraphsOn_one_eq_cyclicSubgraphsOn X hU]
    ext f
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hf
    rw [← (mem_functionalWithCyclicOn U f).mp hf]
    exact functional_cyclicPart_mem f
  rw [← hfilt, sum_tupleWeight_functionalWithCyclicOn_subset MvPolynomial.X U
    (cyclicNSubgraphsOn_subset X 1 U), card_cyclicNSubgraphsOn_one X hU, Nat.cast_one, one_mul,
    sum_digraphWeight_rootedForestsOn_of_isNChoiceSet X hU (fun i ↦ hcard i), mul_assoc]

/-- First distributivity reduction over $1$-choice sets (`L813–816`, `L822`). -/
theorem sum_choiceSets_prod_compEsymm_one {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)] :
    ∑ U ∈ nChoiceSets X 1,
        (∏ v ∈ U, MvPolynomial.X v) * ∏ j : Fin k, compEsymm X j ℤ 1 =
      ∏ j : Fin k, compEsymm X j ℤ 1 ^ 2 := by
  have heq := Fintype.sum_equiv (oneChoiceSetsEquivPi X).symm
    (fun u ↦ (∏ i : Fin k, MvPolynomial.X ⟨i, u i⟩) * ∏ j : Fin k, compEsymm X j ℤ 1)
    (fun U ↦ (∏ v ∈ U.1, MvPolynomial.X v) * ∏ j : Fin k, compEsymm X j ℤ 1)
    (fun u ↦ by simp)
  rw [← Finset.sum_coe_sort, ← heq]
  simp_rw [← Finset.prod_mul_distrib]
  have hp := Fintype.prod_sum
    (fun (j : Fin k) (u : X j) ↦
      (MvPolynomial.X ⟨j, u⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ) * compEsymm X j ℤ 1)
  rw [← hp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← compEsymm_one, sq]

private lemma sum_compl_compEsymm_single {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (i : Fin k) :
    ∑ u : X i, MvPolynomial.X ⟨i, u⟩ * compSubsetEsymm (Finset.univ \ {u}) ℤ 1 =
      2 * compEsymm X i ℤ 2 := by
  classical
  have hlhs :
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : X i × X i ↦ p.1 ≠ p.2),
          (MvPolynomial.X ⟨i, p.1⟩ * MvPolynomial.X ⟨i, p.2⟩ : MvPolynomial (Σ l, X l) ℤ) =
        ∑ u : X i, MvPolynomial.X ⟨i, u⟩ * compSubsetEsymm (Finset.univ \ {u}) ℤ 1 := by
    rw [Finset.sum_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
    simp_rw [compSubsetEsymm_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
    simp [eq_comm]
  rw [← hlhs, compEsymm_def, compSubsetEsymm_eq_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : X i × X i ↦ ({p.1, p.2} : Finset (X i)))
    (fun p hp ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair (Finset.mem_filter.mp hp).2⟩)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
  have hfib : ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : X i × X i ↦ p.1 ≠ p.2)).filter
        (fun p : X i × X i ↦ ({p.1, p.2} : Finset (X i)) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, hset⟩
      have hu : u = a ∨ u = b := by
        have : u ∈ ({a, b} : Finset (X i)) := hset ▸ Finset.mem_insert_self u {v}
        simpa using this
      have hv : v = a ∨ v = b := by
        have : v ∈ ({a, b} : Finset (X i)) := hset ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self v)
        simpa using this
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huv
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp [h1, h2, hab]
      · simp [h1, h2, hab.symm, Finset.pair_comm]
  rw [hfib, Finset.sum_pair (by intro h; exact hab (Prod.ext_iff.mp h).1)]
  dsimp only
  rw [Finset.prod_pair hab]
  ring

/-- Second distributivity reduction over $1$-choice sets (`L817–823`). -/
theorem sum_choiceSets_prod_compl_compEsymm_one {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    ∑ U ∈ nChoiceSets X 1,
        (∏ v ∈ U, MvPolynomial.X v) *
          ∏ j : Fin k, compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1 =
      2 ^ k * ∏ j : Fin k, compEsymm X j ℤ 2 := by
  have heq := Fintype.sum_equiv (oneChoiceSetsEquivPi X).symm
    (fun u ↦ (∏ i : Fin k, MvPolynomial.X ⟨i, u i⟩) *
      ∏ j : Fin k, compSubsetEsymm (Finset.univ \ {u j}) ℤ 1)
    (fun U ↦ (∏ v ∈ U.1, MvPolynomial.X v) *
      ∏ j : Fin k, compSubsetEsymm (Finset.univ \ compSlice U.1 j) ℤ 1)
    (fun u ↦ by simp)
  rw [← Finset.sum_coe_sort, ← heq]
  simp_rw [← Finset.prod_mul_distrib]
  have hp := Fintype.prod_sum
    (fun (j : Fin k) (u : X j) ↦
      (MvPolynomial.X ⟨j, u⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ) *
        compSubsetEsymm (Finset.univ \ {u}) ℤ 1)
  rw [← hp]
  simp_rw [sum_compl_compEsymm_single, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Theorem (`EC weight theorem`)** (`L789–800`, `L352–364`): weighted enumeration of all
eventually constant $k$-tuples on `X` when every component has cardinality at least `2`. -/
theorem ecPoly_eq_multisymm {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hcard : ∀ i : Fin k, 2 ≤ Fintype.card (X i)) :
    ecPoly X =
      (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - 2)) *
        (∏ j : Fin k, compEsymm X j ℤ 1 ^ 2 - 2 ^ k * ∏ j : Fin k, compEsymm X j ℤ 2) := by
  rw [ecPoly_eq_sum_choiceSets]
  have hterm :
      (∑ U ∈ nChoiceSets X 1,
        (∏ u ∈ U, MvPolynomial.X u) *
          ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F) =
      (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - 2)) *
        (∑ U ∈ nChoiceSets X 1,
          ((∏ u ∈ U, MvPolynomial.X u) * ∏ j : Fin k, compEsymm X j ℤ 1 -
            (∏ u ∈ U, MvPolynomial.X u) *
              ∏ j : Fin k, compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [sum_digraphWeight_rootedForestsOn_of_isNChoiceSet X ((mem_nChoiceSets 1 U).mp hU)
      (fun i ↦ hcard i), ← mul_assoc, mul_comm (∏ u ∈ U, MvPolynomial.X u),
      mul_assoc, mul_sub]
  rw [hterm, Finset.sum_sub_distrib, sum_choiceSets_prod_compEsymm_one,
    sum_choiceSets_prod_compl_compEsymm_one]

end ChoiceSetDecomposition

section BoundaryCardOne

/-- Remark (`L899–901`): if all components are nonempty and some component has cardinality `1`,
then every cyclic $k$-tuple is eventually constant. -/
theorem eventuallyConstantSet_eq_univ_of_exists_card_one {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i))
    (hj : ∃ j : Fin k, Fintype.card (X j) = 1) :
    eventuallyConstantSet X = Finset.univ := by
  obtain ⟨j, hj1⟩ := hj
  have hsub : Subsingleton (X j) := Fintype.card_le_one_iff_subsingleton.mp hj1.le
  obtain ⟨x₀⟩ : Nonempty (X 0) := Fintype.card_pos_iff.mp (hne 0)
  ext f
  simp only [mem_eventuallyConstantSet, Finset.mem_univ, iff_true, isEventuallyConstant_def]
  refine ⟨1, compFirst f x₀, fun x ↦ ?_⟩
  rw [Function.iterate_one]
  have hmid : (toEndo f)^[j.1] ⟨0, x⟩ = (toEndo f)^[j.1] ⟨0, x₀⟩ := by
    have ha : ((toEndo f)^[j.1] ⟨0, x⟩).1 = j := by
      rw [toEndo_iterate_fst, zero_add, Fin.ofNat_val_eq_self]
    have hb : ((toEndo f)^[j.1] ⟨0, x₀⟩).1 = j := by
      rw [toEndo_iterate_fst, zero_add, Fin.ofNat_val_eq_self]
    let y : X j := cast (congrArg X ha) ((toEndo f)^[j.1] ⟨0, x⟩).2
    let y₀ : X j := cast (congrArg X hb) ((toEndo f)^[j.1] ⟨0, x₀⟩).2
    have hy : y = y₀ := @Subsingleton.elim (X j) hsub y y₀
    exact Sigma.ext (ha.trans hb.symm)
      ((cast_heq _ _).symm.trans ((heq_of_eq hy).trans (cast_heq _ _)))
  have hk : (toEndo f)^[k] ⟨0, x⟩ = (toEndo f)^[k] ⟨0, x₀⟩ :=
    calc (toEndo f)^[k] ⟨0, x⟩
      _ = (toEndo f)^[k - j.1 + j.1] ⟨0, x⟩ := by rw [Nat.sub_add_cancel j.2.le]
      _ = (toEndo f)^[k - j.1] ((toEndo f)^[j.1] ⟨0, x⟩) :=
        Function.iterate_add_apply (toEndo f) (k - j.1) j.1 ⟨0, x⟩
      _ = (toEndo f)^[k - j.1] ((toEndo f)^[j.1] ⟨0, x₀⟩) := by rw [hmid]
      _ = (toEndo f)^[k - j.1 + j.1] ⟨0, x₀⟩ :=
        (Function.iterate_add_apply (toEndo f) (k - j.1) j.1 ⟨0, x₀⟩).symm
      _ = (toEndo f)^[k] ⟨0, x₀⟩ := by rw [Nat.sub_add_cancel j.2.le]
  rw [← sigma_compFirst, ← sigma_compFirst] at hk
  exact eq_of_heq (Sigma.mk.inj_iff.mp hk).2

/-- Remark (`L899–901`): if some component has cardinality `1`, then the product of degree-`2`
component elementary symmetric polynomials vanishes. -/
theorem prod_compEsymm_two_eq_zero_of_exists_card_one {k : ℕ} (X : Fin k → Type*)
    [∀ i, Fintype (X i)] (hj : ∃ j : Fin k, Fintype.card (X j) = 1) :
    ∏ i : Fin k, compEsymm X i ℤ 2 = 0 := by
  obtain ⟨j, hj1⟩ := hj
  exact Finset.prod_eq_zero (Finset.mem_univ j) (compEsymm_eq_zero_of_lt X j ℤ (by omega))

/-- Remark (`L899–901`): if all components are nonempty and some component has cardinality `1`,
then `ecPoly X = ∏ i, e_1(X_i)^{|X_{i-1}|}`. -/
theorem ecPoly_eq_of_exists_card_one {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i))
    (hj : ∃ j : Fin k, Fintype.card (X j) = 1) :
    ecPoly X = ∏ i : Fin k, compEsymm X i ℤ 1 ^ Fintype.card (X (i - 1)) := by
  rw [ecPoly_def, eventuallyConstantSet_eq_univ_of_exists_card_one X hne hj]
  simp_rw [tupleWeight_def]
  have hprod :
      (∏ i : Fin k, ∑ g : X i → X (i + 1),
        ∏ v : X i, (MvPolynomial.X ⟨i + 1, g v⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ)) =
        ∑ f : CyclicTuple X,
          ∏ i : Fin k, ∏ v : X i,
            (MvPolynomial.X ⟨i + 1, f i v⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ) :=
    Fintype.prod_sum (fun (i : Fin k) (g : X i → X (i + 1)) ↦
      ∏ v : X i, (MvPolynomial.X ⟨i + 1, g v⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ))
  rw [← hprod]
  have hcomp (i : Fin k) :
      (∑ g : X i → X (i + 1),
        ∏ v : X i, (MvPolynomial.X ⟨i + 1, g v⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ)) =
        compEsymm X (i + 1) ℤ 1 ^ Fintype.card (X i) := by
    rw [← Fintype.prod_sum (fun (_ : X i) (w : X (i + 1)) ↦
        (MvPolynomial.X ⟨i + 1, w⟩ : MvPolynomial (Σ l : Fin k, X l) ℤ)),
      Finset.prod_const, Finset.card_univ, compEsymm_one]
  simp_rw [hcomp]
  have hshift := Equiv.prod_comp (Equiv.addRight (1 : Fin k))
    (fun i : Fin k ↦ compEsymm X i ℤ 1 ^ Fintype.card (X (i - 1)))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at hshift
  exact hshift

end BoundaryCardOne

section CardinalityAndAsymptotics

/-- **Proposition (`EC Cardinality`)** (`L913–922`, `L388–398`): cardinality of
`eventuallyConstantSet X` for arbitrary nonempty finite components `X_i`. -/
theorem card_eventuallyConstantSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i)) :
    ((eventuallyConstantSet X).card : ℤ) =
      (∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - 1)) *
        (∏ j : Fin k, (Fintype.card (X j) : ℤ) -
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - 1)) := by
  rw [← eval_ecPoly_one]
  by_cases h2 : ∀ i : Fin k, 2 ≤ Fintype.card (X i)
  · rw [ecPoly_eq_multisymm X h2]
    simp only [map_mul, map_sub, map_prod, map_pow, map_ofNat, eval_compEsymm_one,
      Nat.choose_one_right]
    have htwo : ∀ j : Fin k,
        (2 : ℤ) * ((Fintype.card (X j)).choose 2 : ℤ) =
          (Fintype.card (X j) : ℤ) * ((Fintype.card (X j) : ℤ) - 1) := fun j ↦ by
      have hc : 2 * (Fintype.card (X j)).choose 2 =
          Fintype.card (X j) * (Fintype.card (X j) - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
      have hj1 : 1 ≤ Fintype.card (X j) := hne j
      zify [hj1] at hc
      exact hc
    have hpow2 : (∏ j : Fin k, (Fintype.card (X j) : ℤ) ^ 2) =
        (∏ j : Fin k, (Fintype.card (X j) : ℤ)) * ∏ j : Fin k, (Fintype.card (X j) : ℤ) := by
      simp_rw [sq, Finset.prod_mul_distrib]
    have h2k : (2 : ℤ) ^ k * ∏ j : Fin k, ((Fintype.card (X j)).choose 2 : ℤ) =
        (∏ j : Fin k, (Fintype.card (X j) : ℤ)) *
          ∏ j : Fin k, ((Fintype.card (X j) : ℤ) - 1) := by
      rw [show (2 : ℤ) ^ k = ∏ _j : Fin k, (2 : ℤ) by simp, ← Finset.prod_mul_distrib]
      simp_rw [htwo, Finset.prod_mul_distrib]
    rw [hpow2, h2k, ← mul_sub, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 2 ≤ Fintype.card (X (i - 1)) := h2 (i - 1)
    rw [← pow_succ, show Fintype.card (X (i - 1)) - 2 + 1 = Fintype.card (X (i - 1)) - 1 by omega]
  · push Not at h2
    obtain ⟨j₀, hj₀⟩ := h2
    have hj1 : Fintype.card (X j₀) = 1 := by have := hne j₀; omega
    rw [ecPoly_eq_of_exists_card_one X hne ⟨j₀, hj1⟩]
    simp only [map_prod, map_pow, eval_compEsymm_one, Nat.choose_one_right]
    have hzero : (∏ j : Fin k, ((Fintype.card (X j) : ℤ) - 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj1])
    rw [hzero, sub_zero, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 1 ≤ Fintype.card (X (i - 1)) := hne (i - 1)
    rw [← pow_succ, Nat.sub_add_cancel hi]

/-- Corollary (`L935–943`): cardinality of eventually constant $k$-tuples stabilizing to a fixed
choice set `U` (`IsNChoiceSet 1 U`) when `∀ i, 2 ≤ |X i|`. -/
theorem card_functionalWithCyclicOn_one_of_isChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {U : Finset (Σ i : Fin k, X i)}
    (hU : IsNChoiceSet 1 U) (hcard : ∀ i : Fin k, 2 ≤ Fintype.card (X i)) :
    (functionalWithCyclicOn X U).card =
      (∏ i : Fin k, Fintype.card (X i) ^ (Fintype.card (X (i - 1)) - 2)) *
        (∏ j : Fin k, Fintype.card (X j) - ∏ j : Fin k, (Fintype.card (X j) - 1)) := by
  have hpart : (eventuallyConstantSet X).card =
      (∏ i : Fin k, Fintype.card (X i)) * (functionalWithCyclicOn X U).card := by
    rw [eventuallyConstantSet_eq_biUnion, Finset.card_biUnion]
    · have hsum : (∑ V ∈ nChoiceSets X 1, (functionalWithCyclicOn X V).card) =
          ∑ _V ∈ nChoiceSets X 1, (functionalWithCyclicOn X U).card :=
        Finset.sum_congr rfl fun V hV ↦
          card_functionalWithCyclicOn_eq_of_isNChoiceSet X ((mem_nChoiceSets 1 V).mp hV) hU
      rw [hsum, Finset.sum_const, smul_eq_mul, card_nChoiceSets]
      simp [Nat.choose_one_right]
    · intro V₁ _ V₂ _ hne
      exact Finset.disjoint_left.mpr fun f h₁ h₂ ↦ hne
        (((mem_functionalWithCyclicOn V₁ f).mp h₁).symm.trans
          ((mem_functionalWithCyclicOn V₂ f).mp h₂))
  have hpos : 0 < ∏ i : Fin k, Fintype.card (X i) :=
    Finset.prod_pos fun i _ ↦ by have := hcard i; omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hpart]
  have hle : (∏ j : Fin k, (Fintype.card (X j) - 1)) ≤ ∏ j : Fin k, Fintype.card (X j) :=
    Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ _
  have hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i) := fun i ↦ by have := hcard i; omega
  have hz := card_eventuallyConstantSet X hne
  zify [hle, fun i ↦ hne i]
  rw [hz]
  have hsplit :
      (∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - 1)) =
        (∏ i : Fin k, (Fintype.card (X i) : ℤ)) *
          ∏ i : Fin k, (Fintype.card (X i) : ℤ) ^ (Fintype.card (X (i - 1)) - 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 2 ≤ Fintype.card (X (i - 1)) := hcard (i - 1)
    rw [← pow_succ',
      show Fintype.card (X (i - 1)) - 2 + 1 = Fintype.card (X (i - 1)) - 1 by omega]
  rw [hsplit, mul_assoc]

/-- Corollary (`Uniform EC Cardinality`, `L945–948`): cardinality of `eventuallyConstantSet` when
all components have equal cardinality `n ≥ 1`. -/
theorem card_uniform_eventuallyConstantSet (k n : ℕ) [NeZero k] (hn : 1 ≤ n) :
    (eventuallyConstantSet (fun _ : Fin k ↦ Fin n)).card =
      n ^ (k * (n - 1)) * (n ^ k - (n - 1) ^ k) := by
  have hle : (n - 1) ^ k ≤ n ^ k := Nat.pow_le_pow_left (Nat.sub_le n 1) k
  zify [hle]
  rw [card_eventuallyConstantSet (fun _ : Fin k ↦ Fin n) (fun _ ↦ by simpa using hn)]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (n - 1) k]
  rw [Nat.cast_sub hn, Nat.cast_one]

/-- Probability `p_k(n)` that a uniformly random cyclic $k$-tuple on `k` sets of size `n` is
eventually constant (`L951`). -/
noncomputable def uniformECProb (k n : ℕ) [NeZero k] : ℝ :=
  ((eventuallyConstantSet (fun _ : Fin k ↦ Fin n)).card : ℝ) /
    ((Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) : ℝ))

/-- Definitional expansion of `uniformECProb`. -/
theorem uniformECProb_def (k n : ℕ) [NeZero k] :
    uniformECProb k n =
      ((eventuallyConstantSet (fun _ : Fin k ↦ Fin n)).card : ℝ) /
        ((Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) : ℝ)) := by
  rfl

/-- Exact probability formula `p_k(n) = 1 - (1 - 1 / n) ^ k` (`L953`). -/
theorem uniformECProb_eq (k : ℕ) [NeZero k] {n : ℕ} (hn : 1 ≤ n) :
    uniformECProb k n = 1 - (1 - 1 / (n : ℝ)) ^ k := by
  have hcard : Fintype.card (CyclicTuple (fun _ : Fin k ↦ Fin n)) = n ^ (k * n) := by
    rw [Fintype.card_pi]
    simp [Fintype.card_fin, ← pow_mul, mul_comm n k]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : (n - 1) ^ k ≤ n ^ k := Nat.pow_le_pow_left (Nat.sub_le n 1) k
  rw [uniformECProb_def, card_uniform_eventuallyConstantSet k n hn, hcard]
  push_cast [hle, hn]
  have hkn : k * n = k * (n - 1) + k := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
  rw [hkn, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hn0), sub_div,
    div_self (pow_ne_zero _ hn0), ← div_pow, sub_div, div_self hn0]

/-- Corollary (`Uniform EC asymptotic`, `L957`, `L402–404`): `p_k(n) = k / n + O(1 / n^2)`. -/
theorem uniformECProb_isBigO (k : ℕ) [NeZero k] :
    (fun n : ℕ ↦ uniformECProb k n - (k : ℝ) / n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
  let C : ℝ := ∑ j ∈ Finset.Ico 2 (k + 1), (k.choose j : ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [uniformECProb_eq k hn]
  set x : ℝ := 1 / (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  have hbin : (1 - x) ^ k = 1 - (k : ℝ) * x +
      ∑ j ∈ Finset.Ico 2 (k + 1), (-x) ^ j * (k.choose j : ℝ) := by
    rw [sub_eq_add_neg, add_comm 1 (-x), add_pow]
    have h01 : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hk := NeZero.pos k
      omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right]
    ring
  have hdiff : 1 - (1 - x) ^ k - (k : ℝ) * x =
      -∑ j ∈ Finset.Ico 2 (k + 1), (-x) ^ j * (k.choose j : ℝ) := by
    rw [hbin]
    ring
  rw [show (k : ℝ) / (n : ℝ) = (k : ℝ) * x by simp [x, div_eq_mul_inv], hdiff, norm_neg,
    Real.norm_eq_abs (1 / (n : ℝ) ^ 2), abs_of_nonneg (by positivity)]
  calc
    ‖∑ j ∈ Finset.Ico 2 (k + 1), (-x) ^ j * (k.choose j : ℝ)‖
      ≤ ∑ j ∈ Finset.Ico 2 (k + 1), ‖(-x) ^ j * (k.choose j : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.Ico 2 (k + 1), x ^ j * (k.choose j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hx0,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j ∈ Finset.Ico 2 (k + 1), x ^ 2 * (k.choose j : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 hj2) (Nat.cast_nonneg _)
    _ = C * (1 / (n : ℝ) ^ 2) := by
      rw [← Finset.mul_sum, mul_comm]
      simp [C, x, one_div, inv_pow]

/-- Remark (`L969`): for any fixed `1 ≤ n`, `p_k(n) → 1` as `k → ∞`. -/
theorem uniformECProb_tendsto_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun k : ℕ ↦ if hk : k = 0 then (1 : ℝ) else
        let _ : NeZero k := ⟨hk⟩
        uniformECProb k n)
      Filter.atTop (nhds 1) := by
  have hbase : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 - 1 / (n : ℝ)) ^ k) Filter.atTop (nhds 1) := by
    have h0 : 0 ≤ 1 - 1 / (n : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity))
    have h1 : 1 - 1 / (n : ℝ) < 1 := sub_lt_self 1 (by positivity)
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim
  refine hbase.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  dsimp only
  split_ifs with h0
  · omega
  · have : NeZero k := ⟨h0⟩
    exact (uniformECProb_eq k hn).symm

/-- Remark (`L969`): for any fixed `2 ≤ n`, `p_k(n) → 1` as `k → ∞`. -/
theorem uniformECProb_tendsto_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun k : ℕ ↦ if hk : k = 0 then (1 : ℝ) else
        let _ : NeZero k := ⟨hk⟩
        uniformECProb k n)
      Filter.atTop (nhds 1) :=
  uniformECProb_tendsto_of_one_le (by omega)

/-- Remark (`L972`): for any positive integer `c`, `p_{c * n}(n) → 1 - exp (-c)` as `n → ∞`. -/
theorem uniformECProb_proportional_tendsto {c : ℕ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero (c * n) := ⟨Nat.mul_ne_zero hc.ne' hn⟩
        uniformECProb (c * n) n)
      Filter.atTop (nhds (1 - Real.exp (-(c : ℝ)))) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n)
      Filter.atTop (nhds (Real.exp (-1))) := by
    simpa only [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1 : ℝ)
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ((1 - 1 / (n : ℝ)) ^ n) ^ c)
      Filter.atTop (nhds ((Real.exp (-1)) ^ c)) :=
    ((continuous_pow c).tendsto (Real.exp (-1))).comp hexp
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / (n : ℝ)) ^ (c * n))
      Filter.atTop (nhds (1 - Real.exp (-(c : ℝ)))) := by
    have hrhs : (Real.exp (-1)) ^ c = Real.exp (-(c : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_neg_one]
    rw [← hrhs]
    simpa only [← pow_mul, mul_comm c] using tendsto_const_nhds.sub hpow
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  split_ifs with h0
  · omega
  · have : NeZero (c * n) := ⟨Nat.mul_ne_zero hc.ne' h0⟩
    exact (uniformECProb_eq (c * n) hn).symm

end CardinalityAndAsymptotics

section ExamplesAndWitnesses

/-- Example `k = 2` (`L988`): multisymmetric generating polynomial for eventually constant
pairs when `2 ≤ |X_0|, |X_1|`. -/
theorem ecPoly_k2 (X : Fin 2 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hcard : ∀ i : Fin 2, 2 ≤ Fintype.card (X i)) :
    ecPoly X =
      compEsymm X 0 ℤ 1 ^ (Fintype.card (X 1) - 2) *
        compEsymm X 1 ℤ 1 ^ (Fintype.card (X 0) - 2) *
          (compEsymm X 0 ℤ 1 ^ 2 * compEsymm X 1 ℤ 1 ^ 2 -
            4 * compEsymm X 0 ℤ 2 * compEsymm X 1 ℤ 2) := by
  rw [ecPoly_eq_multisymm X hcard, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [show (0 - 1 : Fin 2) = 1 from rfl, show (1 - 1 : Fin 2) = 0 from rfl]
  ring

/-- Example `k = 2` (`L1002`): cardinality of eventually constant pairs. -/
theorem card_ec_k2 (X : Fin 2 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hne : ∀ i : Fin 2, 1 ≤ Fintype.card (X i)) :
    (eventuallyConstantSet X).card =
      Fintype.card (X 0) ^ (Fintype.card (X 1) - 1) *
        Fintype.card (X 1) ^ (Fintype.card (X 0) - 1) *
          (Fintype.card (X 0) + Fintype.card (X 1) - 1) := by
  have h1 : 1 ≤ Fintype.card (X 0) + Fintype.card (X 1) := by
    have := hne 0
    omega
  zify [h1]
  rw [card_eventuallyConstantSet X hne, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [show (0 - 1 : Fin 2) = 1 from rfl, show (1 - 1 : Fin 2) = 0 from rfl]
  ring

/-- Example `k = 3` (`L1018`): multisymmetric generating polynomial for eventually constant
triples when `2 ≤ |X_0|, |X_1|, |X_2|`. -/
theorem ecPoly_k3 (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hcard : ∀ i : Fin 3, 2 ≤ Fintype.card (X i)) :
    ecPoly X =
      compEsymm X 0 ℤ 1 ^ (Fintype.card (X 2) - 2) *
        compEsymm X 1 ℤ 1 ^ (Fintype.card (X 0) - 2) *
          compEsymm X 2 ℤ 1 ^ (Fintype.card (X 1) - 2) *
            (∏ i : Fin 3, compEsymm X i ℤ 1 ^ 2 - 8 * ∏ i : Fin 3, compEsymm X i ℤ 2) := by
  rw [ecPoly_eq_multisymm X hcard, Fin.prod_univ_three]
  simp only [show (0 - 1 : Fin 3) = 2 from rfl, show (1 - 1 : Fin 3) = 0 from rfl,
    show (2 - 1 : Fin 3) = 1 from rfl]
  norm_num [mul_assoc]

/-- Example `k = 3` (`L1041`): cardinality of eventually constant triples. -/
theorem card_ec_k3 (X : Fin 3 → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (hne : ∀ i : Fin 3, 1 ≤ Fintype.card (X i)) :
    (eventuallyConstantSet X).card =
      Fintype.card (X 0) ^ (Fintype.card (X 2) - 1) *
        Fintype.card (X 1) ^ (Fintype.card (X 0) - 1) *
          Fintype.card (X 2) ^ (Fintype.card (X 1) - 1) *
            (Fintype.card (X 0) * Fintype.card (X 1) +
              Fintype.card (X 1) * Fintype.card (X 2) +
                Fintype.card (X 2) * Fintype.card (X 0) -
                  (Fintype.card (X 0) + Fintype.card (X 1) + Fintype.card (X 2)) + 1) := by
  have hle :
      Fintype.card (X 0) + Fintype.card (X 1) + Fintype.card (X 2) ≤
        Fintype.card (X 0) * Fintype.card (X 1) +
          Fintype.card (X 1) * Fintype.card (X 2) +
            Fintype.card (X 2) * Fintype.card (X 0) := by
    have h0 := hne 0
    have h1 := hne 1
    have h2 := hne 2
    nlinarith
  zify [hle]
  rw [card_eventuallyConstantSet X hne, Fin.prod_univ_three, Fin.prod_univ_three,
    Fin.prod_univ_three]
  simp only [show (0 - 1 : Fin 3) = 2 from rfl, show (1 - 1 : Fin 3) = 0 from rfl,
    show (2 - 1 : Fin 3) = 1 from rfl]
  ring

/-- Component family `X₀ = Fin 4`, `X₁ = Fin 5` for the right half of `fig_00001`. -/
abbrev fig00001RightX (i : Fin 2) : Type := Fin (![4, 5] i)

/-- Concrete `k = 2`, `(n₀, n₁) = (4, 5)` tuple depicted in the right half of `fig_00001`:
`f = (x₁↦y₂, x₂↦y₃, x₃↦y₄, x₄↦y₅)`, `g = (y₁↦x₁, y₂↦x₃, y₃↦x₂, y₄↦x₂, y₅↦x₂)`. -/
def fig00001RightTuple : CyclicTuple fig00001RightX := fun i ↦
  match i with
  | ⟨0, _⟩ => (![1, 2, 3, 4] : Fin 4 → Fin 5)
  | ⟨1, _⟩ => (![0, 2, 1, 1, 1] : Fin 5 → Fin 4)

/-- Definitional values of `fig00001RightTuple` at component `0`. -/
@[simp]
theorem fig00001RightTuple_zero (x : Fin 4) :
    fig00001RightTuple 0 x = (![1, 2, 3, 4] : Fin 4 → Fin 5) x := by
  rfl

/-- Definitional values of `fig00001RightTuple` at component `1`. -/
@[simp]
theorem fig00001RightTuple_one (y : Fin 5) :
    fig00001RightTuple 1 y = (![0, 2, 1, 1, 1] : Fin 5 → Fin 4) y := by
  rfl

/-- Concrete witness for the right-hand pair in `fig_00001` (`k = 2`, `|X₀| = 4`, `|X₁| = 5`). -/
theorem fig00001_right_witness :
    IsEventuallyConstant fig00001RightTuple ∧
      Fintype.card (fig00001RightX 0) = 4 ∧ Fintype.card (fig00001RightX 1) = 5 := by
  refine ⟨?_, Fintype.card_fin 4, Fintype.card_fin 5⟩
  rw [isEventuallyConstant_def]
  have hcomp (x : fig00001RightX 0) :
      compFirst fig00001RightTuple x = fig00001RightTuple 1 (fig00001RightTuple 0 x) := by
    have hs : (⟨0, compFirst fig00001RightTuple x⟩ : Σ i : Fin 2, fig00001RightX i) =
        ⟨0, fig00001RightTuple 1 (fig00001RightTuple 0 x)⟩ := by
      rw [sigma_compFirst fig00001RightTuple x, Function.iterate_succ_apply',
        Function.iterate_one, toEndo_apply, toEndo_apply]
      rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  refine ⟨3, (1 : Fin 4), fun x ↦ ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
    hcomp, hcomp, hcomp]
  change (fig00001RightTuple 1 (fig00001RightTuple 0
      (fig00001RightTuple 1 (fig00001RightTuple 0
        (fig00001RightTuple 1 (fig00001RightTuple 0 x))))) : Fin 4) = (1 : Fin 4)
  change Fin 4 at x
  rw [fig00001RightTuple_zero, fig00001RightTuple_one, fig00001RightTuple_zero,
    fig00001RightTuple_one, fig00001RightTuple_zero, fig00001RightTuple_one]
  fin_cases x <;> rfl

/-- Component family `X₀ = Fin 4`, `X₁ = Fin 5`, `X₂ = Fin 3` for the right half of
`fig_00002`. -/
abbrev fig00002RightX (i : Fin 3) : Type := Fin (![4, 5, 3] i)

/-- Concrete `k = 3`, `(n₀, n₁, n₂) = (4, 5, 3)` tuple depicted in the right half of `fig_00002`:
`f = (x₁↦y₂, x₂↦y₃, x₃↦y₄, x₄↦y₅)`, `g = (y₁↦z₁, y₂↦z₂, y₃↦z₃, y₄↦z₃, y₅↦z₃)`,
`h = (z₁↦x₃, z₂↦x₄, z₃↦x₄)`. -/
def fig00002RightTuple : CyclicTuple fig00002RightX := fun i ↦
  match i with
  | ⟨0, _⟩ => (![1, 2, 3, 4] : Fin 4 → Fin 5)
  | ⟨1, _⟩ => (![0, 1, 2, 2, 2] : Fin 5 → Fin 3)
  | ⟨2, _⟩ => (![2, 3, 3] : Fin 3 → Fin 4)

/-- Definitional values of `fig00002RightTuple` at component `0`. -/
@[simp]
theorem fig00002RightTuple_zero (x : Fin 4) :
    fig00002RightTuple 0 x = (![1, 2, 3, 4] : Fin 4 → Fin 5) x := by
  rfl

/-- Definitional values of `fig00002RightTuple` at component `1`. -/
@[simp]
theorem fig00002RightTuple_one (y : Fin 5) :
    fig00002RightTuple 1 y = (![0, 1, 2, 2, 2] : Fin 5 → Fin 3) y := by
  rfl

/-- Definitional values of `fig00002RightTuple` at component `2`. -/
@[simp]
theorem fig00002RightTuple_two (z : Fin 3) :
    fig00002RightTuple 2 z = (![2, 3, 3] : Fin 3 → Fin 4) z := by
  rfl

/-- Concrete witness for the right-hand triple in `fig_00002` (`k = 3`, `|X₀| = 4`, `|X₁| = 5`,
`|X₂| = 3`). -/
theorem fig00002_right_witness :
    IsEventuallyConstant fig00002RightTuple ∧
      Fintype.card (fig00002RightX 0) = 4 ∧ Fintype.card (fig00002RightX 1) = 5 ∧
      Fintype.card (fig00002RightX 2) = 3 := by
  refine ⟨?_, Fintype.card_fin 4, Fintype.card_fin 5, Fintype.card_fin 3⟩
  rw [isEventuallyConstant_def]
  have hcomp (x : fig00002RightX 0) :
      compFirst fig00002RightTuple x =
        fig00002RightTuple 2 (fig00002RightTuple 1 (fig00002RightTuple 0 x)) := by
    have hs : (⟨0, compFirst fig00002RightTuple x⟩ : Σ i : Fin 3, fig00002RightX i) =
        ⟨0, fig00002RightTuple 2 (fig00002RightTuple 1 (fig00002RightTuple 0 x))⟩ := by
      rw [sigma_compFirst fig00002RightTuple x, Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_one, toEndo_apply, toEndo_apply,
        toEndo_apply]
      rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  refine ⟨1, (3 : Fin 4), fun x ↦ ?_⟩
  rw [Function.iterate_one, hcomp]
  change (fig00002RightTuple 2 (fig00002RightTuple 1 (fig00002RightTuple 0 x)) : Fin 4) =
    (3 : Fin 4)
  change Fin 4 at x
  rw [fig00002RightTuple_zero, fig00002RightTuple_one, fig00002RightTuple_two]
  fin_cases x <;> rfl

end ExamplesAndWitnesses

end Papers.arxiv_2604_16255
