module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2609_03292.Defs
public import TauCeti.RepresentationTheory.CharacterTable.Table
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.AlternatingFive.Basic
import TauCeti.RepresentationTheory.CharacterTable.Specification

/-!
# Alternating Group $A_5$, Buckminsterfullerene Cayley Graph, and Character Table

This module formalizes the $A_5$ icosahedral symmetry order, the Buckminsterfullerene Cayley
graph decomposition into single and double bonds, the group-algebra Hückel element, and the exact
character table of $A_5$ (Table 2) from George Henderson-Walshe, *The Buckyball Spectrum*
(`arXiv:2609.03292`, `buckyball_collated.tex`, Section 2 and
Section 6 part 1, lines 150–159, 294–301, 316–328). All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **$A_5$ order and generators**: `A5`, `card_alternatingGroup_five`,
  `natCard_alternatingGroup_five`, `a5FiveCycle`, `a5FiveCycleInv`, `a5DoubleTrans`,
  `a5ThreeCycle`, `a5FiveCycleSq` (with evaluations, orders, and relations).
- **Buckminsterfullerene graphs and Hückel element**: `buckySingleGenSet`, `buckyDoubleGenSet`,
  `buckyGenSet`, `buckySingleGraph`, `buckyDoubleGraph`, `buckyGraph`,
  `buckySingleGraph_sup_buckyDoubleGraph`, `buckySingleGraph_buckyDoubleGraph_disjoint`,
  `ftaGenSet_buckySingleGraph`, `ftaGenSet_buckyDoubleGraph`, `ftaGenSet_buckyGraph`,
  `degree_buckySingleGraph`, `degree_buckyDoubleGraph`, `degree_buckyGraph`,
  `buckyHuckelElement`, `sum_ftaGenSet_buckySingleGraph`, `sum_ftaGenSet_buckyDoubleGraph`,
  `sum_ftaGenSet_buckyGraph`, `buckyHuckelElement_eq_ftaGenSet_sum`.
- **Conjugacy classes of $A_5$**: `A5Class`, `a5ClassRep`, `a5ClassSize`, `a5ClassOf`,
  `a5ClassOf_rep`, `isConj_a5ClassRep`, `a5ClassOf_eq_iff`, `a5ClassOf_eq_a5ClassOf_iff`,
  `a5ClassOf_inv`, `card_filter_a5ClassOf`, `a5ClassEquivConjClasses`,
  `card_conjClasses_alternatingGroup_five`.
- **Table 2 character table bridged from `TauCeti`**: `A5Irrep`, `a5IrrepDeg`, `sum_a5IrrepDeg_sq`,
  `a5Table2Value`, `a5Table2Value_id`, `a5IrrepEquiv`, `irreducibleCharacter_a5IrrepEquiv`,
  `characterTable_a5IrrepEquiv`, `characterDegree_a5IrrepEquiv`.

## Source correspondence

Corresponds to `buckyball_collated.tex`:
- Section 2 (`lines 150–159`, Figure 1 `\label{fig:bucky}`): `card_alternatingGroup_five`,
  `buckySingleGraph`, `buckyDoubleGraph`, `buckyGraph`, `degree_buckySingleGraph`,
  `degree_buckyDoubleGraph`, `degree_buckyGraph`.
- Section 6 (`lines 294–301`, Equation (25)): `a5FiveCycle`, `a5FiveCycleInv`, `a5DoubleTrans`,
  `buckyHuckelElement`, `buckyHuckelElement_eq_ftaGenSet_sum`.
- Section 6 (`lines 316–328`, Table 2 `\label{tab:A5 char table}`): `A5Class`, `a5ClassRep`,
  `a5ClassSize`, `a5ClassOf`, `card_filter_a5ClassOf`, `A5Irrep`, `a5IrrepDeg`, `a5Table2Value`,
  `a5IrrepEquiv`, `irreducibleCharacter_a5IrrepEquiv`, `characterDegree_a5IrrepEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open SimpleGraph

/-! ### 1. Order and Generators of `A₅` -/

section A5Generators

/-- Shorthand for the alternating group `A₅ = alternatingGroup (Fin 5)`. -/
abbrev A5 := alternatingGroup (Fin 5)

/-- The alternating group `A₅` has order `60 = 5!/2 = 20 × 3`. -/
theorem card_alternatingGroup_five : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- The `Nat.card` of `A₅` is `60`. -/
theorem natCard_alternatingGroup_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup_five]

/-- The `5`-cycle `z = (1 2 3 4 5)` in `A₅` (0-based: `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0`). -/
@[expose] def a5FiveCycle : alternatingGroup (Fin 5) :=
  ⟨Fin.cycleRange 4, Equiv.Perm.mem_alternatingGroup.mpr (by rw [Fin.sign_cycleRange]; decide)⟩

/-- The inverse `5`-cycle `z⁻¹ = (1 5 4 3 2)` in `A₅` (0-based: `0 ↦ 4 ↦ 3 ↦ 2 ↦ 1 ↦ 0`). -/
@[expose] def a5FiveCycleInv : alternatingGroup (Fin 5) :=
  a5FiveCycle⁻¹

/-- The double transposition `y = (1 2)(3 4)` in `A₅` (0-based: `(0 1)(2 3)`). -/
@[expose] def a5DoubleTrans : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `3`-cycle `x = (1 2 3)` in `A₅` (0-based: `0 ↦ 1 ↦ 2 ↦ 0`). -/
@[expose] def a5ThreeCycle : alternatingGroup (Fin 5) :=
  ⟨Fin.cycleRange 2, Equiv.Perm.mem_alternatingGroup.mpr (by rw [Fin.sign_cycleRange]; decide)⟩

/-- The squared `5`-cycle `z² = (1 3 5 2 4)` in `A₅` (0-based: `0 ↦ 2 ↦ 4 ↦ 1 ↦ 3 ↦ 0`). -/
@[expose] def a5FiveCycleSq : alternatingGroup (Fin 5) :=
  a5FiveCycle ^ 2

/-- Definitional expansion of `a5FiveCycleInv`. -/
theorem a5FiveCycleInv_def : a5FiveCycleInv = a5FiveCycle⁻¹ := by rfl

/-- Definitional expansion of `a5FiveCycleSq`. -/
theorem a5FiveCycleSq_def : a5FiveCycleSq = a5FiveCycle ^ 2 := by rfl

/-- Action of `a5FiveCycle` on `Fin 5`, realizing `(1 2 3 4 5)`. -/
theorem a5FiveCycle_apply :
    (a5FiveCycle : Equiv.Perm (Fin 5)) 0 = 1 ∧ (a5FiveCycle : Equiv.Perm (Fin 5)) 1 = 2 ∧
      (a5FiveCycle : Equiv.Perm (Fin 5)) 2 = 3 ∧ (a5FiveCycle : Equiv.Perm (Fin 5)) 3 = 4 ∧
      (a5FiveCycle : Equiv.Perm (Fin 5)) 4 = 0 := by
  decide

/-- Action of `a5FiveCycleInv` on `Fin 5`, realizing `(1 5 4 3 2)`. -/
theorem a5FiveCycleInv_apply :
    (a5FiveCycleInv : Equiv.Perm (Fin 5)) 0 = 4 ∧ (a5FiveCycleInv : Equiv.Perm (Fin 5)) 4 = 3 ∧
      (a5FiveCycleInv : Equiv.Perm (Fin 5)) 3 = 2 ∧ (a5FiveCycleInv : Equiv.Perm (Fin 5)) 2 = 1 ∧
      (a5FiveCycleInv : Equiv.Perm (Fin 5)) 1 = 0 := by
  decide

/-- Action of `a5DoubleTrans` on `Fin 5`, realizing `(1 2)(3 4)`. -/
theorem a5DoubleTrans_apply :
    (a5DoubleTrans : Equiv.Perm (Fin 5)) 0 = 1 ∧ (a5DoubleTrans : Equiv.Perm (Fin 5)) 1 = 0 ∧
      (a5DoubleTrans : Equiv.Perm (Fin 5)) 2 = 3 ∧ (a5DoubleTrans : Equiv.Perm (Fin 5)) 3 = 2 ∧
      (a5DoubleTrans : Equiv.Perm (Fin 5)) 4 = 4 := by
  decide

/-- Action of `a5ThreeCycle` on `Fin 5`, realizing `(1 2 3)`. -/
theorem a5ThreeCycle_apply :
    (a5ThreeCycle : Equiv.Perm (Fin 5)) 0 = 1 ∧ (a5ThreeCycle : Equiv.Perm (Fin 5)) 1 = 2 ∧
      (a5ThreeCycle : Equiv.Perm (Fin 5)) 2 = 0 ∧ (a5ThreeCycle : Equiv.Perm (Fin 5)) 3 = 3 ∧
      (a5ThreeCycle : Equiv.Perm (Fin 5)) 4 = 4 := by
  decide

/-- Action of `a5FiveCycleSq` on `Fin 5`, realizing `(1 3 5 2 4)`. -/
theorem a5FiveCycleSq_apply :
    (a5FiveCycleSq : Equiv.Perm (Fin 5)) 0 = 2 ∧ (a5FiveCycleSq : Equiv.Perm (Fin 5)) 2 = 4 ∧
      (a5FiveCycleSq : Equiv.Perm (Fin 5)) 4 = 1 ∧ (a5FiveCycleSq : Equiv.Perm (Fin 5)) 1 = 3 ∧
      (a5FiveCycleSq : Equiv.Perm (Fin 5)) 3 = 0 := by
  decide

@[simp] theorem a5DoubleTrans_mul_self : a5DoubleTrans * a5DoubleTrans = 1 := by decide
@[simp] theorem a5DoubleTrans_inv : a5DoubleTrans⁻¹ = a5DoubleTrans := by decide
@[simp] theorem a5DoubleTrans_sq : a5DoubleTrans ^ 2 = 1 := by decide
@[simp] theorem a5FiveCycle_pow_five : a5FiveCycle ^ 5 = 1 := by decide
@[simp] theorem a5FiveCycleInv_pow_five : a5FiveCycleInv ^ 5 = 1 := by decide
@[simp] theorem a5FiveCycleInv_inv : a5FiveCycleInv⁻¹ = a5FiveCycle := by decide
@[simp] theorem a5ThreeCycle_pow_three : a5ThreeCycle ^ 3 = 1 := by decide
@[simp] theorem a5FiveCycleSq_pow_five : a5FiveCycleSq ^ 5 = 1 := by decide

theorem a5FiveCycleInv_eq_pow_four : a5FiveCycleInv = a5FiveCycle ^ 4 := by decide
theorem a5FiveCycle_ne_one : a5FiveCycle ≠ 1 := by decide
theorem a5FiveCycleInv_ne_one : a5FiveCycleInv ≠ 1 := by decide
theorem a5DoubleTrans_ne_one : a5DoubleTrans ≠ 1 := by decide
theorem a5ThreeCycle_ne_one : a5ThreeCycle ≠ 1 := by decide
theorem a5FiveCycleSq_ne_one : a5FiveCycleSq ≠ 1 := by decide
theorem a5FiveCycle_ne_a5FiveCycleInv : a5FiveCycle ≠ a5FiveCycleInv := by decide
theorem a5FiveCycle_ne_a5DoubleTrans : a5FiveCycle ≠ a5DoubleTrans := by decide
theorem a5FiveCycleInv_ne_a5DoubleTrans : a5FiveCycleInv ≠ a5DoubleTrans := by decide

/-- `a5FiveCycle` has order `5`. -/
theorem orderOf_a5FiveCycle : orderOf a5FiveCycle = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime a5FiveCycle_pow_five a5FiveCycle_ne_one

/-- `a5DoubleTrans` has order `2`. -/
theorem orderOf_a5DoubleTrans : orderOf a5DoubleTrans = 2 :=
  orderOf_eq_prime a5DoubleTrans_sq a5DoubleTrans_ne_one

/-- `a5ThreeCycle` has order `3`. -/
theorem orderOf_a5ThreeCycle : orderOf a5ThreeCycle = 3 :=
  orderOf_eq_prime a5ThreeCycle_pow_three a5ThreeCycle_ne_one

/-- `a5FiveCycleSq` has order `5`. -/
theorem orderOf_a5FiveCycleSq : orderOf a5FiveCycleSq = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime a5FiveCycleSq_pow_five a5FiveCycleSq_ne_one

end A5Generators

/-! ### 2. Buckminsterfullerene Cayley Graphs and Hückel Group-Algebra Element -/

section BuckyballGraphs

/-- Generating set `{(1 2 3 4 5), (1 5 4 3 2)}` for the single-bond graph of Buckminsterfullerene.
-/
def buckySingleGenSet : Set (alternatingGroup (Fin 5)) :=
  {a5FiveCycle, a5FiveCycleInv}

/-- Generating set `{(1 2)(3 4)}` for the double-bond graph of Buckminsterfullerene. -/
def buckyDoubleGenSet : Set (alternatingGroup (Fin 5)) :=
  {a5DoubleTrans}

/-- Generating set `{(1 2 3 4 5), (1 5 4 3 2), (1 2)(3 4)}` for the full Buckminsterfullerene
graph. -/
def buckyGenSet : Set (alternatingGroup (Fin 5)) :=
  {a5FiveCycle, a5FiveCycleInv, a5DoubleTrans}

/-- Definitional expansion of `buckySingleGenSet`. -/
theorem buckySingleGenSet_def : buckySingleGenSet = {a5FiveCycle, a5FiveCycleInv} := by rfl

/-- Definitional expansion of `buckyDoubleGenSet`. -/
theorem buckyDoubleGenSet_def : buckyDoubleGenSet = {a5DoubleTrans} := by rfl

/-- Definitional expansion of `buckyGenSet`. -/
theorem buckyGenSet_def : buckyGenSet = {a5FiveCycle, a5FiveCycleInv, a5DoubleTrans} := by rfl

@[simp]
theorem mem_buckySingleGenSet_iff (g : alternatingGroup (Fin 5)) :
    g ∈ buckySingleGenSet ↔ g = a5FiveCycle ∨ g = a5FiveCycleInv := by rfl

@[simp]
theorem mem_buckyDoubleGenSet_iff (g : alternatingGroup (Fin 5)) :
    g ∈ buckyDoubleGenSet ↔ g = a5DoubleTrans := by rfl

@[simp]
theorem mem_buckyGenSet_iff (g : alternatingGroup (Fin 5)) :
    g ∈ buckyGenSet ↔ g = a5FiveCycle ∨ g = a5FiveCycleInv ∨ g = a5DoubleTrans := by rfl

/-- The union of the single-bond and double-bond generating sets is `buckyGenSet`. -/
theorem buckySingleGenSet_union_buckyDoubleGenSet :
    buckySingleGenSet ∪ buckyDoubleGenSet = buckyGenSet := by
  ext g; simp [or_assoc]

/-- The single-bond Cayley graph of Buckminsterfullerene on `A₅`. -/
def buckySingleGraph : SimpleGraph (alternatingGroup (Fin 5)) :=
  SimpleGraph.mulCayley buckySingleGenSet

/-- The double-bond Cayley graph of Buckminsterfullerene on `A₅`. -/
def buckyDoubleGraph : SimpleGraph (alternatingGroup (Fin 5)) :=
  SimpleGraph.mulCayley buckyDoubleGenSet

/-- The full Buckminsterfullerene (`C₆₀`) Cayley graph on `A₅`. -/
def buckyGraph : SimpleGraph (alternatingGroup (Fin 5)) :=
  SimpleGraph.mulCayley buckyGenSet

/-- Definitional expansion of `buckySingleGraph`. -/
theorem buckySingleGraph_def : buckySingleGraph = SimpleGraph.mulCayley buckySingleGenSet := by rfl

/-- Definitional expansion of `buckyDoubleGraph`. -/
theorem buckyDoubleGraph_def : buckyDoubleGraph = SimpleGraph.mulCayley buckyDoubleGenSet := by rfl

/-- Definitional expansion of `buckyGraph`. -/
theorem buckyGraph_def : buckyGraph = SimpleGraph.mulCayley buckyGenSet := by rfl

/-- Adjacency characterization for `buckySingleGraph`. -/
@[simp]
theorem buckySingleGraph_adj_iff (u v : alternatingGroup (Fin 5)) :
    buckySingleGraph.Adj u v ↔ u⁻¹ * v = a5FiveCycle ∨ u⁻¹ * v = a5FiveCycleInv := by
  rw [buckySingleGraph_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with h | h
      · exact Or.inr (by simpa [a5FiveCycleInv_def] using congrArg Inv.inv h)
      · exact Or.inl (by simpa [a5FiveCycleInv_inv] using congrArg Inv.inv h)
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp only [inv_mul_cancel] at h
    exact h.elim (fun h ↦ a5FiveCycle_ne_one h.symm) (fun h ↦ a5FiveCycleInv_ne_one h.symm)

/-- Adjacency characterization for `buckyDoubleGraph`. -/
@[simp]
theorem buckyDoubleGraph_adj_iff (u v : alternatingGroup (Fin 5)) :
    buckyDoubleGraph.Adj u v ↔ u⁻¹ * v = a5DoubleTrans := by
  rw [buckyDoubleGraph_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [a5DoubleTrans_inv] using congrArg Inv.inv h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp only [inv_mul_cancel] at h
    exact a5DoubleTrans_ne_one h.symm

/-- Adjacency characterization for `buckyGraph`. -/
@[simp]
theorem buckyGraph_adj_iff (u v : alternatingGroup (Fin 5)) :
    buckyGraph.Adj u v ↔
      u⁻¹ * v = a5FiveCycle ∨ u⁻¹ * v = a5FiveCycleInv ∨ u⁻¹ * v = a5DoubleTrans := by
  rw [buckyGraph_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with h | h | h
      · exact Or.inr (Or.inl (by simpa [a5FiveCycleInv_def] using congrArg Inv.inv h))
      · exact Or.inl (by simpa [a5FiveCycleInv_inv] using congrArg Inv.inv h)
      · exact Or.inr (Or.inr (by simpa [a5DoubleTrans_inv] using congrArg Inv.inv h))
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp only [inv_mul_cancel] at h
    rcases h with h | h | h
    · exact a5FiveCycle_ne_one h.symm
    · exact a5FiveCycleInv_ne_one h.symm
    · exact a5DoubleTrans_ne_one h.symm

/-- Computable decidability of adjacency in `buckySingleGraph`. -/
instance instDecidableRelBuckySingleGraphAdj : DecidableRel buckySingleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (buckySingleGraph_adj_iff u v)

/-- Computable decidability of adjacency in `buckyDoubleGraph`. -/
instance instDecidableRelBuckyDoubleGraphAdj : DecidableRel buckyDoubleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (buckyDoubleGraph_adj_iff u v)

/-- Computable decidability of adjacency in `buckyGraph`. -/
instance instDecidableRelBuckyGraphAdj : DecidableRel buckyGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (buckyGraph_adj_iff u v)

/-- Left multiplication of `A₅` on itself is an `f.t.a.` action on `buckySingleGraph`. -/
instance instIsFTAActionBuckySingleGraph :
    IsFTAAction (alternatingGroup (Fin 5)) buckySingleGraph :=
  instIsFTAActionMulCayley (alternatingGroup (Fin 5)) buckySingleGenSet

/-- Left multiplication of `A₅` on itself is an `f.t.a.` action on `buckyDoubleGraph`. -/
instance instIsFTAActionBuckyDoubleGraph :
    IsFTAAction (alternatingGroup (Fin 5)) buckyDoubleGraph :=
  instIsFTAActionMulCayley (alternatingGroup (Fin 5)) buckyDoubleGenSet

/-- Left multiplication of `A₅` on itself is an `f.t.a.` action on `buckyGraph`. -/
instance instIsFTAActionBuckyGraph :
    IsFTAAction (alternatingGroup (Fin 5)) buckyGraph :=
  instIsFTAActionMulCayley (alternatingGroup (Fin 5)) buckyGenSet

/-- Non-vacuity witness on Buckminsterfullerene: `A₅` (`|A₅| = 60`) acts freely, transitively,
and by graph automorphisms on `buckyGraph`, which has nontrivial edges. -/
theorem buckyGraph_ftaAction_nondegenerate :
    IsFTAAction (alternatingGroup (Fin 5)) buckyGraph ∧
      Fintype.card (alternatingGroup (Fin 5)) = 60 ∧
      buckyGraph.Adj 1 a5FiveCycle := by
  refine ⟨instIsFTAActionBuckyGraph, card_alternatingGroup_five, ?_⟩
  rw [buckyGraph_adj_iff]
  exact Or.inl (by simp)

/-- The edge union of the single-bond and double-bond graphs is `buckyGraph`. -/
theorem buckySingleGraph_sup_buckyDoubleGraph :
    buckySingleGraph ⊔ buckyDoubleGraph = buckyGraph := by
  rw [buckySingleGraph_def, buckyDoubleGraph_def, buckyGraph_def, ← SimpleGraph.mulCayley_union,
    buckySingleGenSet_union_buckyDoubleGenSet]

/-- The single-bond and double-bond graphs of Buckminsterfullerene are edge-disjoint. -/
theorem buckySingleGraph_buckyDoubleGraph_disjoint (u v : alternatingGroup (Fin 5)) :
    ¬ (buckySingleGraph.Adj u v ∧ buckyDoubleGraph.Adj u v) := by
  rintro ⟨h1, h2⟩
  rw [buckySingleGraph_adj_iff] at h1
  rw [buckyDoubleGraph_adj_iff] at h2
  rcases h1 with h1 | h1
  · exact a5FiveCycle_ne_a5DoubleTrans (h1.symm.trans h2)
  · exact a5FiveCycleInv_ne_a5DoubleTrans (h1.symm.trans h2)

/-- The `f.t.a.` generating set of `buckySingleGraph` at `1` is `buckySingleGenSet`. -/
@[simp]
theorem ftaGenSet_buckySingleGraph :
    ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1 = buckySingleGenSet := by
  ext g; simp [smul_eq_mul]

/-- The `f.t.a.` generating set of `buckyDoubleGraph` at `1` is `buckyDoubleGenSet`. -/
@[simp]
theorem ftaGenSet_buckyDoubleGraph :
    ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1 = buckyDoubleGenSet := by
  ext g; simp [smul_eq_mul]

/-- The `f.t.a.` generating set of `buckyGraph` at `1` is `buckyGenSet`. -/
@[simp]
theorem ftaGenSet_buckyGraph :
    ftaGenSet (alternatingGroup (Fin 5)) buckyGraph 1 = buckyGenSet := by
  ext g; simp [smul_eq_mul]

/-- Every carbon atom in Buckminsterfullerene is incident to exactly two single bonds. -/
theorem degree_buckySingleGraph (v : alternatingGroup (Fin 5)) : buckySingleGraph.degree v = 2 := by
  have hnb : buckySingleGraph.neighborFinset v = {v * a5FiveCycle, v * a5FiveCycleInv} := by
    ext w; simp [inv_mul_eq_iff_eq_mul]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
  exact fun h ↦ a5FiveCycle_ne_a5FiveCycleInv (mul_left_cancel h)

/-- Every carbon atom in Buckminsterfullerene is incident to exactly one double bond. -/
theorem degree_buckyDoubleGraph (v : alternatingGroup (Fin 5)) : buckyDoubleGraph.degree v = 1 := by
  have hnb : buckyDoubleGraph.neighborFinset v = {v * a5DoubleTrans} := by
    ext w; simp [inv_mul_eq_iff_eq_mul]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Every carbon atom in Buckminsterfullerene has total degree `3` (`2` single + `1` double bond).
-/
theorem degree_buckyGraph (v : alternatingGroup (Fin 5)) : buckyGraph.degree v = 3 := by
  have hnb : buckyGraph.neighborFinset v =
      {v * a5FiveCycle, v * a5FiveCycleInv, v * a5DoubleTrans} := by
    ext w; simp [inv_mul_eq_iff_eq_mul]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem, Finset.card_pair]
  · exact fun h ↦ a5FiveCycleInv_ne_a5DoubleTrans (mul_left_cancel h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ a5FiveCycle_ne_a5FiveCycleInv (mul_left_cancel h),
      fun h ↦ a5FiveCycle_ne_a5DoubleTrans (mul_left_cancel h)⟩

/-- The group-algebra Hückel element
`H = α · 1 + β · ((1 2 3 4 5) + (1 5 4 3 2)) + γ · (1 2)(3 4)` in `ℂ[A₅]` (Equation (25)). -/
noncomputable def buckyHuckelElement (α β γ : ℂ) : MonoidAlgebra ℂ (alternatingGroup (Fin 5)) :=
  α • (1 : MonoidAlgebra ℂ (alternatingGroup (Fin 5))) +
    β • (MonoidAlgebra.single a5FiveCycle 1 + MonoidAlgebra.single a5FiveCycleInv 1) +
    γ • MonoidAlgebra.single a5DoubleTrans 1

/-- Definitional expansion of `buckyHuckelElement`. -/
theorem buckyHuckelElement_def (α β γ : ℂ) :
    buckyHuckelElement α β γ =
      α • (1 : MonoidAlgebra ℂ (alternatingGroup (Fin 5))) +
        β • (MonoidAlgebra.single a5FiveCycle 1 + MonoidAlgebra.single a5FiveCycleInv 1) +
        γ • MonoidAlgebra.single a5DoubleTrans 1 := by rfl

/-- The sum over `ftaGenSet` of `buckySingleGraph` at `1` equals
`single (1 2 3 4 5) 1 + single (1 5 4 3 2) 1`. -/
theorem sum_ftaGenSet_buckySingleGraph {R : Type*} [Semiring R]
    [DecidablePred (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1)] :
    ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1),
        MonoidAlgebra.single h (1 : R) =
      MonoidAlgebra.single a5FiveCycle 1 + MonoidAlgebra.single a5FiveCycleInv 1 := by
  have hfilt : Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1) =
      {a5FiveCycle, a5FiveCycleInv} := by ext g; simp
  rw [hfilt, Finset.sum_pair a5FiveCycle_ne_a5FiveCycleInv]

/-- The sum over `ftaGenSet` of `buckyDoubleGraph` at `1` equals `single (1 2)(3 4) 1`. -/
theorem sum_ftaGenSet_buckyDoubleGraph {R : Type*} [Semiring R]
    [DecidablePred (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1)] :
    ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1),
        MonoidAlgebra.single h (1 : R) =
      MonoidAlgebra.single a5DoubleTrans 1 := by
  have hfilt : Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1) =
      {a5DoubleTrans} := by ext g; simp
  rw [hfilt, Finset.sum_singleton]

/-- The sum over `ftaGenSet` of `buckyGraph` at `1` equals
`single (1 2 3 4 5) 1 + single (1 5 4 3 2) 1 + single (1 2)(3 4) 1`. -/
theorem sum_ftaGenSet_buckyGraph {R : Type*} [Semiring R]
    [DecidablePred (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyGraph 1)] :
    ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyGraph 1),
        MonoidAlgebra.single h (1 : R) =
      MonoidAlgebra.single a5FiveCycle 1 + MonoidAlgebra.single a5FiveCycleInv 1 +
        MonoidAlgebra.single a5DoubleTrans 1 := by
  have hfilt : Finset.univ.filter (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyGraph 1) =
      {a5FiveCycle, a5FiveCycleInv, a5DoubleTrans} := by ext g; simp
  rw [hfilt, Finset.sum_insert, Finset.sum_pair a5FiveCycleInv_ne_a5DoubleTrans, add_assoc]
  simp [a5FiveCycle_ne_a5FiveCycleInv, a5FiveCycle_ne_a5DoubleTrans]

/-- The two-bond `f.t.a.` generating-set combination at `1` matches `buckyHuckelElement α β γ`. -/
theorem buckyHuckelElement_eq_ftaGenSet_sum (α β γ : ℂ)
    [DecidablePred (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1)]
    [DecidablePred (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1)] :
    α • (1 : MonoidAlgebra ℂ (alternatingGroup (Fin 5))) +
        β • ∑ h ∈ Finset.univ.filter
              (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckySingleGraph 1),
            MonoidAlgebra.single h 1 +
        γ • ∑ h ∈ Finset.univ.filter
              (· ∈ ftaGenSet (alternatingGroup (Fin 5)) buckyDoubleGraph 1),
            MonoidAlgebra.single h 1 =
      buckyHuckelElement α β γ := by
  rw [sum_ftaGenSet_buckySingleGraph, sum_ftaGenSet_buckyDoubleGraph, buckyHuckelElement_def]

end BuckyballGraphs

/-! ### 3. Conjugacy Classes of `A₅` -/

section A5ConjugacyClasses

/-- The five conjugacy classes of `A₅` in the column order of Table 2:
`1`, `x = (1 2 3)`, `y = (1 2)(3 4)`, `z = (1 2 3 4 5)`, and `z² = (1 3 5 2 4)`. -/
inductive A5Class
  | id
  | threeCycle
  | doubleTrans
  | fiveCycleZ
  | fiveCycleZ2
  deriving DecidableEq

/-- Computable `Fintype` instance on `A5Class`. -/
instance instFintypeA5Class : Fintype A5Class where
  elems := {.id, .threeCycle, .doubleTrans, .fiveCycleZ, .fiveCycleZ2}
  complete c := by cases c <;> simp

/-- Chosen representative in `A₅` for each conjugacy class in Table 2. -/
@[expose] def a5ClassRep : A5Class → alternatingGroup (Fin 5)
  | .id => 1
  | .threeCycle => a5ThreeCycle
  | .doubleTrans => a5DoubleTrans
  | .fiveCycleZ => a5FiveCycle
  | .fiveCycleZ2 => a5FiveCycleSq

@[simp] theorem a5ClassRep_id : a5ClassRep .id = 1 := by rfl
@[simp] theorem a5ClassRep_threeCycle : a5ClassRep .threeCycle = a5ThreeCycle := by rfl
@[simp] theorem a5ClassRep_doubleTrans : a5ClassRep .doubleTrans = a5DoubleTrans := by rfl
@[simp] theorem a5ClassRep_fiveCycleZ : a5ClassRep .fiveCycleZ = a5FiveCycle := by rfl
@[simp] theorem a5ClassRep_fiveCycleZ2 : a5ClassRep .fiveCycleZ2 = a5FiveCycleSq := by rfl

/-- Cardinality of each conjugacy class of `A₅`: `(1, 20, 15, 12, 12)`. -/
def a5ClassSize : A5Class → ℕ
  | .id => 1
  | .threeCycle => 20
  | .doubleTrans => 15
  | .fiveCycleZ => 12
  | .fiveCycleZ2 => 12

@[simp] theorem a5ClassSize_id : a5ClassSize .id = 1 := by rfl
@[simp] theorem a5ClassSize_threeCycle : a5ClassSize .threeCycle = 20 := by rfl
@[simp] theorem a5ClassSize_doubleTrans : a5ClassSize .doubleTrans = 15 := by rfl
@[simp] theorem a5ClassSize_fiveCycleZ : a5ClassSize .fiveCycleZ = 12 := by rfl
@[simp] theorem a5ClassSize_fiveCycleZ2 : a5ClassSize .fiveCycleZ2 = 12 := by rfl

/-- Computable conjugacy-class classifier on `A₅`. Elements of order `1, 2, 3` are classified by
their order; a `5`-cycle `g` is conjugated to `(0 1 2 3 4)` by the permutation sending
`0 ↦ 0` and `k ↦ g^k 0`, whose sign is the inversion parity of `(g 0, g² 0, g³ 0, g⁴ 0)`. -/
@[expose] def a5ClassOf (g : alternatingGroup (Fin 5)) : A5Class :=
  if g = 1 then .id
  else if g * g = 1 then .doubleTrans
  else if g * g * g = 1 then .threeCycle
  else
    let a := (g : Equiv.Perm (Fin 5)) 0
    let b := (g : Equiv.Perm (Fin 5)) a
    let c := (g : Equiv.Perm (Fin 5)) b
    let d := (g : Equiv.Perm (Fin 5)) c
    if !(decide (b < a) ^^ decide (c < a) ^^ decide (d < a) ^^
        decide (c < b) ^^ decide (d < b) ^^ decide (d < c)) then
      .fiveCycleZ
    else
      .fiveCycleZ2

private def a5ClassToTauCetiIdx : A5Class ≃ Fin TauCeti.alternatingGroupFiveClassData.numClasses
    where
  toFun
    | .id => ⟨0, by decide⟩
    | .doubleTrans => ⟨1, by decide⟩
    | .threeCycle => ⟨2, by decide⟩
    | .fiveCycleZ => ⟨3, by decide⟩
    | .fiveCycleZ2 => ⟨4, by decide⟩
  invFun i :=
    match i.val with
    | 0 => .id
    | 1 => .doubleTrans
    | 2 => .threeCycle
    | 3 => .fiveCycleZ
    | _ => .fiveCycleZ2
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma a5ClassRep_eq_tauCetiRep (c : A5Class) :
    a5ClassRep c = TauCeti.alternatingGroupFiveClassData.rep (a5ClassToTauCetiIdx c) := by
  cases c <;> apply Subtype.ext <;> decide

private def a5FiveCycleOddConjugator : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

private lemma sign_a5FiveCycleOddConjugator : Equiv.Perm.sign a5FiveCycleOddConjugator = -1 := by
  decide

private lemma a5FiveCycleOddConjugator_conj :
    a5FiveCycleOddConjugator * (a5FiveCycle : Equiv.Perm (Fin 5)) *
      a5FiveCycleOddConjugator⁻¹ = (a5FiveCycleSq : Equiv.Perm (Fin 5)) := by
  decide

private lemma a5FiveCycle_pow_zero (m : Fin 5) :
    ((a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ)) 0 = m := by
  fin_cases m <;> decide

private lemma inversionParity_fin4 (e : Equiv.Perm (Fin 4)) :
    (!(decide (e 1 < e 0) ^^ decide (e 2 < e 0) ^^ decide (e 3 < e 0) ^^
        decide (e 2 < e 1) ^^ decide (e 3 < e 1) ^^ decide (e 3 < e 2))) =
      decide (Equiv.Perm.sign e = 1) := by
  have hde : ∃ p : Fin 4 × Fin 3 × Fin 2,
      e = Equiv.Perm.decomposeFin.symm (p.1, Equiv.Perm.decomposeFin.symm
        (p.2.1, Equiv.Perm.decomposeFin.symm (p.2.2, 1))) := by
    let p1 := Equiv.Perm.decomposeFin e
    let p2 := Equiv.Perm.decomposeFin p1.2
    let p3 := Equiv.Perm.decomposeFin p2.2
    refine ⟨(p1.1, p2.1, p3.1), ?_⟩
    have h3 : p3.2 = 1 := Subsingleton.elim _ _
    have hp3 : p2.2 = Equiv.Perm.decomposeFin.symm (p3.1, 1) := by
      rw [← h3]
      exact (Equiv.Perm.decomposeFin.symm_apply_apply p2.2).symm
    have hp2 : p1.2 = Equiv.Perm.decomposeFin.symm (p2.1, p2.2) :=
      (Equiv.Perm.decomposeFin.symm_apply_apply p1.2).symm
    have hp1 : e = Equiv.Perm.decomposeFin.symm (p1.1, p1.2) :=
      (Equiv.Perm.decomposeFin.symm_apply_apply e).symm
    rw [hp1, hp2, hp3]
  rcases hde with ⟨⟨a, b, c⟩, rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma inversionParity_eq_sign_one (σ : Equiv.Perm (Fin 5)) (h0 : σ 0 = 0) :
    (!(decide (σ 2 < σ 1) ^^ decide (σ 3 < σ 1) ^^ decide (σ 4 < σ 1) ^^
        decide (σ 3 < σ 2) ^^ decide (σ 4 < σ 2) ^^ decide (σ 4 < σ 3))) =
      decide (Equiv.Perm.sign σ = 1) := by
  set p := Equiv.Perm.decomposeFin σ
  have hσ : σ = Equiv.Perm.decomposeFin.symm (p.1, p.2) :=
    (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
  have hp1 : p.1 = 0 := by
    have := Equiv.Perm.decomposeFin_symm_apply_zero p.1 p.2
    rw [← hσ, h0] at this
    exact this.symm
  have hsucc : ∀ x : Fin 4, σ x.succ = (p.2 x).succ := fun x ↦ by
    rw [hσ, Equiv.Perm.decomposeFin_symm_apply_succ, hp1, Equiv.swap_self, Equiv.refl_apply]
  have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign p.2 := by
    rw [hσ, Equiv.Perm.decomposeFin.symm_sign, hp1]; simp
  have h1 : σ 1 = (p.2 0).succ := hsucc 0
  have h2 : σ 2 = (p.2 1).succ := hsucc 1
  have h3 : σ 3 = (p.2 2).succ := hsucc 2
  have h4 : σ 4 = (p.2 3).succ := hsucc 3
  rw [h1, h2, h3, h4, hsign]
  simpa only [Fin.succ_lt_succ_iff] using inversionParity_fin4 p.2

private lemma conj_eq_one_iff {G : Type*} [Group G] (c x : G) : c * x * c⁻¹ = 1 ↔ x = 1 :=
  ⟨fun h ↦ by calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
                   _ = 1 := by simp [h],
   fun h ↦ by simp [h]⟩

private lemma a5ClassOf_conj_fiveCycle {g : alternatingGroup (Fin 5)} (π : Equiv.Perm (Fin 5))
    (hconj : π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹ = (g : Equiv.Perm (Fin 5))) :
    a5ClassOf g = if Equiv.Perm.sign π = 1 then .fiveCycleZ else .fiveCycleZ2 := by
  have hg1 : g ≠ 1 := fun h ↦ a5FiveCycle_ne_one (Subtype.ext ((conj_eq_one_iff π _).mp
    (by simpa [h] using hconj)))
  have hg2 : g * g ≠ 1 := fun h ↦ a5FiveCycleSq_ne_one (Subtype.ext ((conj_eq_one_iff π _).mp (by
    calc π * (a5FiveCycle : Equiv.Perm (Fin 5)) ^ 2 * π⁻¹
        = (π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹) *
            (π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹) := by rw [pow_two]; group
      _ = ((g * g : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) := by rw [hconj]; rfl
      _ = 1 := by simp [h])))
  have hg3 : g * g * g ≠ 1 := fun h ↦ (by decide : (a5FiveCycle : Equiv.Perm (Fin 5)) ^ 3 ≠ 1)
    ((conj_eq_one_iff π _).mp (by
      calc π * (a5FiveCycle : Equiv.Perm (Fin 5)) ^ 3 * π⁻¹
          = (π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹) *
              (π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹) *
              (π * (a5FiveCycle : Equiv.Perm (Fin 5)) * π⁻¹) := by rw [pow_succ, pow_two]; group
        _ = ((g * g * g : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) := by rw [hconj]; rfl
        _ = 1 := by simp [h]))
  set m : Fin 5 := π⁻¹ 0
  set σ : Equiv.Perm (Fin 5) := π * (a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ)
  have hσ0 : σ 0 = 0 := by simp [σ, Equiv.Perm.mul_apply, a5FiveCycle_pow_zero, m]
  have hσ_conj : σ * (a5FiveCycle : Equiv.Perm (Fin 5)) * σ⁻¹ = (g : Equiv.Perm (Fin 5)) := by
    have hcomm : (a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ) * (a5FiveCycle : Equiv.Perm (Fin 5)) *
        ((a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ))⁻¹ = (a5FiveCycle : Equiv.Perm (Fin 5)) := by
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    calc σ * (a5FiveCycle : Equiv.Perm (Fin 5)) * σ⁻¹
        = π * ((a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ) *
            (a5FiveCycle : Equiv.Perm (Fin 5)) *
            ((a5FiveCycle : Equiv.Perm (Fin 5)) ^ (m : ℕ))⁻¹) * π⁻¹ := by simp [σ, mul_assoc]
      _ = (g : Equiv.Perm (Fin 5)) := by rw [hcomm, hconj]
  have hσ_sign : Equiv.Perm.sign σ = Equiv.Perm.sign π := by
    have hz : Equiv.Perm.sign (a5FiveCycle : Equiv.Perm (Fin 5)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp a5FiveCycle.2
    simp [σ, map_mul, map_pow, hz]
  have hσ_step : ∀ k : Fin 5, (g : Equiv.Perm (Fin 5)) (σ k) =
      σ ((a5FiveCycle : Equiv.Perm (Fin 5)) k) := fun k ↦ by
    rw [← hσ_conj]; simp [Equiv.Perm.mul_apply]
  have hact := a5FiveCycle_apply
  have h1 : (g : Equiv.Perm (Fin 5)) 0 = σ 1 := by simpa [hσ0, hact.1] using hσ_step 0
  have h2 : (g : Equiv.Perm (Fin 5)) (σ 1) = σ 2 := by simpa [hact.2.1] using hσ_step 1
  have h3 : (g : Equiv.Perm (Fin 5)) (σ 2) = σ 3 := by simpa [hact.2.2.1] using hσ_step 2
  have h4 : (g : Equiv.Perm (Fin 5)) (σ 3) = σ 4 := by simpa [hact.2.2.2.1] using hσ_step 3
  simp only [a5ClassOf, hg1, hg2, hg3, ↓reduceIte, h1, h2, h3, h4,
    inversionParity_eq_sign_one σ hσ0, hσ_sign, decide_eq_true_eq]

private lemma a5ClassToTauCetiIdx_a5ClassOf (g : alternatingGroup (Fin 5)) :
    a5ClassToTauCetiIdx (a5ClassOf g) = TauCeti.alternatingGroupFiveClassData.index g := by
  have hconj := TauCeti.alternatingGroupFiveClassData.isConj_rep_index g
  set idx := TauCeti.alternatingGroupFiveClassData.index g
  have hrep : a5ClassRep (a5ClassToTauCetiIdx.symm idx) =
      TauCeti.alternatingGroupFiveClassData.rep idx := by
    simpa using a5ClassRep_eq_tauCetiRep (a5ClassToTauCetiIdx.symm idx)
  rw [← hrep] at hconj
  suffices h : a5ClassOf g = a5ClassToTauCetiIdx.symm idx by simp [h]
  obtain ⟨c, hcg⟩ := isConj_iff.mp hconj
  cases hclass : a5ClassToTauCetiIdx.symm idx with
  | id =>
    rw [hclass, a5ClassRep_id, mul_one, mul_inv_cancel] at hcg
    subst hcg; decide
  | doubleTrans =>
    rw [hclass, a5ClassRep_doubleTrans] at hcg
    have hg1 : g ≠ 1 := fun hg ↦ a5DoubleTrans_ne_one ((conj_eq_one_iff c _).mp (hg ▸ hcg))
    have hg2 : g * g = 1 := by
      calc g * g = c * (a5DoubleTrans * a5DoubleTrans) * c⁻¹ := by rw [← hcg]; group
        _ = 1 := by simp
    simp [a5ClassOf, hg1, hg2]
  | threeCycle =>
    rw [hclass, a5ClassRep_threeCycle] at hcg
    have hg1 : g ≠ 1 := fun hg ↦ a5ThreeCycle_ne_one ((conj_eq_one_iff c _).mp (hg ▸ hcg))
    have hg2 : g * g ≠ 1 := fun hg ↦ (by decide : a5ThreeCycle * a5ThreeCycle ≠ 1)
      ((conj_eq_one_iff c _).mp (by
        calc c * (a5ThreeCycle * a5ThreeCycle) * c⁻¹ = g * g := by rw [← hcg]; group
          _ = 1 := hg))
    have hg3 : g * g * g = 1 := by
      have h3 : a5ThreeCycle * a5ThreeCycle * a5ThreeCycle = 1 := by decide
      calc g * g * g = c * (a5ThreeCycle * a5ThreeCycle * a5ThreeCycle) * c⁻¹ := by
            rw [← hcg]; group
        _ = 1 := by rw [h3, mul_one, mul_inv_cancel]
    simp [a5ClassOf, hg1, hg2, hg3]
  | fiveCycleZ =>
    rw [hclass, a5ClassRep_fiveCycleZ] at hcg
    have hperm : (c : Equiv.Perm (Fin 5)) * (a5FiveCycle : Equiv.Perm (Fin 5)) *
        (c : Equiv.Perm (Fin 5))⁻¹ = (g : Equiv.Perm (Fin 5)) := by
      simpa using congrArg Subtype.val hcg
    have hc_sign : Equiv.Perm.sign (c : Equiv.Perm (Fin 5)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp c.2
    rw [a5ClassOf_conj_fiveCycle _ hperm, ite_eq_left_iff.mpr fun h ↦ absurd hc_sign h]
  | fiveCycleZ2 =>
    rw [hclass, a5ClassRep_fiveCycleZ2] at hcg
    have hperm : ((c : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator) *
        (a5FiveCycle : Equiv.Perm (Fin 5)) *
        ((c : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator)⁻¹ = (g : Equiv.Perm (Fin 5)) := by
      calc ((c : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator) *
              (a5FiveCycle : Equiv.Perm (Fin 5)) *
              ((c : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator)⁻¹
          = (c : Equiv.Perm (Fin 5)) * (a5FiveCycleOddConjugator *
              (a5FiveCycle : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator⁻¹) *
              (c : Equiv.Perm (Fin 5))⁻¹ := by group
        _ = (c : Equiv.Perm (Fin 5)) * (a5FiveCycleSq : Equiv.Perm (Fin 5)) *
              (c : Equiv.Perm (Fin 5))⁻¹ := by rw [a5FiveCycleOddConjugator_conj]
        _ = (g : Equiv.Perm (Fin 5)) := by simpa using congrArg Subtype.val hcg
    have hsign : Equiv.Perm.sign ((c : Equiv.Perm (Fin 5)) * a5FiveCycleOddConjugator) ≠ 1 := by
      have hc_sign : Equiv.Perm.sign (c : Equiv.Perm (Fin 5)) = 1 :=
        Equiv.Perm.mem_alternatingGroup.mp c.2
      rw [map_mul, hc_sign, sign_a5FiveCycleOddConjugator, one_mul]; decide
    rw [a5ClassOf_conj_fiveCycle _ hperm, ite_eq_right_iff.mpr fun h ↦ absurd h hsign]

/-- Evaluating `a5ClassOf` on each chosen representative recovers its class label. -/
@[simp]
theorem a5ClassOf_rep (c : A5Class) : a5ClassOf (a5ClassRep c) = c := by
  cases c <;> decide

/-- Every element `g ∈ A₅` is conjugate in `A₅` to the representative of `a5ClassOf g`. -/
theorem isConj_a5ClassRep (g : alternatingGroup (Fin 5)) :
    IsConj g (a5ClassRep (a5ClassOf g)) := by
  rw [a5ClassRep_eq_tauCetiRep, a5ClassToTauCetiIdx_a5ClassOf]
  exact (TauCeti.alternatingGroupFiveClassData.isConj_rep_index g).symm

/-- `a5ClassOf g = c` if and only if `g` is conjugate in `A₅` to `a5ClassRep c`. -/
theorem a5ClassOf_eq_iff (g : alternatingGroup (Fin 5)) (c : A5Class) :
    a5ClassOf g = c ↔ IsConj g (a5ClassRep c) := by
  rw [← a5ClassToTauCetiIdx.apply_eq_iff_eq, a5ClassToTauCetiIdx_a5ClassOf,
    TauCeti.ClassData.index_eq_iff, ← a5ClassRep_eq_tauCetiRep]
  exact ⟨IsConj.symm, IsConj.symm⟩

/-- Two elements of `A₅` have the same `a5ClassOf` label if and only if they are conjugate. -/
theorem a5ClassOf_eq_a5ClassOf_iff (g h : alternatingGroup (Fin 5)) :
    a5ClassOf g = a5ClassOf h ↔ IsConj g h := by
  rw [← a5ClassToTauCetiIdx.apply_eq_iff_eq, a5ClassToTauCetiIdx_a5ClassOf,
    a5ClassToTauCetiIdx_a5ClassOf, TauCeti.ClassData.index_eq_index_iff]

/-- Every conjugacy class of `A₅` is closed under inversion (`g⁻¹` is conjugate to `g`). -/
@[simp]
theorem a5ClassOf_inv (g : alternatingGroup (Fin 5)) : a5ClassOf g⁻¹ = a5ClassOf g := by
  have hrep_inv : ∀ c : A5Class, IsConj (a5ClassRep c)⁻¹ (a5ClassRep c) := by
    intro c
    rw [isConj_iff]
    cases c with
    | id => exact ⟨1, by simp⟩
    | threeCycle =>
      refine ⟨⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, Subtype.ext (by decide)⟩
    | doubleTrans => exact ⟨1, by simp [a5DoubleTrans_inv]⟩
    | fiveCycleZ =>
      refine ⟨⟨Equiv.swap (1 : Fin 5) 4 * Equiv.swap 2 3,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, Subtype.ext (by decide)⟩
    | fiveCycleZ2 =>
      refine ⟨⟨Equiv.swap (1 : Fin 5) 4 * Equiv.swap 2 3,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, Subtype.ext (by decide)⟩
  have hginv : IsConj g⁻¹ (a5ClassRep (a5ClassOf g))⁻¹ := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_a5ClassRep g)
    exact isConj_iff.mpr ⟨c, by rw [← hc]; group⟩
  rw [a5ClassOf_eq_iff]
  exact hginv.trans (hrep_inv (a5ClassOf g))

/-- The conjugacy class sizes of `A₅` are `(1, 20, 15, 12, 12)`. -/
theorem card_filter_a5ClassOf (c : A5Class) :
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ a5ClassOf g = c).card =
      a5ClassSize c := by
  have hfilt :
      Finset.univ.filter (fun g : alternatingGroup (Fin 5) ↦ a5ClassOf g = c) =
        TauCeti.alternatingGroupFiveClassData.classFinset (a5ClassToTauCetiIdx c) := by
    ext g
    simp [TauCeti.ClassData.mem_classFinset, ← a5ClassToTauCetiIdx_a5ClassOf]
  rw [hfilt, TauCeti.card_classFinset_alternatingGroupFiveClassData]
  cases c <;> decide

/-- Explicit bijection between `A5Class` and `ConjClasses (alternatingGroup (Fin 5))`. -/
def a5ClassEquivConjClasses : A5Class ≃ ConjClasses (alternatingGroup (Fin 5)) where
  toFun c := ConjClasses.mk (a5ClassRep c)
  invFun C := Quotient.liftOn C a5ClassOf fun _ _ hab ↦ (a5ClassOf_eq_a5ClassOf_iff _ _).mpr hab
  left_inv c := a5ClassOf_rep c
  right_inv := Quotient.ind fun g ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_a5ClassRep g).symm

@[simp]
theorem a5ClassEquivConjClasses_apply (c : A5Class) :
    a5ClassEquivConjClasses c = ConjClasses.mk (a5ClassRep c) := by rfl

@[simp]
theorem a5ClassEquivConjClasses_symm_mk (g : alternatingGroup (Fin 5)) :
    a5ClassEquivConjClasses.symm (ConjClasses.mk g) = a5ClassOf g := by rfl

/-- The alternating group `A₅` has exactly `5` conjugacy classes. -/
theorem card_conjClasses_alternatingGroup_five :
    Nat.card (ConjClasses (alternatingGroup (Fin 5))) = 5 := by
  rw [← Nat.card_congr a5ClassEquivConjClasses, Nat.card_eq_fintype_card]
  decide

end A5ConjugacyClasses

/-! ### 4. Table 2 Character Table of `A₅` Bridged from `TauCeti` -/

section A5CharacterTable

/-- The five irreducible complex representations of `A₅` in the row order of Table 2:
`U`, `V`, `W`, `Y`, `Z`. -/
inductive A5Irrep
  | U
  | V
  | W
  | Y
  | Z
  deriving DecidableEq

/-- Computable `Fintype` instance on `A5Irrep`. -/
instance instFintypeA5Irrep : Fintype A5Irrep where
  elems := {.U, .V, .W, .Y, .Z}
  complete ρ := by cases ρ <;> simp

/-- Degree of each irreducible representation of `A₅`: `1, 4, 5, 3, 3`. -/
def a5IrrepDeg : A5Irrep → ℕ
  | .U => 1
  | .V => 4
  | .W => 5
  | .Y => 3
  | .Z => 3

@[simp] theorem a5IrrepDeg_U : a5IrrepDeg .U = 1 := by rfl
@[simp] theorem a5IrrepDeg_V : a5IrrepDeg .V = 4 := by rfl
@[simp] theorem a5IrrepDeg_W : a5IrrepDeg .W = 5 := by rfl
@[simp] theorem a5IrrepDeg_Y : a5IrrepDeg .Y = 3 := by rfl
@[simp] theorem a5IrrepDeg_Z : a5IrrepDeg .Z = 3 := by rfl

/-- Sum of squares of the irreducible degrees of `A₅`: `1² + 4² + 5² + 3² + 3² = 60`. -/
theorem sum_a5IrrepDeg_sq : ∑ ρ : A5Irrep, a5IrrepDeg ρ ^ 2 = 60 := by decide

/-- Exact entries of Table 2 (`tab:A5 char table`), the complex character table of `A₅`. -/
noncomputable def a5Table2Value : A5Irrep → A5Class → ℂ
  | .U, .id => 1
  | .U, .threeCycle => 1
  | .U, .doubleTrans => 1
  | .U, .fiveCycleZ => 1
  | .U, .fiveCycleZ2 => 1
  | .V, .id => 4
  | .V, .threeCycle => 1
  | .V, .doubleTrans => 0
  | .V, .fiveCycleZ => -1
  | .V, .fiveCycleZ2 => -1
  | .W, .id => 5
  | .W, .threeCycle => -1
  | .W, .doubleTrans => 1
  | .W, .fiveCycleZ => 0
  | .W, .fiveCycleZ2 => 0
  | .Y, .id => 3
  | .Y, .threeCycle => 0
  | .Y, .doubleTrans => -1
  | .Y, .fiveCycleZ => (1 + Real.sqrt 5) / 2
  | .Y, .fiveCycleZ2 => (1 - Real.sqrt 5) / 2
  | .Z, .id => 3
  | .Z, .threeCycle => 0
  | .Z, .doubleTrans => -1
  | .Z, .fiveCycleZ => (1 - Real.sqrt 5) / 2
  | .Z, .fiveCycleZ2 => (1 + Real.sqrt 5) / 2

@[simp] theorem a5Table2Value_U (c : A5Class) : a5Table2Value .U c = 1 := by cases c <;> rfl
@[simp] theorem a5Table2Value_V_id : a5Table2Value .V .id = 4 := by rfl
@[simp] theorem a5Table2Value_V_threeCycle : a5Table2Value .V .threeCycle = 1 := by rfl
@[simp] theorem a5Table2Value_V_doubleTrans : a5Table2Value .V .doubleTrans = 0 := by rfl
@[simp] theorem a5Table2Value_V_fiveCycleZ : a5Table2Value .V .fiveCycleZ = -1 := by rfl
@[simp] theorem a5Table2Value_V_fiveCycleZ2 : a5Table2Value .V .fiveCycleZ2 = -1 := by rfl
@[simp] theorem a5Table2Value_W_id : a5Table2Value .W .id = 5 := by rfl
@[simp] theorem a5Table2Value_W_threeCycle : a5Table2Value .W .threeCycle = -1 := by rfl
@[simp] theorem a5Table2Value_W_doubleTrans : a5Table2Value .W .doubleTrans = 1 := by rfl
@[simp] theorem a5Table2Value_W_fiveCycleZ : a5Table2Value .W .fiveCycleZ = 0 := by rfl
@[simp] theorem a5Table2Value_W_fiveCycleZ2 : a5Table2Value .W .fiveCycleZ2 = 0 := by rfl
@[simp] theorem a5Table2Value_Y_id : a5Table2Value .Y .id = 3 := by rfl
@[simp] theorem a5Table2Value_Y_threeCycle : a5Table2Value .Y .threeCycle = 0 := by rfl
@[simp] theorem a5Table2Value_Y_doubleTrans : a5Table2Value .Y .doubleTrans = -1 := by rfl
@[simp] theorem a5Table2Value_Y_fiveCycleZ :
    a5Table2Value .Y .fiveCycleZ = (1 + Real.sqrt 5) / 2 := by rfl
@[simp] theorem a5Table2Value_Y_fiveCycleZ2 :
    a5Table2Value .Y .fiveCycleZ2 = (1 - Real.sqrt 5) / 2 := by rfl
@[simp] theorem a5Table2Value_Z_id : a5Table2Value .Z .id = 3 := by rfl
@[simp] theorem a5Table2Value_Z_threeCycle : a5Table2Value .Z .threeCycle = 0 := by rfl
@[simp] theorem a5Table2Value_Z_doubleTrans : a5Table2Value .Z .doubleTrans = -1 := by rfl
@[simp] theorem a5Table2Value_Z_fiveCycleZ :
    a5Table2Value .Z .fiveCycleZ = (1 - Real.sqrt 5) / 2 := by rfl
@[simp] theorem a5Table2Value_Z_fiveCycleZ2 :
    a5Table2Value .Z .fiveCycleZ2 = (1 + Real.sqrt 5) / 2 := by rfl

/-- The identity column of Table 2 gives the degree of each irreducible representation. -/
theorem a5Table2Value_id (ρ : A5Irrep) : a5Table2Value ρ .id = a5IrrepDeg ρ := by
  cases ρ <;> norm_num

private lemma complexEmbedding_golden_cases :
    (TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGolden =
        (1 + (Real.sqrt 5 : ℂ)) / 2 ∧
      TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGoldenGaloisConjugate =
        (1 - (Real.sqrt 5 : ℂ)) / 2) ∨
    (TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGolden =
        (1 - (Real.sqrt 5 : ℂ)) / 2 ∧
      TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGoldenGaloisConjugate =
        (1 + (Real.sqrt 5 : ℂ)) / 2) := by
  set z : ℂ := TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGolden
  set z' : ℂ :=
    TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGoldenGaloisConjugate
  have hsum : z + z' = 1 := by
    simpa [z, z'] using congrArg TauCeti.Cyclotomic.complexEmbedding
      TauCeti.alternatingGroupFiveGolden_add_galoisConjugate
  have hmul : z * z' = -1 := by
    simpa [z, z'] using congrArg TauCeti.Cyclotomic.complexEmbedding
      TauCeti.alternatingGroupFiveGolden_mul_galoisConjugate
  have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hquad : (z - (1 + (Real.sqrt 5 : ℂ)) / 2) * (z - (1 - (Real.sqrt 5 : ℂ)) / 2) = 0 := by
    have hz2 : z ^ 2 - z - 1 = 0 := by
      have hz' : z' = 1 - z := eq_sub_of_add_eq' hsum
      rw [hz'] at hmul; linear_combination -hmul
    linear_combination hz2 - (1 / 4 : ℂ) * hsq5
  rcases mul_eq_zero.mp hquad with h | h
  · left
    have hz : z = (1 + (Real.sqrt 5 : ℂ)) / 2 := sub_eq_zero.mp h
    exact ⟨hz, by linear_combination hsum - hz⟩
  · right
    have hz : z = (1 - (Real.sqrt 5 : ℂ)) / 2 := sub_eq_zero.mp h
    exact ⟨hz, by linear_combination hsum - hz⟩

private def a5RowPos : A5Irrep ≃ Fin TauCeti.alternatingGroupFiveClassData.numClasses where
  toFun
    | .U => ⟨0, by decide⟩
    | .Y => ⟨1, by decide⟩
    | .Z => ⟨2, by decide⟩
    | .V => ⟨3, by decide⟩
    | .W => ⟨4, by decide⟩
  invFun i := match i.val with
    | 0 => .U | 1 => .Y | 2 => .Z | 3 => .V | _ => .W
  left_inv ρ := by cases ρ <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def a5RowNeg : A5Irrep ≃ Fin TauCeti.alternatingGroupFiveClassData.numClasses where
  toFun
    | .U => ⟨0, by decide⟩
    | .Z => ⟨1, by decide⟩
    | .Y => ⟨2, by decide⟩
    | .V => ⟨3, by decide⟩
    | .W => ⟨4, by decide⟩
  invFun i := match i.val with
    | 0 => .U | 1 => .Z | 2 => .Y | 3 => .V | _ => .W
  left_inv ρ := by cases ρ <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def a5IrrepToTauCetiRow :
    A5Irrep ≃ Fin TauCeti.alternatingGroupFiveClassData.numClasses := by
  classical
  exact if TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGolden =
      (1 + (Real.sqrt 5 : ℂ)) / 2 then a5RowPos else a5RowNeg

private noncomputable def a5TauCetiRowPerm :
    Equiv.Perm (Fin (Nat.card (ConjClasses (alternatingGroup (Fin 5))))) :=
  Classical.choose
    (TauCeti.characterTable_unique_rows TauCeti.isCharacterTableSpec_alternatingGroupFive)

private lemma a5TauCetiRowPerm_spec :
    TauCeti.alternatingGroupFiveClassData.complexTableOfCyclotomic 5
        TauCeti.alternatingGroupFiveCandidateCharacterTable =
      (TauCeti.characterTable ℂ (alternatingGroup (Fin 5))).submatrix a5TauCetiRowPerm id :=
  Classical.choose_spec
    (TauCeti.characterTable_unique_rows TauCeti.isCharacterTableSpec_alternatingGroupFive)

/-- Equivalence identifying the Table 2 irreducible representations `U, V, W, Y, Z` with the
canonical `TauCeti` irreducible character indices of `A₅`. -/
noncomputable def a5IrrepEquiv :
    A5Irrep ≃ Fin (Nat.card (ConjClasses (alternatingGroup (Fin 5)))) :=
  (a5IrrepToTauCetiRow.trans
    (finCongr TauCeti.alternatingGroupFiveClassData.numClasses_eq_card_conjClasses)).trans
    a5TauCetiRowPerm

private lemma complexEmbedding_candidate_eq_table2 (ρ : A5Irrep) (c : A5Class) :
    TauCeti.Cyclotomic.complexEmbedding
        (TauCeti.alternatingGroupFiveCandidateCharacterTable (a5IrrepToTauCetiRow ρ)
          (a5ClassToTauCetiIdx c)) =
      a5Table2Value ρ c := by
  classical
  by_cases hφ :
      TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGolden =
        (1 + (Real.sqrt 5 : ℂ)) / 2
  · have hφ' :
        TauCeti.Cyclotomic.complexEmbedding TauCeti.alternatingGroupFiveGoldenGaloisConjugate =
          (1 - (Real.sqrt 5 : ℂ)) / 2 := by
      rcases complexEmbedding_golden_cases with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso
        have hsqrt : (Real.sqrt 5 : ℂ) = 0 := by linear_combination hφ.symm.trans h1
        have hsq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by norm_cast; exact Real.sq_sqrt (by norm_num)
        rw [hsqrt] at hsq; norm_num at hsq
    have hrow : a5IrrepToTauCetiRow ρ = a5RowPos ρ := by simp [a5IrrepToTauCetiRow, hφ]
    rw [hrow, TauCeti.alternatingGroupFiveCandidateCharacterTable_apply]
    cases ρ <;> cases c <;> simp [a5RowPos, a5ClassToTauCetiIdx, hφ, hφ', map_ofNat]
  · rcases complexEmbedding_golden_cases with ⟨h1, _⟩ | ⟨hφ1, hφ2⟩
    · exact absurd h1 hφ
    · have hrow : a5IrrepToTauCetiRow ρ = a5RowNeg ρ := by simp [a5IrrepToTauCetiRow, hφ]
      rw [hrow, TauCeti.alternatingGroupFiveCandidateCharacterTable_apply]
      cases ρ <;> cases c <;> simp [a5RowNeg, a5ClassToTauCetiIdx, hφ1, hφ2, map_ofNat]

/-- Every `TauCeti` irreducible character of `A₅`, indexed via `a5IrrepEquiv`, agrees on every
element `g ∈ A₅` with Table 2 (`a5Table2Value`). -/
theorem irreducibleCharacter_a5IrrepEquiv (ρ : A5Irrep) (g : alternatingGroup (Fin 5)) :
    TauCeti.irreducibleCharacter ℂ (a5IrrepEquiv ρ) g = a5Table2Value ρ (a5ClassOf g) := by
  have hsub := congrFun (congrFun a5TauCetiRowPerm_spec
    (finCongr TauCeti.alternatingGroupFiveClassData.numClasses_eq_card_conjClasses
      (a5IrrepToTauCetiRow ρ))) (ConjClasses.mk g)
  have hchar :
      TauCeti.irreducibleCharacter ℂ (a5IrrepEquiv ρ) g =
        TauCeti.Cyclotomic.complexEmbedding
          (TauCeti.alternatingGroupFiveCandidateCharacterTable (a5IrrepToTauCetiRow ρ)
            (a5ClassToTauCetiIdx (a5ClassOf g))) := by
    rw [← TauCeti.characterTable_apply]
    change (TauCeti.characterTable ℂ (alternatingGroup (Fin 5))).submatrix a5TauCetiRowPerm id
      (finCongr TauCeti.alternatingGroupFiveClassData.numClasses_eq_card_conjClasses
        (a5IrrepToTauCetiRow ρ)) (ConjClasses.mk g) = _
    rw [← hsub, TauCeti.ClassData.complexTableOfCyclotomic_apply,
      Equiv.symm_apply_apply, TauCeti.ClassData.equivConjClasses_symm_apply,
      TauCeti.ClassData.indexClass_mk, a5ClassToTauCetiIdx_a5ClassOf]
  rw [hchar, complexEmbedding_candidate_eq_table2]

/-- Entrywise evaluation of `TauCeti.characterTable ℂ (alternatingGroup (Fin 5))` via
`a5IrrepEquiv` and `a5ClassRep` matches Table 2 (`a5Table2Value`). -/
theorem characterTable_a5IrrepEquiv (ρ : A5Irrep) (c : A5Class) :
    TauCeti.characterTable ℂ (alternatingGroup (Fin 5)) (a5IrrepEquiv ρ)
        (ConjClasses.mk (a5ClassRep c)) =
      a5Table2Value ρ c := by
  rw [TauCeti.characterTable_apply, irreducibleCharacter_a5IrrepEquiv, a5ClassOf_rep]

/-- The `TauCeti` character degrees of `A₅`, indexed via `a5IrrepEquiv`, are `1, 4, 5, 3, 3`. -/
theorem characterDegree_a5IrrepEquiv (ρ : A5Irrep) :
    TauCeti.characterDegree ℂ (a5IrrepEquiv ρ) = a5IrrepDeg ρ := by
  have h := irreducibleCharacter_a5IrrepEquiv ρ 1
  rw [TauCeti.irreducibleCharacter_one, show a5ClassOf 1 = .id by decide, a5Table2Value_id] at h
  exact Nat.cast_injective h

end A5CharacterTable

end Papers.arxiv_2609_03292
