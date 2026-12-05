module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Irreducible
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Completely Distributive Lattices and $L$-Fuzzy Subsets

This module formalizes the order-theoretic and $L$-fuzzy set-theoretic foundations of
Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology*
(`arXiv:2604.08166v1`), Sections 2 and 3, under standard Lean axioms:

1. **Completely distributive lattices** (`CompletelyDistribLattice`): doubly indexed infinite
   distributivity of meets and joins, boundedness via empty joins and meets, fundamental algebraic
   lattice laws, complete linear orders and the real unit interval `Set.Icc (0 : ℝ) 1`, and a
   completeness counterexample on the rational unit interval `Set.Icc (0 : ℚ) 1`.
2. **Free bounded distributive lattices** (`FreeDistribLattice`): construction via lower sets in
   `(Finset S)ᵒᵈ` (equivalently upper sets of finite subsets ordered by forward inclusion), formal
   finite meets, generator embedding, canonical disjunctive normal form, universal property for
   finite generator sets, meet-primality of `⊥`, and the complete 6-element Hasse diagram of
   `FreeDistribLattice (Fin 2)`.
3. **Meet-prime elements and poset filters** (`InfPrime`, `posetGe`, `posetLe`, `posetGt`,
   `posetLt`, `posetEq`, and complements): bottom meet-primality criteria and poset filter sets.
4. **$L$-fuzzy subsets and cuts** (`FuzzySet.LFuzzySet`): crisp-subset order isomorphism over
   `Bool`, value sets, Zadeh unit-interval fuzzy sets, Cartesian products, pushforwards, preimages
   and their Galois connection, crisp-level indicators and fuzzy singletons, chromatic datasets in
   $\mathbb{R}^d$, filter cuts, support and core, cut properties, strict-inclusion witness for
   meets, and the contravariant cut functor `Lᵒᵖ ⥤ Set X`.

## Main declarations

- `Papers.arxiv_2604_08166.FreeDistribLattice`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.formalMeet`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.gen`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.eq_biSup_formalMeet`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.lift`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.existsUnique_boundedLatticeHom`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.infPrime_bot`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.card_fin2`.
- `Papers.arxiv_2604_08166.not_exists_isLUB_unitIntervalRat`,
  `Papers.arxiv_2604_08166.infPrime_bot_iff`,
  `Papers.arxiv_2604_08166.posetGe`, `Papers.arxiv_2604_08166.posetNotGe`.
- `Papers.arxiv_2604_08166.crispBoolOrderIso`, `Papers.arxiv_2604_08166.fuzzyValueSet`,
  `Papers.arxiv_2604_08166.ZadehFuzzySet`, `Papers.arxiv_2604_08166.fuzzyProd`,
  `Papers.arxiv_2604_08166.fuzzyComap`, `Papers.arxiv_2604_08166.crispIndicator`,
  `Papers.arxiv_2604_08166.fuzzySingleton`, `Papers.arxiv_2604_08166.ChromaticDataset`,
  `Papers.arxiv_2604_08166.chromaticFuzzySet`, `Papers.arxiv_2604_08166.fuzzySupport`,
  `Papers.arxiv_2604_08166.fuzzyCore`, `Papers.arxiv_2604_08166.cutFunctor`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):

- `\label{sec:cdl}` (Section 2, Definition 2.1, Definition 2.5):
  `Papers.arxiv_2604_08166.cdl_iInf_iSup_eq`, `Papers.arxiv_2604_08166.cdl_iSup_iInf_eq`,
  `Papers.arxiv_2604_08166.cdl_sSup_empty_eq_bot`,
  `Papers.arxiv_2604_08166.cdl_sInf_empty_eq_top`,
  `Papers.arxiv_2604_08166.infPrime_bot_iff`,
  `Papers.arxiv_2604_08166.infPrime_bot_of_completeLinearOrder`,
  `Papers.arxiv_2604_08166.infPrime_bot_unitInterval`,
  `Papers.arxiv_2604_08166.infPrime_bot_bool`.
- `\label{thm:lattices_laws}` (Theorem 2.2):
  `Papers.arxiv_2604_08166.cdl_le_iff_sup_eq`, `Papers.arxiv_2604_08166.cdl_le_iff_inf_eq`,
  `Papers.arxiv_2604_08166.cdl_sup_idem`, `Papers.arxiv_2604_08166.cdl_inf_idem`,
  `Papers.arxiv_2604_08166.cdl_sup_comm`, `Papers.arxiv_2604_08166.cdl_inf_comm`,
  `Papers.arxiv_2604_08166.cdl_sup_assoc`, `Papers.arxiv_2604_08166.cdl_inf_assoc`,
  `Papers.arxiv_2604_08166.cdl_sup_inf_self`, `Papers.arxiv_2604_08166.cdl_inf_sup_self`,
  `Papers.arxiv_2604_08166.cdl_lattice_laws`.
- `\label{exa:totally}` (Example 2.3):
  `Papers.arxiv_2604_08166.completelyDistribLatticeOfCompleteLinearOrder`,
  `Papers.arxiv_2604_08166.unitInterval_coe_sSup`,
  `Papers.arxiv_2604_08166.unitInterval_coe_sInf`,
  `Papers.arxiv_2604_08166.unitInterval_coe_bot`,
  `Papers.arxiv_2604_08166.unitInterval_coe_top`,
  `Papers.arxiv_2604_08166.not_exists_isLUB_unitIntervalRat`.
- `\label{def:fdl}` (Definition 2.4):
  `Papers.arxiv_2604_08166.FreeDistribLattice`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.formalMeet`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.gen`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.gen_injective`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.formalMeet_eq_biInf_gen`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.eq_biSup_formalMeet`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.eq_biSup_biInf_gen`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.carrierFinset`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.lift`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.existsUnique_boundedLatticeHom`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.infPrime_bot`.
- `\label{fig:f2lattice}` (Figure 1):
  `Papers.arxiv_2604_08166.FreeDistribLattice.not_gen_zero_le_gen_one_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.not_gen_one_le_gen_zero_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.eq_six_elements_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.nodup_six_elements_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.univ_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.card_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_bot_inf_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_inf_gen_zero_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_inf_gen_one_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_gen_zero_sup_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_gen_one_sup_fin2`,
  `Papers.arxiv_2604_08166.FreeDistribLattice.covBy_sup_top_fin2`.
- `\label{def:Lfilter}` (Definition 2.6):
  `Papers.arxiv_2604_08166.posetGe`, `Papers.arxiv_2604_08166.posetLe`,
  `Papers.arxiv_2604_08166.posetGt`, `Papers.arxiv_2604_08166.posetLt`,
  `Papers.arxiv_2604_08166.posetEq`, `Papers.arxiv_2604_08166.posetNotGe`,
  `Papers.arxiv_2604_08166.posetNotLe`, `Papers.arxiv_2604_08166.posetNotGt`,
  `Papers.arxiv_2604_08166.posetNotLt`, `Papers.arxiv_2604_08166.posetNe`.
- `\label{sec:lfuzzysubsets}`, `\label{def:Lfuzzysubset}` (Section 3, Definition 3.1):
  `Papers.arxiv_2604_08166.crispBoolOrderIso`, `Papers.arxiv_2604_08166.fuzzyValueSet`.
- `\label{exa:zadehfuzzy}` (Example 3.2):
  `Papers.arxiv_2604_08166.ZadehFuzzySet`,
  `Papers.arxiv_2604_08166.isUnitIntervalValued_zadehFuzzySet`,
  `Papers.arxiv_2604_08166.zadehFuzzySetOrderIso`.
- `\label{def:fuzzy_operations}` (Definition 3.3):
  `Papers.arxiv_2604_08166.fuzzy_le_iff`, `Papers.arxiv_2604_08166.fuzzy_sup_apply`,
  `Papers.arxiv_2604_08166.fuzzy_inf_apply`, `Papers.arxiv_2604_08166.fuzzyProd`,
  `Papers.arxiv_2604_08166.fuzzyMap_apply_eq_biSup`, `Papers.arxiv_2604_08166.fuzzyComap`,
  `Papers.arxiv_2604_08166.fuzzyComap_id`, `Papers.arxiv_2604_08166.fuzzyComap_comp`,
  `Papers.arxiv_2604_08166.map_le_iff_le_fuzzyComap`,
  `Papers.arxiv_2604_08166.galoisConnection_map_fuzzyComap`.
- `\label{def:fuzzysingleton}` (Definition 3.4):
  `Papers.arxiv_2604_08166.crispIndicator`, `Papers.arxiv_2604_08166.fuzzySingleton`.
- `\label{exa:fdlfuzzy}` (Example 3.5):
  `Papers.arxiv_2604_08166.ChromaticDataset`, `Papers.arxiv_2604_08166.chromaticFuzzySet`,
  `Papers.arxiv_2604_08166.ChromaticDataset.toFuzzySet`,
  `Papers.arxiv_2604_08166.weakCut_chromaticFuzzySet_gen`,
  `Papers.arxiv_2604_08166.bichromaticPlanarExample`.
- `\label{def:mufilter}` (Definition 3.6):
  `Papers.arxiv_2604_08166.weakCut_eq_preimage_posetGe`,
  `Papers.arxiv_2604_08166.strictCut_eq_preimage_posetGt`,
  `Papers.arxiv_2604_08166.fuzzyCutLe`, `Papers.arxiv_2604_08166.fuzzyCutLt`,
  `Papers.arxiv_2604_08166.fuzzyCutEq`, `Papers.arxiv_2604_08166.fuzzyCutNotGe`,
  `Papers.arxiv_2604_08166.fuzzyCutNotLe`, `Papers.arxiv_2604_08166.fuzzyCutNotGt`,
  `Papers.arxiv_2604_08166.fuzzyCutNotLt`, `Papers.arxiv_2604_08166.fuzzyCutNe`,
  `Papers.arxiv_2604_08166.fuzzySupport`,
  `Papers.arxiv_2604_08166.fuzzySupport_eq_fuzzyCutNe_bot`,
  `Papers.arxiv_2604_08166.fuzzySupport_eq_biUnion_weakCut`,
  `Papers.arxiv_2604_08166.fuzzyCore`,
  `Papers.arxiv_2604_08166.fuzzyCore_eq_weakCut_top`,
  `Papers.arxiv_2604_08166.fuzzy_eq_sSup_weakCut`.
- `\label{prop:subsetsproperties}` (Proposition 3.7):
  `Papers.arxiv_2604_08166.weakCut_subset_of_le`,
  `Papers.arxiv_2604_08166.weakCut_sSup`,
  `Papers.arxiv_2604_08166.biUnion_weakCut_subset_weakCut_sInf`,
  `Papers.arxiv_2604_08166.exists_biUnion_weakCut_ssubset_weakCut_sInf`,
  `Papers.arxiv_2604_08166.cutFunctor`.

## Formalization Notes

- `arXiv:2604.08166v1`, Section 2, Example 2.3: the source text states that
  every bounded totally ordered set is a completely distributive lattice with arbitrary meets and
  joins given by infima and suprema. For infinite bounded chains, order-completeness
  (`CompleteLinearOrder`) is also needed: `not_exists_isLUB_unitIntervalRat` exhibits a subset of
  the bounded linear order `Set.Icc (0 : ℚ) 1` having no least upper bound in `Set.Icc (0 : ℚ) 1`.
  With completeness assumed, `completelyDistribLatticeOfCompleteLinearOrder` (and its real unit
  interval specialization on `Set.Icc (0 : ℝ) 1`) holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2604_08166

/-! ### Completely Distributive Lattices and Basic Laws -/

section CompletelyDistribLattice

variable {I J L : Type*} [CompletelyDistribLattice L]

/-- Doubly indexed distributivity of arbitrary meets over arbitrary joins in a completely
distributive lattice. -/
theorem cdl_iInf_iSup_eq (ℓ : I → J → L) :
    (⨅ i : I, ⨆ j : J, ℓ i j) = ⨆ f : I → J, ⨅ i : I, ℓ i (f i) := iInf_iSup_eq

/-- Doubly indexed distributivity of arbitrary joins over arbitrary meets in a completely
distributive lattice. -/
theorem cdl_iSup_iInf_eq (ℓ : I → J → L) :
    (⨆ i : I, ⨅ j : J, ℓ i j) = ⨅ f : I → J, ⨆ i : I, ℓ i (f i) := iSup_iInf_eq

variable (L) in
/-- In a completely distributive lattice, `sSup ∅` is the least element `⊥`. -/
theorem cdl_sSup_empty_eq_bot : sSup (∅ : Set L) = ⊥ := sSup_empty

variable (L) in
/-- In a completely distributive lattice, `sInf ∅` is the greatest element `⊤`. -/
theorem cdl_sInf_empty_eq_top : sInf (∅ : Set L) = ⊤ := sInf_empty

/-- Connecting law for joins in a completely distributive lattice: `ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊔ ℓ₂ = ℓ₂`. -/
theorem cdl_le_iff_sup_eq (ℓ₁ ℓ₂ : L) : ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊔ ℓ₂ = ℓ₂ := sup_eq_right.symm

/-- Connecting law for meets in a completely distributive lattice: `ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊓ ℓ₂ = ℓ₁`. -/
theorem cdl_le_iff_inf_eq (ℓ₁ ℓ₂ : L) : ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊓ ℓ₂ = ℓ₁ := inf_eq_left.symm

/-- Idempotency of binary joins in a completely distributive lattice. -/
theorem cdl_sup_idem (ℓ : L) : ℓ ⊔ ℓ = ℓ := sup_idem ℓ

/-- Idempotency of binary meets in a completely distributive lattice. -/
theorem cdl_inf_idem (ℓ : L) : ℓ ⊓ ℓ = ℓ := inf_idem ℓ

/-- Commutativity of binary joins in a completely distributive lattice. -/
theorem cdl_sup_comm (ℓ₁ ℓ₂ : L) : ℓ₁ ⊔ ℓ₂ = ℓ₂ ⊔ ℓ₁ := sup_comm ℓ₁ ℓ₂

/-- Commutativity of binary meets in a completely distributive lattice. -/
theorem cdl_inf_comm (ℓ₁ ℓ₂ : L) : ℓ₁ ⊓ ℓ₂ = ℓ₂ ⊓ ℓ₁ := inf_comm ℓ₁ ℓ₂

/-- Associativity of binary joins in a completely distributive lattice. -/
theorem cdl_sup_assoc (ℓ₁ ℓ₂ ℓ₃ : L) : (ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃ = ℓ₁ ⊔ (ℓ₂ ⊔ ℓ₃) := sup_assoc ℓ₁ ℓ₂ ℓ₃

/-- Associativity of binary meets in a completely distributive lattice. -/
theorem cdl_inf_assoc (ℓ₁ ℓ₂ ℓ₃ : L) : (ℓ₁ ⊓ ℓ₂) ⊓ ℓ₃ = ℓ₁ ⊓ (ℓ₂ ⊓ ℓ₃) := inf_assoc ℓ₁ ℓ₂ ℓ₃

/-- Join-over-meet absorption in a completely distributive lattice. -/
theorem cdl_sup_inf_self (ℓ₁ ℓ₂ : L) : ℓ₁ ⊔ (ℓ₁ ⊓ ℓ₂) = ℓ₁ := sup_inf_self

/-- Meet-over-join absorption in a completely distributive lattice. -/
theorem cdl_inf_sup_self (ℓ₁ ℓ₂ : L) : ℓ₁ ⊓ (ℓ₁ ⊔ ℓ₂) = ℓ₁ := inf_sup_self

/-- Bundled algebraic lattice laws (connecting equivalences, idempotency, commutativity,
associativity, and absorption) in a completely distributive lattice. -/
theorem cdl_lattice_laws (ℓ₁ ℓ₂ ℓ₃ : L) :
    ((ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊔ ℓ₂ = ℓ₂) ∧ (ℓ₁ ≤ ℓ₂ ↔ ℓ₁ ⊓ ℓ₂ = ℓ₁)) ∧
    (ℓ₁ ⊔ ℓ₁ = ℓ₁ ∧ ℓ₁ ⊓ ℓ₁ = ℓ₁) ∧
    (ℓ₁ ⊔ ℓ₂ = ℓ₂ ⊔ ℓ₁ ∧ ℓ₁ ⊓ ℓ₂ = ℓ₂ ⊓ ℓ₁) ∧
    ((ℓ₁ ⊔ ℓ₂) ⊔ ℓ₃ = ℓ₁ ⊔ (ℓ₂ ⊔ ℓ₃) ∧ (ℓ₁ ⊓ ℓ₂) ⊓ ℓ₃ = ℓ₁ ⊓ (ℓ₂ ⊓ ℓ₃)) ∧
    (ℓ₁ ⊔ (ℓ₁ ⊓ ℓ₂) = ℓ₁ ∧ ℓ₁ ⊓ (ℓ₁ ⊔ ℓ₂) = ℓ₁) :=
  ⟨⟨cdl_le_iff_sup_eq ℓ₁ ℓ₂, cdl_le_iff_inf_eq ℓ₁ ℓ₂⟩,
   ⟨cdl_sup_idem ℓ₁, cdl_inf_idem ℓ₁⟩,
   ⟨cdl_sup_comm ℓ₁ ℓ₂, cdl_inf_comm ℓ₁ ℓ₂⟩,
   ⟨cdl_sup_assoc ℓ₁ ℓ₂ ℓ₃, cdl_inf_assoc ℓ₁ ℓ₂ ℓ₃⟩,
   ⟨cdl_sup_inf_self ℓ₁ ℓ₂, cdl_inf_sup_self ℓ₁ ℓ₂⟩⟩

end CompletelyDistribLattice

/-! ### Complete Linear Orders, the Real Unit Interval, and Rational Incompleteness -/

section TotallyOrderedCDL

/-- Every complete linear order carries a canonical completely distributive lattice structure. -/
@[instance_reducible]
def completelyDistribLatticeOfCompleteLinearOrder (L : Type*) [CompleteLinearOrder L] :
    CompletelyDistribLattice L := inferInstance

/-- On the real unit interval `Set.Icc (0 : ℝ) 1`, the supremum of any nonempty subset agrees with
the real supremum of its underlying image in `ℝ`. -/
theorem unitInterval_coe_sSup {S : Set (Set.Icc (0 : ℝ) 1)} (hS : S.Nonempty) :
    ((sSup S : Set.Icc (0 : ℝ) 1) : ℝ) = sSup ((↑) '' S : Set ℝ) :=
  Set.Icc.coe_sSup zero_le_one hS

/-- On the real unit interval `Set.Icc (0 : ℝ) 1`, the infimum of any nonempty subset agrees with
the real infimum of its underlying image in `ℝ`. -/
theorem unitInterval_coe_sInf {S : Set (Set.Icc (0 : ℝ) 1)} (hS : S.Nonempty) :
    ((sInf S : Set.Icc (0 : ℝ) 1) : ℝ) = sInf ((↑) '' S : Set ℝ) :=
  Set.Icc.coe_sInf zero_le_one hS

/-- The bottom element of `Set.Icc (0 : ℝ) 1` has real value `0`. -/
@[scoped simp] theorem unitInterval_coe_bot : ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := rfl

/-- The top element of `Set.Icc (0 : ℝ) 1` has real value `1`. -/
@[scoped simp] theorem unitInterval_coe_top : ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := rfl

private lemma two_mul_sq_ne_one_rat (r : ℚ) : 2 * r ^ 2 ≠ 1 := by
  intro h
  have hden_pos : 0 < r.den := r.den_pos
  have hq : 2 * (r.num : ℚ) ^ 2 = (r.den : ℚ) ^ 2 := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden_ne), one_mul] at h
    exact h
  have hz : 2 * r.num ^ 2 = (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : 2 * r.num.natAbs ^ 2 = r.den ^ 2 := by
    have habs : (r.num.natAbs : ℤ) ^ 2 = r.num ^ 2 := Int.natAbs_pow_two r.num
    exact_mod_cast (by rw [habs, hz] : (2 : ℤ) * (r.num.natAbs : ℤ) ^ 2 = (r.den : ℤ) ^ 2)
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨r.num.natAbs ^ 2, hn.symm⟩
  have hk_eq : r.num.natAbs ^ 2 = 2 * k ^ 2 := by
    have hmul : 2 * r.num.natAbs ^ 2 = 2 * (2 * k ^ 2) := by rw [hn, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
  have hdvd_num : 2 ∣ r.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hk_eq⟩
  have hdvd_gcd : 2 ∣ r.num.natAbs.gcd r.den := Nat.dvd_gcd hdvd_num ⟨k, hk⟩
  rw [r.reduced] at hdvd_gcd
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd_gcd) (by decide)

/-- The rational unit interval `Set.Icc (0 : ℚ) 1` is a bounded linear order in which the subset
`{q : Set.Icc (0 : ℚ) 1 | 2 * (q : ℚ) ^ 2 < 1}` admits no least upper bound, witnessing that
bounded totally ordered sets require completeness to form completely distributive lattices. -/
theorem not_exists_isLUB_unitIntervalRat :
    ¬ ∃ u : Set.Icc (0 : ℚ) 1, IsLUB {q : Set.Icc (0 : ℚ) 1 | 2 * (q : ℚ) ^ 2 < 1} u := by
  rintro ⟨u, hu⟩
  let S : Set (Set.Icc (0 : ℚ) 1) := {q : Set.Icc (0 : ℚ) 1 | 2 * (q : ℚ) ^ 2 < 1}
  have hu0 : (0 : ℚ) ≤ u.1 := u.2.1
  have hu1 : (u : ℚ) ≤ 1 := u.2.2
  rcases lt_trichotomy (2 * (u : ℚ) ^ 2) 1 with hlt | heq | hgt
  · have hlt1 : (u : ℚ) < 1 := by
      rcases eq_or_lt_of_le hu1 with heq1 | hlt1
      · exfalso; rw [heq1] at hlt; norm_num at hlt
      · exact hlt1
    let ε : ℚ := min ((1 - (u : ℚ)) / 2) ((1 - 2 * (u : ℚ) ^ 2) / 6)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le1 : ε ≤ (1 - (u : ℚ)) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ (1 - 2 * (u : ℚ) ^ 2) / 6 := min_le_right _ _
    let q' : Set.Icc (0 : ℚ) 1 := ⟨(u : ℚ) + ε, by linarith, by linarith⟩
    have hq'_mem : q' ∈ S := by change 2 * ((u : ℚ) + ε) ^ 2 < 1; nlinarith
    have hle : q' ≤ u := hu.1 hq'_mem
    change (u : ℚ) + ε ≤ (u : ℚ) at hle
    linarith
  · exact two_mul_sq_ne_one_rat u.1 heq
  · have hu_pos : 0 < (u : ℚ) := by
      rcases eq_or_lt_of_le hu0 with heq0 | hpos
      · exfalso; rw [← heq0] at hgt; norm_num at hgt
      · exact hpos
    let ε : ℚ := min ((u : ℚ) / 2) ((2 * (u : ℚ) ^ 2 - 1) / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le1 : ε ≤ (u : ℚ) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ (2 * (u : ℚ) ^ 2 - 1) / 4 := min_le_right _ _
    let u' : Set.Icc (0 : ℚ) 1 := ⟨(u : ℚ) - ε, by linarith, by linarith⟩
    have hu'_ub : u' ∈ upperBounds S := by
      intro q hq
      have hq_sq : 2 * (q : ℚ) ^ 2 < 1 := hq
      have hq0 : 0 ≤ (q : ℚ) := q.2.1
      change (q : ℚ) ≤ (u : ℚ) - ε
      by_contra hnot; push Not at hnot; nlinarith
    have hle : u ≤ u' := hu.2 hu'_ub
    change (u : ℚ) ≤ (u : ℚ) - ε at hle
    linarith

end TotallyOrderedCDL

/-! ### Free Bounded Distributive Lattices and `FreeDistribLattice (Fin 2)` -/

/-- The free bounded distributive lattice generated by a type `S`, realized as the completely
distributive lattice of lower sets in `(Finset S)ᵒᵈ` (equivalently, upper sets of finite subsets
of `S` ordered by forward inclusion `⊆`). -/
def FreeDistribLattice (S : Type*) : Type _ := LowerSet ((Finset S)ᵒᵈ)

namespace FreeDistribLattice

variable {S : Type*}

/-- Set-like membership of dual finite subsets in an element of `FreeDistribLattice S`. -/
instance instSetLike : SetLike (FreeDistribLattice S) (Finset S)ᵒᵈ :=
  inferInstanceAs (SetLike (LowerSet (Finset S)ᵒᵈ) (Finset S)ᵒᵈ)

/-- Complete lattice structure on `FreeDistribLattice S`, with joins given by set unions and meets
given by set intersections. -/
instance instCompleteLattice : CompleteLattice (FreeDistribLattice S) :=
  inferInstanceAs (CompleteLattice (LowerSet (Finset S)ᵒᵈ))

/-- Completely distributive lattice structure on `FreeDistribLattice S`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (FreeDistribLattice S) :=
  inferInstanceAs (CompletelyDistribLattice (LowerSet (Finset S)ᵒᵈ))

/-- Default bottom inhabitant of `FreeDistribLattice S`. -/
instance instInhabited : Inhabited (FreeDistribLattice S) := ⟨⊥⟩

/-- Classical decidable equality on `FreeDistribLattice S`. -/
noncomputable instance instDecidableEq : DecidableEq (FreeDistribLattice S) := Classical.decEq _

/-- Classical decidable order relation on `FreeDistribLattice S`. -/
noncomputable instance instDecidableLE : DecidableLE (FreeDistribLattice S) := Classical.decRel _

/-- When `S` is a finite type, `FreeDistribLattice S` is finite. -/
noncomputable instance instFintype [Fintype S] : Fintype (FreeDistribLattice S) :=
  Fintype.ofInjective (fun ℓ : FreeDistribLattice S ↦ (ℓ : Set (Finset S)ᵒᵈ)) SetLike.coe_injective

/-- Extensionality for `FreeDistribLattice S` in terms of dual finite-subset membership. -/
@[ext]
theorem ext {ℓ₁ ℓ₂ : FreeDistribLattice S} (h : ∀ A : (Finset S)ᵒᵈ, A ∈ ℓ₁ ↔ A ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := SetLike.ext h

/-- Every `ℓ : FreeDistribLattice S` is a lower set in `(Finset S)ᵒᵈ`. -/
theorem isLowerSet (ℓ : FreeDistribLattice S) : IsLowerSet (ℓ : Set (Finset S)ᵒᵈ) :=
  LowerSet.lower ℓ

/-- Order characterization on `FreeDistribLattice S` via forward subset inclusion. -/
lemma le_iff_subset {ℓ₁ ℓ₂ : FreeDistribLattice S} :
    ℓ₁ ≤ ℓ₂ ↔ (ℓ₁ : Set (Finset S)ᵒᵈ) ⊆ (ℓ₂ : Set (Finset S)ᵒᵈ) := Iff.rfl

@[simp] lemma notMem_bot (A : (Finset S)ᵒᵈ) : A ∉ (⊥ : FreeDistribLattice S) := LowerSet.notMem_bot

@[simp] lemma mem_top (A : (Finset S)ᵒᵈ) : A ∈ (⊤ : FreeDistribLattice S) := LowerSet.mem_top

@[simp, grind =] lemma mem_sup_iff {ℓ₁ ℓ₂ : FreeDistribLattice S} {A : (Finset S)ᵒᵈ} :
    A ∈ ℓ₁ ⊔ ℓ₂ ↔ A ∈ ℓ₁ ∨ A ∈ ℓ₂ := Iff.rfl

@[simp, grind =] lemma mem_inf_iff {ℓ₁ ℓ₂ : FreeDistribLattice S} {A : (Finset S)ᵒᵈ} :
    A ∈ ℓ₁ ⊓ ℓ₂ ↔ A ∈ ℓ₁ ∧ A ∈ ℓ₂ := Iff.rfl

@[simp, grind =] lemma mem_sSup_iff {U : Set (FreeDistribLattice S)} {A : (Finset S)ᵒᵈ} :
    A ∈ sSup U ↔ ∃ ℓ ∈ U, A ∈ ℓ := LowerSet.mem_sSup_iff

@[simp, grind =] lemma mem_sInf_iff {U : Set (FreeDistribLattice S)} {A : (Finset S)ᵒᵈ} :
    A ∈ sInf U ↔ ∀ ℓ ∈ U, A ∈ ℓ := LowerSet.mem_sInf_iff

@[simp, grind =]
lemma mem_iSup_iff {ι : Sort*} {f : ι → FreeDistribLattice S} {A : (Finset S)ᵒᵈ} :
    A ∈ (⨆ i, f i) ↔ ∃ i, A ∈ f i := LowerSet.mem_iSup_iff

@[simp, grind =]
lemma mem_iInf_iff {ι : Sort*} {f : ι → FreeDistribLattice S} {A : (Finset S)ᵒᵈ} :
    A ∈ (⨅ i, f i) ↔ ∀ i, A ∈ f i := LowerSet.mem_iInf_iff

/-- `FreeDistribLattice S` is nontrivial for every generator type `S` (since `⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial (FreeDistribLattice S) :=
  ⟨⟨⊥, ⊤, fun h ↦ notMem_bot (OrderDual.toDual ∅) (h ▸ mem_top _)⟩⟩

/-- The formal finite meet `⋀ T` of a finite subset `T : Finset S` in `FreeDistribLattice S`,
represented as `LowerSet.Iic (OrderDual.toDual T)`, consisting of all `A : (Finset S)ᵒᵈ` with
`T ⊆ OrderDual.ofDual A`. -/
def formalMeet (T : Finset S) : FreeDistribLattice S := LowerSet.Iic (OrderDual.toDual T)

lemma formalMeet_def (T : Finset S) : formalMeet T = LowerSet.Iic (OrderDual.toDual T) := rfl

@[simp, grind =] lemma mem_formalMeet_iff {T : Finset S} {A : (Finset S)ᵒᵈ} :
    A ∈ formalMeet T ↔ T ⊆ OrderDual.ofDual A := Iff.rfl

/-- The formal empty meet `formalMeet ∅` is the top element `⊤` of `FreeDistribLattice S`. -/
@[simp, grind =]
theorem formalMeet_empty : formalMeet (∅ : Finset S) = ⊤ := by ext A; simp

/-- Formal meets convert finite-set unions into binary lattice meets. -/
theorem formalMeet_union [DecidableEq S] (T₁ T₂ : Finset S) :
    formalMeet (T₁ ∪ T₂) = formalMeet T₁ ⊓ formalMeet T₂ := by
  ext A; simp [Finset.union_subset_iff]

/-- Order reversal of formal meets: `formalMeet T₁ ≤ formalMeet T₂ ↔ T₂ ⊆ T₁`. -/
@[simp, grind =]
theorem formalMeet_le_formalMeet_iff {T₁ T₂ : Finset S} :
    formalMeet T₁ ≤ formalMeet T₂ ↔ T₂ ⊆ T₁ :=
  ⟨fun h ↦ mem_formalMeet_iff.mp (h (mem_formalMeet_iff.mpr Finset.Subset.rfl)),
   fun h _ hA ↦ h.trans hA⟩

/-- The canonical generator embedding `S → FreeDistribLattice S`, sending `x` to
`formalMeet {x}`. -/
def gen (x : S) : FreeDistribLattice S := formalMeet {x}

lemma gen_def (x : S) : gen x = formalMeet {x} := rfl

@[simp, grind =] lemma mem_gen_iff {x : S} {A : (Finset S)ᵒᵈ} :
    A ∈ gen x ↔ x ∈ OrderDual.ofDual A := by simp [gen_def]

/-- Two generators in `FreeDistribLattice S` satisfy `gen x ≤ gen y` if and only if `x = y`. -/
@[simp, grind =]
theorem gen_le_gen_iff {x y : S} : gen x ≤ gen y ↔ x = y := by
  rw [gen_def, gen_def, formalMeet_le_formalMeet_iff, Finset.singleton_subset_iff,
    Finset.mem_singleton, eq_comm]

/-- The generator map `gen : S → FreeDistribLattice S` is injective. -/
theorem gen_injective : Function.Injective (gen : S → FreeDistribLattice S) :=
  fun _ _ h ↦ gen_le_gen_iff.mp h.le

/-- Every formal finite meet `formalMeet T` equals the infimum `⨅ x ∈ T, gen x` of the generators
in `T`. -/
theorem formalMeet_eq_biInf_gen (T : Finset S) : formalMeet T = ⨅ x ∈ T, gen x := by
  ext A; simp [Finset.subset_iff]

/-- Every formal finite meet `formalMeet T` equals `T.inf gen`. -/
theorem formalMeet_eq_finset_inf_gen (T : Finset S) : formalMeet T = T.inf gen := by
  rw [Finset.inf_eq_iInf, formalMeet_eq_biInf_gen]

/-- Canonical disjunctive normal form in terms of formal meets: every element of
`FreeDistribLattice S` is the supremum of the formal meets belonging to it. -/
theorem eq_biSup_formalMeet (ℓ : FreeDistribLattice S) :
    ℓ = ⨆ T ∈ (ℓ : Set (Finset S)ᵒᵈ), formalMeet (OrderDual.ofDual T) := by
  ext A
  simp only [mem_iSup_iff, exists_prop, mem_formalMeet_iff]
  exact ⟨fun hA ↦ ⟨A, hA, Finset.Subset.rfl⟩, fun ⟨T, hT, hTA⟩ ↦ ℓ.isLowerSet hTA hT⟩

/-- Canonical disjunctive normal form in terms of generators: every element of
`FreeDistribLattice S` is a join of finite meets of generators. -/
theorem eq_biSup_biInf_gen (ℓ : FreeDistribLattice S) :
    ℓ = ⨆ T ∈ (ℓ : Set (Finset S)ᵒᵈ), ⨅ x ∈ OrderDual.ofDual T, gen x := by
  simpa only [formalMeet_eq_biInf_gen] using eq_biSup_formalMeet ℓ

section UniversalProperty

variable {D : Type*} [DistribLattice D] [BoundedOrder D]

private lemma map_finset_sup_boundedLatticeHom {α : Type*} (s : Finset α)
    (g : α → FreeDistribLattice S) (ψ : BoundedLatticeHom (FreeDistribLattice S) D) :
    ψ (s.sup g) = s.sup (fun a ↦ ψ (g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [Finset.sup_insert, map_sup, ih]

private lemma map_finset_inf_boundedLatticeHom {α : Type*} (s : Finset α)
    (g : α → FreeDistribLattice S) (ψ : BoundedLatticeHom (FreeDistribLattice S) D) :
    ψ (s.inf g) = s.inf (fun a ↦ ψ (g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [Finset.inf_insert, map_inf, ih]

variable [Finite S]

/-- Finite set of dual finite subsets belonging to `ℓ : FreeDistribLattice S` when `S` is
finite. -/
noncomputable def carrierFinset (ℓ : FreeDistribLattice S) : Finset (Finset S)ᵒᵈ :=
  let _ := Fintype.ofFinite S
  (Set.toFinite (ℓ : Set (Finset S)ᵒᵈ)).toFinset

@[simp, grind =]
lemma mem_carrierFinset_iff {ℓ : FreeDistribLattice S} {A : (Finset S)ᵒᵈ} :
    A ∈ carrierFinset ℓ ↔ A ∈ ℓ := by
  simp [carrierFinset]

private lemma eq_sup_carrierFinset_formalMeet (ℓ : FreeDistribLattice S) :
    ℓ = (carrierFinset ℓ).sup (fun A ↦ formalMeet (OrderDual.ofDual A)) := by
  rw [Finset.sup_eq_iSup]
  ext A
  simp only [mem_iSup_iff, mem_carrierFinset_iff, exists_prop, mem_formalMeet_iff]
  exact ⟨fun hA ↦ ⟨A, hA, Finset.Subset.rfl⟩, fun ⟨T, hT, hTA⟩ ↦ ℓ.isLowerSet hTA hT⟩

/-- The canonical bounded lattice homomorphism `FreeDistribLattice S → D` extending a map
`f : S → D` from a finite generator type `S` into any bounded distributive lattice `D`. -/
noncomputable def lift (f : S → D) : BoundedLatticeHom (FreeDistribLattice S) D where
  toFun ℓ := (carrierFinset ℓ).sup (fun A ↦ (OrderDual.ofDual A).inf f)
  map_sup' ℓ₁ ℓ₂ := by
    classical
    have hunion : carrierFinset (ℓ₁ ⊔ ℓ₂) = carrierFinset ℓ₁ ∪ carrierFinset ℓ₂ := by
      ext A; simp
    rw [hunion, Finset.sup_union]
  map_inf' ℓ₁ ℓ₂ := by
    classical
    refine le_antisymm ?_ ?_
    · refine le_inf (Finset.sup_mono fun A hA ↦ ?_) (Finset.sup_mono fun A hA ↦ ?_)
      · rw [mem_carrierFinset_iff] at hA ⊢; exact hA.1
      · rw [mem_carrierFinset_iff] at hA ⊢; exact hA.2
    · rw [Finset.sup_inf_distrib_right]
      refine Finset.sup_le fun A₁ hA₁ ↦ ?_
      rw [Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun A₂ hA₂ ↦ ?_
      rw [mem_carrierFinset_iff] at hA₁ hA₂
      let B : (Finset S)ᵒᵈ := OrderDual.toDual (OrderDual.ofDual A₁ ∪ OrderDual.ofDual A₂)
      have hB₁ : B ∈ ℓ₁ := ℓ₁.isLowerSet Finset.subset_union_left hA₁
      have hB₂ : B ∈ ℓ₂ := ℓ₂.isLowerSet Finset.subset_union_right hA₂
      have hB_mem : B ∈ carrierFinset (ℓ₁ ⊓ ℓ₂) := mem_carrierFinset_iff.mpr ⟨hB₁, hB₂⟩
      calc
        (OrderDual.ofDual A₁).inf f ⊓ (OrderDual.ofDual A₂).inf f
            = (OrderDual.ofDual B).inf f := Finset.inf_union.symm
        _ ≤ (carrierFinset (ℓ₁ ⊓ ℓ₂)).sup (fun A ↦ (OrderDual.ofDual A).inf f) :=
            Finset.le_sup (f := fun A : (Finset S)ᵒᵈ ↦ (OrderDual.ofDual A).inf f) hB_mem
  map_top' := by
    refine top_unique ?_
    have hmem : OrderDual.toDual (∅ : Finset S) ∈ carrierFinset (⊤ : FreeDistribLattice S) :=
      mem_carrierFinset_iff.mpr (mem_top _)
    simpa using Finset.le_sup (f := fun A : (Finset S)ᵒᵈ ↦ (OrderDual.ofDual A).inf f) hmem
  map_bot' := by
    have hempty : carrierFinset (⊥ : FreeDistribLattice S) = ∅ := by ext A; simp
    rw [hempty, Finset.sup_empty]

lemma lift_apply (f : S → D) (ℓ : FreeDistribLattice S) :
    lift f ℓ = (carrierFinset ℓ).sup (fun A ↦ (OrderDual.ofDual A).inf f) := rfl

/-- Evaluating `lift f` on a formal meet `formalMeet T` yields `T.inf f`. -/
@[simp]
theorem lift_formalMeet (f : S → D) (T : Finset S) :
    lift f (formalMeet T) = T.inf f := by
  rw [lift_apply]
  refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) ?_
  · rw [mem_carrierFinset_iff, mem_formalMeet_iff] at hA
    exact Finset.inf_mono hA
  · have hmem : OrderDual.toDual T ∈ carrierFinset (formalMeet T) :=
      mem_carrierFinset_iff.mpr (mem_formalMeet_iff.mpr Finset.Subset.rfl)
    exact Finset.le_sup (f := fun A : (Finset S)ᵒᵈ ↦ (OrderDual.ofDual A).inf f) hmem

/-- Evaluating `lift f` on a generator `gen x` recovers `f x`. -/
@[simp, grind =]
theorem lift_gen (f : S → D) (x : S) : lift f (gen x) = f x := by
  rw [gen_def, lift_formalMeet, Finset.inf_singleton]

/-- Any bounded lattice homomorphism agreeing with `f` on all generators equals `lift f`. -/
theorem lift_unique {f : S → D} {ψ : BoundedLatticeHom (FreeDistribLattice S) D}
    (hψ : ∀ x : S, ψ (gen x) = f x) : ψ = lift f := by
  ext ℓ
  conv_lhs => rw [eq_sup_carrierFinset_formalMeet ℓ]
  rw [map_finset_sup_boundedLatticeHom, lift_apply]
  refine Finset.sup_congr rfl fun A _ ↦ ?_
  rw [formalMeet_eq_finset_inf_gen, map_finset_inf_boundedLatticeHom]
  exact Finset.inf_congr rfl fun x _ ↦ hψ x

/-- Universal property of the finite free bounded distributive lattice `FreeDistribLattice S`:
every map `f : S → D` into a bounded distributive lattice extends to a unique
`BoundedLatticeHom (FreeDistribLattice S) D`. -/
theorem existsUnique_boundedLatticeHom (f : S → D) :
    ∃! φ : BoundedLatticeHom (FreeDistribLattice S) D, ∀ x : S, φ (gen x) = f x :=
  ⟨lift f, lift_gen f, fun _ hψ ↦ lift_unique hψ⟩

end UniversalProperty

variable (S) in
/-- The bottom element `⊥` of `FreeDistribLattice S` is meet-prime (`InfPrime`) for every
generator type `S`. -/
theorem infPrime_bot : InfPrime (⊥ : FreeDistribLattice S) := by
  refine ⟨not_isMax_bot, fun ℓ₁ ℓ₂ h ↦ ?_⟩
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨h₁, h₂⟩ := hnot
  have hne₁ : (ℓ₁ : Set (Finset S)ᵒᵈ).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ h₁ (le_bot_iff.mpr (SetLike.coe_injective he))
  have hne₂ : (ℓ₂ : Set (Finset S)ᵒᵈ).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ h₂ (le_bot_iff.mpr (SetLike.coe_injective he))
  obtain ⟨A₁, hA₁⟩ := hne₁
  obtain ⟨A₂, hA₂⟩ := hne₂
  let B : (Finset S)ᵒᵈ := OrderDual.toDual (OrderDual.ofDual A₁ ∪ OrderDual.ofDual A₂)
  have hB₁ : B ∈ ℓ₁ := ℓ₁.isLowerSet Finset.subset_union_left hA₁
  have hB₂ : B ∈ ℓ₂ := ℓ₂.isLowerSet Finset.subset_union_right hA₂
  exact notMem_bot B (h ⟨hB₁, hB₂⟩)

/-! #### Hasse Diagram and Enumeration of `FreeDistribLattice (Fin 2)` -/

private lemma finset_fin2_cases (T : Finset (Fin 2)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private lemma ext_fin2 {ℓ₁ ℓ₂ : FreeDistribLattice (Fin 2)}
    (he : OrderDual.toDual ∅ ∈ ℓ₁ ↔ OrderDual.toDual ∅ ∈ ℓ₂)
    (h0 : OrderDual.toDual {0} ∈ ℓ₁ ↔ OrderDual.toDual {0} ∈ ℓ₂)
    (h1 : OrderDual.toDual {1} ∈ ℓ₁ ↔ OrderDual.toDual {1} ∈ ℓ₂)
    (h01 : OrderDual.toDual {0, 1} ∈ ℓ₁ ↔ OrderDual.toDual {0, 1} ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  ext A
  rw [← OrderDual.toDual_ofDual A]
  rcases finset_fin2_cases (OrderDual.ofDual A) with hA | hA | hA | hA <;> rw [hA]
  · exact he
  · exact h0
  · exact h1
  · exact h01

/-- In `FreeDistribLattice (Fin 2)`, generator `0` is not below generator `1`. -/
theorem not_gen_zero_le_gen_one_fin2 : ¬ (gen (0 : Fin 2) ≤ gen (1 : Fin 2)) := by simp

/-- In `FreeDistribLattice (Fin 2)`, generator `1` is not below generator `0`. -/
theorem not_gen_one_le_gen_zero_fin2 : ¬ (gen (1 : Fin 2) ≤ gen (0 : Fin 2)) := by simp

/-- Exhaustive classification of all elements of `FreeDistribLattice (Fin 2)` into the six
elements `⊥`, `gen 0 ⊓ gen 1`, `gen 0`, `gen 1`, `gen 0 ⊔ gen 1`, and `⊤`. -/
theorem eq_six_elements_fin2 (ℓ : FreeDistribLattice (Fin 2)) :
    ℓ = ⊥ ∨ ℓ = gen 0 ⊓ gen 1 ∨ ℓ = gen 0 ∨ ℓ = gen 1 ∨ ℓ = gen 0 ⊔ gen 1 ∨ ℓ = ⊤ := by
  by_cases he : OrderDual.toDual (∅ : Finset (Fin 2)) ∈ ℓ
  · right; right; right; right; right
    ext A
    exact ⟨fun _ ↦ mem_top A, fun _ ↦ ℓ.isLowerSet (Finset.empty_subset (OrderDual.ofDual A)) he⟩
  · by_cases h0 : OrderDual.toDual ({0} : Finset (Fin 2)) ∈ ℓ <;>
      by_cases h1 : OrderDual.toDual ({1} : Finset (Fin 2)) ∈ ℓ
    · right; right; right; right; left
      have h01 : OrderDual.toDual ({0, 1} : Finset (Fin 2)) ∈ ℓ :=
        ℓ.isLowerSet (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) h0
      exact ext_fin2 (by simp [he]) (by simp [h0]) (by simp [h1]) (by simp [h01])
    · right; right; left
      have h01 : OrderDual.toDual ({0, 1} : Finset (Fin 2)) ∈ ℓ :=
        ℓ.isLowerSet (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) h0
      exact ext_fin2 (by simp [he]) (by simp [h0]) (by simp [h1]) (by simp [h01])
    · right; right; right; left
      have h01 : OrderDual.toDual ({0, 1} : Finset (Fin 2)) ∈ ℓ :=
        ℓ.isLowerSet (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) h1
      exact ext_fin2 (by simp [he]) (by simp [h0]) (by simp [h1]) (by simp [h01])
    · by_cases h01 : OrderDual.toDual ({0, 1} : Finset (Fin 2)) ∈ ℓ
      · right; left
        exact ext_fin2 (by simp [he]) (by simp [h0]) (by simp [h1]) (by simp [h01])
      · left
        exact ext_fin2 (by simp [he]) (by simp [h0]) (by simp [h1]) (by simp [h01])

private lemma ne_of_mem_diff {ℓ₁ ℓ₂ : FreeDistribLattice (Fin 2)} (A : (Finset (Fin 2))ᵒᵈ)
    (h1 : A ∈ ℓ₁) (h2 : A ∉ ℓ₂) : ℓ₁ ≠ ℓ₂ :=
  fun heq ↦ h2 (heq ▸ h1)

/-- The six canonical elements `[⊥, gen 0 ⊓ gen 1, gen 0, gen 1, gen 0 ⊔ gen 1, ⊤]` of
`FreeDistribLattice (Fin 2)` are pairwise distinct. -/
theorem nodup_six_elements_fin2 :
    ([⊥, gen (0 : Fin 2) ⊓ gen 1, gen 0, gen 1, gen 0 ⊔ gen 1, ⊤] :
      List (FreeDistribLattice (Fin 2))).Nodup := by
  let e : (Finset (Fin 2))ᵒᵈ := OrderDual.toDual ∅
  let a0 : (Finset (Fin 2))ᵒᵈ := OrderDual.toDual {0}
  let a1 : (Finset (Fin 2))ᵒᵈ := OrderDual.toDual {1}
  let a01 : (Finset (Fin 2))ᵒᵈ := OrderDual.toDual {0, 1}
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h)
    · exact (ne_of_mem_diff a01 (by simp [a01]) (by simp) h.symm).elim
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp) h.symm).elim
    · exact (ne_of_mem_diff a1 (by simp [a1]) (by simp) h.symm).elim
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp) h.symm).elim
    · exact (ne_of_mem_diff e (by simp) (by simp) h.symm).elim
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h)
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp [a0]) h.symm).elim
    · exact (ne_of_mem_diff a1 (by simp [a1]) (by simp [a1]) h.symm).elim
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp [a0]) h.symm).elim
    · exact (ne_of_mem_diff e (by simp) (by simp [e]) h.symm).elim
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp [a0]) h).elim
    · exact (ne_of_mem_diff a1 (by simp [a1]) (by simp [a1]) h.symm).elim
    · exact (ne_of_mem_diff e (by simp) (by simp [e]) h.symm).elim
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact (ne_of_mem_diff a0 (by simp [a0]) (by simp [a0]) h.symm).elim
    · exact (ne_of_mem_diff e (by simp) (by simp [e]) h.symm).elim
  rw [List.nodup_cons]
  refine ⟨?_, List.nodup_singleton _⟩
  simp only [List.mem_singleton]
  exact fun h ↦ ne_of_mem_diff e (by simp) (by simp [e]) h.symm

/-- Enumeration of `Finset.univ` for `FreeDistribLattice (Fin 2)` as the six-element list
`[⊥, gen 0 ⊓ gen 1, gen 0, gen 1, gen 0 ⊔ gen 1, ⊤].toFinset`. -/
theorem univ_fin2 :
    (Finset.univ : Finset (FreeDistribLattice (Fin 2))) =
      ([⊥, gen (0 : Fin 2) ⊓ gen 1, gen 0, gen 1, gen 0 ⊔ gen 1, ⊤] :
        List (FreeDistribLattice (Fin 2))).toFinset := by
  ext ℓ
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    true_iff]
  exact eq_six_elements_fin2 ℓ

/-- The free bounded distributive lattice `FreeDistribLattice (Fin 2)` on two generators has
exact cardinality `6`. -/
theorem card_fin2 : Fintype.card (FreeDistribLattice (Fin 2)) = 6 := by
  rw [Fintype.card, univ_fin2, List.toFinset_card_of_nodup nodup_six_elements_fin2]; rfl

private lemma covBy_of_insert_fin2 {ℓ₁ ℓ₂ : FreeDistribLattice (Fin 2)} (h₁₂ : ℓ₁ ≤ ℓ₂)
    (A : (Finset (Fin 2))ᵒᵈ) (hA₂ : A ∈ ℓ₂) (hA₁ : A ∉ ℓ₁)
    (huniq : ∀ B : (Finset (Fin 2))ᵒᵈ, B ∈ ℓ₂ → B ≠ A → B ∈ ℓ₁) : ℓ₁ ⋖ ℓ₂ := by
  refine ⟨lt_of_le_of_ne h₁₂ (ne_of_mem_diff A hA₂ hA₁).symm, fun c h₁c hc₂ ↦ ?_⟩
  by_cases hAc : A ∈ c
  · exact hc₂.not_ge fun B hB ↦ if hBA : B = A then hBA ▸ hAc else h₁c.le (huniq B hB hBA)
  · exact h₁c.not_ge fun B hBc ↦ huniq B (hc₂.le hBc) fun hBA ↦ hAc (hBA ▸ hBc)

/-- Hasse covering relation `⊥ ⋖ gen 0 ⊓ gen 1` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_bot_inf_fin2 : (⊥ : FreeDistribLattice (Fin 2)) ⋖ gen 0 ⊓ gen 1 := by
  refine covBy_of_insert_fin2 bot_le (OrderDual.toDual {0, 1}) (by simp) (by simp) fun B hB hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hB hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hB hne

/-- Hasse covering relation `gen 0 ⊓ gen 1 ⋖ gen 0` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_inf_gen_zero_fin2 : gen (0 : Fin 2) ⊓ gen 1 ⋖ gen 0 := by
  refine covBy_of_insert_fin2 inf_le_left (OrderDual.toDual {0}) (by simp) (by simp)
    fun B hB hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hB hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hB hne ⊢

/-- Hasse covering relation `gen 0 ⊓ gen 1 ⋖ gen 1` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_inf_gen_one_fin2 : gen (0 : Fin 2) ⊓ gen 1 ⋖ gen 1 := by
  refine covBy_of_insert_fin2 inf_le_right (OrderDual.toDual {1}) (by simp) (by simp)
    fun B hB hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hB hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hB hne ⊢

/-- Hasse covering relation `gen 0 ⋖ gen 0 ⊔ gen 1` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_gen_zero_sup_fin2 : gen (0 : Fin 2) ⋖ gen 0 ⊔ gen 1 := by
  refine covBy_of_insert_fin2 le_sup_left (OrderDual.toDual {1}) (by simp) (by simp)
    fun B hB hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hB hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hB hne ⊢

/-- Hasse covering relation `gen 1 ⋖ gen 0 ⊔ gen 1` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_gen_one_sup_fin2 : gen (1 : Fin 2) ⋖ gen 0 ⊔ gen 1 := by
  refine covBy_of_insert_fin2 le_sup_right (OrderDual.toDual {0}) (by simp) (by simp)
    fun B hB hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hB hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hB hne ⊢

/-- Hasse covering relation `gen 0 ⊔ gen 1 ⋖ ⊤` in `FreeDistribLattice (Fin 2)`. -/
theorem covBy_sup_top_fin2 : gen (0 : Fin 2) ⊔ gen 1 ⋖ (⊤ : FreeDistribLattice (Fin 2)) := by
  refine covBy_of_insert_fin2 le_top (OrderDual.toDual ∅) (by simp) (by simp) fun B _ hne ↦ ?_
  rw [← OrderDual.toDual_ofDual B] at hne ⊢
  rcases finset_fin2_cases (OrderDual.ofDual B) with h | h | h | h <;> simp [h] at hne ⊢

end FreeDistribLattice

/-! ### Meet-Prime Elements and Poset Filter Subsets -/

section MeetPrime

/-- In any meet-semilattice with bottom `⊥`, `InfPrime (⊥ : L)` holds if and only if `L` is
nontrivial and `⊥` has no nontrivial meet-zero-divisors (`a ⊓ b = ⊥ → a = ⊥ ∨ b = ⊥`). -/
theorem infPrime_bot_iff {L : Type*} [SemilatticeInf L] [OrderBot L] :
    InfPrime (⊥ : L) ↔ Nontrivial L ∧ ∀ a b : L, a ⊓ b = ⊥ → a = ⊥ ∨ b = ⊥ := by
  constructor
  · rintro ⟨hnotmax, hprime⟩
    rw [not_isMax_iff] at hnotmax
    obtain ⟨x, hx⟩ := hnotmax
    exact ⟨⟨⊥, x, hx.ne⟩, fun a b hab ↦ by simpa only [le_bot_iff] using hprime hab.le⟩
  · rintro ⟨_, hprime⟩
    refine ⟨fun hmax ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨x, hx⟩ := exists_ne (⊥ : L)
      exact hx (le_bot_iff.mp (hmax bot_le))
    · simpa only [le_bot_iff] using hprime a b (le_bot_iff.mp hab)

/-- In any nontrivial complete linear order, the bottom element `⊥` is meet-prime (`InfPrime`). -/
theorem infPrime_bot_of_completeLinearOrder {L : Type*} [CompleteLinearOrder L] [Nontrivial L] :
    InfPrime (⊥ : L) := by
  rw [infPrime_bot_iff]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  rcases le_total a b with h | h
  · exact Or.inl ((inf_eq_left.mpr h).symm.trans hab)
  · exact Or.inr ((inf_eq_right.mpr h).symm.trans hab)

/-- In the real unit interval `Set.Icc (0 : ℝ) 1`, the bottom element `⊥` is meet-prime. -/
theorem infPrime_bot_unitInterval : InfPrime (⊥ : Set.Icc (0 : ℝ) 1) :=
  infPrime_bot_of_completeLinearOrder

/-- In the Boolean lattice `Bool`, the bottom element `⊥` (`false`) is meet-prime. -/
theorem infPrime_bot_bool : InfPrime (⊥ : Bool) := infPrime_bot_of_completeLinearOrder

end MeetPrime

section PosetFilters

variable {P : Type*}

/-- Poset upper filter subset `P^{\geq p} = {a : P | p ≤ a}`. -/
def posetGe [LE P] (p : P) : Set P := {a : P | p ≤ a}

lemma posetGe_def [LE P] (p : P) : posetGe p = {a : P | p ≤ a} := rfl

@[simp, grind =] lemma mem_posetGe_iff [LE P] {p a : P} : a ∈ posetGe p ↔ p ≤ a := Iff.rfl

/-- Poset lower filter subset `P^{\leq p} = {a : P | a ≤ p}`. -/
def posetLe [LE P] (p : P) : Set P := {a : P | a ≤ p}

lemma posetLe_def [LE P] (p : P) : posetLe p = {a : P | a ≤ p} := rfl

@[simp, grind =] lemma mem_posetLe_iff [LE P] {p a : P} : a ∈ posetLe p ↔ a ≤ p := Iff.rfl

/-- Strict poset upper filter subset `P^{> p} = {a : P | p < a}`. -/
def posetGt [LT P] (p : P) : Set P := {a : P | p < a}

lemma posetGt_def [LT P] (p : P) : posetGt p = {a : P | p < a} := rfl

@[simp, grind =] lemma mem_posetGt_iff [LT P] {p a : P} : a ∈ posetGt p ↔ p < a := Iff.rfl

/-- Strict poset lower filter subset `P^{< p} = {a : P | a < p}`. -/
def posetLt [LT P] (p : P) : Set P := {a : P | a < p}

lemma posetLt_def [LT P] (p : P) : posetLt p = {a : P | a < p} := rfl

@[simp, grind =] lemma mem_posetLt_iff [LT P] {p a : P} : a ∈ posetLt p ↔ a < p := Iff.rfl

/-- Singleton level subset `P^{= p} = {a : P | a = p}` in a type `P`. -/
def posetEq (p : P) : Set P := {a : P | a = p}

lemma posetEq_def (p : P) : posetEq p = {a : P | a = p} := rfl

@[simp, grind =] lemma mem_posetEq_iff {p a : P} : a ∈ posetEq p ↔ a = p := Iff.rfl

/-- Complement `P^{\not\geq p}` of the upper filter subset `posetGe p`. -/
def posetNotGe [LE P] (p : P) : Set P := (posetGe p)ᶜ

lemma posetNotGe_def [LE P] (p : P) : posetNotGe p = (posetGe p)ᶜ := rfl

@[simp, grind =] lemma mem_posetNotGe_iff [LE P] {p a : P} : a ∈ posetNotGe p ↔ ¬ p ≤ a := Iff.rfl

/-- Complement `P^{\not\leq p}` of the lower filter subset `posetLe p`. -/
def posetNotLe [LE P] (p : P) : Set P := (posetLe p)ᶜ

lemma posetNotLe_def [LE P] (p : P) : posetNotLe p = (posetLe p)ᶜ := rfl

@[simp, grind =] lemma mem_posetNotLe_iff [LE P] {p a : P} : a ∈ posetNotLe p ↔ ¬ a ≤ p := Iff.rfl

/-- Complement `P^{\not> p}` of the strict upper filter subset `posetGt p`. -/
def posetNotGt [LT P] (p : P) : Set P := (posetGt p)ᶜ

lemma posetNotGt_def [LT P] (p : P) : posetNotGt p = (posetGt p)ᶜ := rfl

@[simp, grind =] lemma mem_posetNotGt_iff [LT P] {p a : P} : a ∈ posetNotGt p ↔ ¬ p < a := Iff.rfl

/-- Complement `P^{\not< p}` of the strict lower filter subset `posetLt p`. -/
def posetNotLt [LT P] (p : P) : Set P := (posetLt p)ᶜ

lemma posetNotLt_def [LT P] (p : P) : posetNotLt p = (posetLt p)ᶜ := rfl

@[simp, grind =] lemma mem_posetNotLt_iff [LT P] {p a : P} : a ∈ posetNotLt p ↔ ¬ a < p := Iff.rfl

/-- Complement `P^{\neq p}` of `posetEq p`. -/
def posetNe (p : P) : Set P := (posetEq p)ᶜ

lemma posetNe_def (p : P) : posetNe p = (posetEq p)ᶜ := rfl

@[simp, grind =] lemma mem_posetNe_iff {p a : P} : a ∈ posetNe p ↔ a ≠ p := Iff.rfl

end PosetFilters

/-! ### Sets, Crisp Subsets, and $L$-Fuzzy Subsets -/

section LFuzzySubsets

/-- Canonical order isomorphism identifying crisp subsets `Set X` with `Bool`-valued fuzzy sets
`FuzzySet.LFuzzySet Bool X` via characteristic functions. -/
noncomputable def crispBoolOrderIso (X : Type*) :
    Set X ≃o FuzzySet.LFuzzySet Bool X where
  toFun S := ⟨fun x ↦ by classical exact decide (x ∈ S)⟩
  invFun μ := {x : X | μ x = true}
  left_inv S := by classical ext x; simp
  right_inv μ := by classical ext x; cases h : μ x <;> simp [h]
  map_rel_iff' := by
    intro S₁ S₂
    classical
    constructor
    · intro h x hx₁
      have hx := h x
      change decide (x ∈ S₁) ≤ decide (x ∈ S₂) at hx
      by_cases hx₂ : x ∈ S₂
      · exact hx₂
      · simp only [hx₁, decide_true, hx₂, decide_false] at hx
        exact absurd hx (by decide)
    · intro h x
      change decide (x ∈ S₁) ≤ decide (x ∈ S₂)
      by_cases hx₁ : x ∈ S₁
      · simp [hx₁, h hx₁]
      · simp [hx₁]

@[simp, grind =]
lemma crispBoolOrderIso_apply_eq_true_iff {X : Type*} (S : Set X) (x : X) :
    crispBoolOrderIso X S x = true ↔ x ∈ S := by
  classical simp [crispBoolOrderIso]

lemma crispBoolOrderIso_apply_of_mem {X : Type*} {S : Set X} {x : X} (hx : x ∈ S) :
    crispBoolOrderIso X S x = true :=
  (crispBoolOrderIso_apply_eq_true_iff S x).mpr hx

lemma crispBoolOrderIso_apply_of_notMem {X : Type*} {S : Set X} {x : X} (hx : x ∉ S) :
    crispBoolOrderIso X S x = false :=
  Bool.eq_false_iff.mpr (mt (crispBoolOrderIso_apply_eq_true_iff S x).mp hx)

@[simp, grind =]
lemma mem_crispBoolOrderIso_symm_iff {X : Type*} (μ : FuzzySet.LFuzzySet Bool X) (x : X) :
    x ∈ (crispBoolOrderIso X).symm μ ↔ μ x = true := Iff.rfl

/-- The set of membership values `L(μ) = Set.range μ` attained by an $L$-fuzzy subset
`μ : FuzzySet.LFuzzySet L X`. -/
def fuzzyValueSet {L X : Type*} (μ : FuzzySet.LFuzzySet L X) : Set L := Set.range μ

lemma fuzzyValueSet_def {L X : Type*} (μ : FuzzySet.LFuzzySet L X) :
    fuzzyValueSet μ = Set.range μ := rfl

@[simp, grind =] lemma mem_fuzzyValueSet_iff {L X : Type*} {μ : FuzzySet.LFuzzySet L X} {ℓ : L} :
    ℓ ∈ fuzzyValueSet μ ↔ ∃ x : X, μ x = ℓ := Iff.rfl

/-- Over a nonempty universe `X`, the value set `fuzzyValueSet μ` is nonempty. -/
theorem fuzzyValueSet_nonempty {L X : Type*} [Nonempty X] (μ : FuzzySet.LFuzzySet L X) :
    (fuzzyValueSet μ).Nonempty := Set.range_nonempty μ

/-- Classical Zadeh fuzzy sets on `X`, realized as `FuzzySet.LFuzzySet (Set.Icc (0 : ℝ) 1) X`. -/
abbrev ZadehFuzzySet (X : Type*) : Type _ := FuzzySet.LFuzzySet (Set.Icc (0 : ℝ) 1) X

/-- Every Zadeh fuzzy set `μ : ZadehFuzzySet X` induces a unit-interval-valued real membership
function on `Set.univ`. -/
theorem isUnitIntervalValued_zadehFuzzySet {X : Type*} (μ : ZadehFuzzySet X) :
    FuzzySet.IsUnitIntervalValued (fun x : X ↦ (μ x : ℝ)) Set.univ :=
  FuzzySet.instIsUnitIntervalValuedValComp (fun x ↦ μ x) Set.univ

/-- Order isomorphism between `ZadehFuzzySet X` and functions `X → ℝ` valued in `[0, 1]` ordered
pointwise. -/
def zadehFuzzySetOrderIso (X : Type*) :
    ZadehFuzzySet X ≃o {f : X → ℝ // ∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1} where
  toFun μ := ⟨fun x ↦ (μ x : ℝ), fun x ↦ (μ x).2⟩
  invFun f := ⟨fun x ↦ ⟨f.1 x, f.2 x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end LFuzzySubsets

/-! ### Operations on $L$-Fuzzy Subsets and Galois Connection -/

section FuzzyOperations

variable {L X Y Z : Type*}

/-- Pointwise inclusion characterization for $L$-fuzzy subsets over a complete lattice `L`. -/
theorem fuzzy_le_iff [CompleteLattice L] {μ ν : FuzzySet.LFuzzySet L X} :
    μ ≤ ν ↔ ∀ x : X, μ x ≤ ν x := Iff.rfl

/-- Pointwise join formula `(μ ⊔ ν) x = μ x ⊔ ν x` for $L$-fuzzy subsets. -/
theorem fuzzy_sup_apply [CompleteLattice L] (μ ν : FuzzySet.LFuzzySet L X) (x : X) :
    (μ ⊔ ν) x = μ x ⊔ ν x := rfl

/-- Pointwise meet formula `(μ ⊓ ν) x = μ x ⊓ ν x` for $L$-fuzzy subsets. -/
theorem fuzzy_inf_apply [CompleteLattice L] (μ ν : FuzzySet.LFuzzySet L X) (x : X) :
    (μ ⊓ ν) x = μ x ⊓ ν x := rfl

/-- Cartesian product `μ × ψ` of two $L$-fuzzy subsets, assigning `μ p.1 ⊓ ψ p.2` to each pair
`p : X × Y`. -/
def fuzzyProd [SemilatticeInf L] (μ : FuzzySet.LFuzzySet L X) (ψ : FuzzySet.LFuzzySet L Y) :
    FuzzySet.LFuzzySet L (X × Y) where
  memGrade p := μ p.1 ⊓ ψ p.2

lemma fuzzyProd_def [SemilatticeInf L] (μ : FuzzySet.LFuzzySet L X)
    (ψ : FuzzySet.LFuzzySet L Y) : fuzzyProd μ ψ = ⟨fun p ↦ μ p.1 ⊓ ψ p.2⟩ := rfl

@[simp, grind =] lemma fuzzyProd_apply [SemilatticeInf L] (μ : FuzzySet.LFuzzySet L X)
    (ψ : FuzzySet.LFuzzySet L Y) (p : X × Y) : fuzzyProd μ ψ p = μ p.1 ⊓ ψ p.2 := rfl

/-- Weak cuts commute with Cartesian products of $L$-fuzzy subsets:
`(fuzzyProd μ ψ).weakCut ℓ = μ.weakCut ℓ ×ˢ ψ.weakCut ℓ`. -/
@[simp]
theorem weakCut_fuzzyProd [SemilatticeInf L] (μ : FuzzySet.LFuzzySet L X)
    (ψ : FuzzySet.LFuzzySet L Y) (ℓ : L) :
    (fuzzyProd μ ψ).weakCut ℓ = μ.weakCut ℓ ×ˢ ψ.weakCut ℓ := by
  ext ⟨x, y⟩; simp

/-- Fiberwise indexed-supremum formula for the pushforward `(μ.map f) y = ⨆ x : X, ⨆ (_ : f x = y),
μ x`. -/
theorem fuzzyMap_apply_eq_biSup [CompleteLattice L] (f : X → Y) (μ : FuzzySet.LFuzzySet L X)
    (y : Y) : μ.map f y = ⨆ (x : X) (_ : f x = y), μ x := by
  rw [FuzzySet.LFuzzySet.map_apply, sSup_image]; rfl

/-- Preimage `f⁻¹(ψ)` of an $L$-fuzzy subset `ψ : FuzzySet.LFuzzySet L Y` along `f : X → Y`,
defined pointwise by `ψ (f x)`. -/
def fuzzyComap (f : X → Y) (ψ : FuzzySet.LFuzzySet L Y) : FuzzySet.LFuzzySet L X where
  memGrade x := ψ (f x)

lemma fuzzyComap_def (f : X → Y) (ψ : FuzzySet.LFuzzySet L Y) :
    fuzzyComap f ψ = ⟨fun x ↦ ψ (f x)⟩ := rfl

@[simp, grind =] lemma fuzzyComap_apply (f : X → Y) (ψ : FuzzySet.LFuzzySet L Y) (x : X) :
    fuzzyComap f ψ x = ψ (f x) := rfl

/-- Identity functoriality of $L$-fuzzy preimage: `fuzzyComap id ψ = ψ`. -/
@[simp, grind =] theorem fuzzyComap_id (ψ : FuzzySet.LFuzzySet L X) : fuzzyComap id ψ = ψ := rfl

/-- Contravariant composition law for $L$-fuzzy preimage:
`fuzzyComap (g ∘ f) ξ = fuzzyComap f (fuzzyComap g ξ)`. -/
theorem fuzzyComap_comp (f : X → Y) (g : Y → Z) (ξ : FuzzySet.LFuzzySet L Z) :
    fuzzyComap (g ∘ f) ξ = fuzzyComap f (fuzzyComap g ξ) := rfl

/-- Weak cuts of a fuzzy preimage equal crisp preimages of weak cuts. -/
@[simp] theorem weakCut_fuzzyComap [LE L] (f : X → Y) (ψ : FuzzySet.LFuzzySet L Y) (ℓ : L) :
    (fuzzyComap f ψ).weakCut ℓ = f ⁻¹' (ψ.weakCut ℓ) := rfl

/-- Adjunction between $L$-fuzzy image `μ.map f` and $L$-fuzzy preimage `fuzzyComap f ψ`. -/
theorem map_le_iff_le_fuzzyComap [CompleteLattice L] (f : X → Y)
    (μ : FuzzySet.LFuzzySet L X) (ψ : FuzzySet.LFuzzySet L Y) :
    μ.map f ≤ ψ ↔ μ ≤ fuzzyComap f ψ := by
  constructor
  · intro h x
    have hx : μ x ≤ μ.map f (f x) := le_sSup (s := μ '' (f ⁻¹' {f x})) ⟨x, rfl, rfl⟩
    exact hx.trans (h (f x))
  · intro h y
    refine sSup_le ?_
    rintro _ ⟨x, rfl, rfl⟩
    exact h x

/-- `FuzzySet.LFuzzySet.map f` and `fuzzyComap f` form a Galois connection between
`FuzzySet.LFuzzySet L X` and `FuzzySet.LFuzzySet L Y`. -/
theorem galoisConnection_map_fuzzyComap [CompleteLattice L] (f : X → Y) :
    GaloisConnection (FuzzySet.LFuzzySet.map (L := L) f) (fuzzyComap f) :=
  fun μ ψ ↦ map_le_iff_le_fuzzyComap f μ ψ

end FuzzyOperations

/-! ### Crisp-Level Indicators, Fuzzy Singletons, and Chromatic Datasets -/

section IndicatorsAndChromatic

variable {L X C : Type*}

/-- The constant-level $L$-fuzzy subset `S_ℓ` supported on `S : Set X`, taking value `ℓ` on `S`
and `⊥` on `Sᶜ`. -/
noncomputable def crispIndicator [Bot L] (S : Set X) (ℓ : L) : FuzzySet.LFuzzySet L X where
  memGrade x := by classical exact if x ∈ S then ℓ else ⊥

lemma crispIndicator_def [Bot L] (S : Set X) (ℓ : L) :
    crispIndicator S ℓ = ⟨fun x ↦ by classical exact if x ∈ S then ℓ else ⊥⟩ := rfl

@[simp, grind =] lemma crispIndicator_of_mem [Bot L] {S : Set X} (ℓ : L) {x : X} (hx : x ∈ S) :
    crispIndicator S ℓ x = ℓ := by classical simp [crispIndicator, hx]

@[simp, grind =] lemma crispIndicator_of_notMem [Bot L] {S : Set X} (ℓ : L) {x : X} (hx : x ∉ S) :
    crispIndicator S ℓ x = ⊥ := by classical simp [crispIndicator, hx]

/-- Over a complete lattice `L`, `crispIndicator S ℓ` agrees with `FuzzySet.LFuzzySet.levelSet ℓ S`.
-/
theorem crispIndicator_eq_levelSet [CompleteLattice L] (S : Set X) (ℓ : L) :
    crispIndicator S ℓ = FuzzySet.LFuzzySet.levelSet ℓ S := by
  ext x
  by_cases hx : x ∈ S
  · rw [crispIndicator_of_mem ℓ hx, FuzzySet.LFuzzySet.levelSet_apply_of_mem ℓ hx]
  · rw [crispIndicator_of_notMem ℓ hx, FuzzySet.LFuzzySet.levelSet_apply_of_notMem ℓ hx]

/-- The $L$-fuzzy singleton `{a}_ℓ`, taking value `ℓ` at `a` and `⊥` everywhere else. -/
noncomputable def fuzzySingleton [Bot L] (a : X) (ℓ : L) : FuzzySet.LFuzzySet L X :=
  crispIndicator {a} ℓ

lemma fuzzySingleton_def [Bot L] (a : X) (ℓ : L) : fuzzySingleton a ℓ = crispIndicator {a} ℓ := rfl

@[simp, grind =] lemma fuzzySingleton_self [Bot L] (a : X) (ℓ : L) :
    fuzzySingleton a ℓ a = ℓ := crispIndicator_of_mem ℓ (Set.mem_singleton a)

@[simp, grind =] lemma fuzzySingleton_of_ne [Bot L] {a x : X} (ℓ : L) (h : x ≠ a) :
    fuzzySingleton a ℓ x = ⊥ := crispIndicator_of_notMem ℓ (by simpa using h)

/-- A chromatic dataset `(points, labeling)` in $\mathbb{R}^d$ with color set `C`: a finite point
cloud in `EuclideanSpace ℝ (Fin d)` equipped with a class-labeling map `points → C`. -/
structure ChromaticDataset (d : ℕ) (C : Type*) where
  /-- The finite point cloud in $\mathbb{R}^d$. -/
  points : Finset (EuclideanSpace ℝ (Fin d))
  /-- The color or class label assigned to each point in `points`. -/
  labeling : points → C

/-- The `FreeDistribLattice C`-fuzzy subset induced by a labeling map `f : X → C`, assigning
`FreeDistribLattice.gen (f x)` to each `x : X`. -/
def chromaticFuzzySet (f : X → C) : FuzzySet.LFuzzySet (FreeDistribLattice C) X where
  memGrade x := FreeDistribLattice.gen (f x)

lemma chromaticFuzzySet_def (f : X → C) :
    chromaticFuzzySet f = ⟨fun x ↦ FreeDistribLattice.gen (f x)⟩ := rfl

@[simp, grind =] lemma chromaticFuzzySet_apply (f : X → C) (x : X) :
    chromaticFuzzySet f x = FreeDistribLattice.gen (f x) := rfl

/-- The weak cut of `chromaticFuzzySet f` at a generator `FreeDistribLattice.gen c` recovers the
crisp color class `{x : X | f x = c}`. -/
@[simp] theorem weakCut_chromaticFuzzySet_gen (f : X → C) (c : C) :
    (chromaticFuzzySet f).weakCut (FreeDistribLattice.gen c) = {x : X | f x = c} := by
  ext x; simp [eq_comm]

/-- Interpretation of a `ChromaticDataset d C` as a `FreeDistribLattice C`-fuzzy subset of its
underlying finite point cloud. -/
def ChromaticDataset.toFuzzySet {d : ℕ} (D : ChromaticDataset d C) :
    FuzzySet.LFuzzySet (FreeDistribLattice C) D.points :=
  chromaticFuzzySet D.labeling

@[simp, grind =] lemma ChromaticDataset.toFuzzySet_apply {d : ℕ} (D : ChromaticDataset d C)
    (x : D.points) : D.toFuzzySet x = FreeDistribLattice.gen (D.labeling x) := rfl

/-- Concrete non-degenerate bi-chromatic planar dataset in `EuclideanSpace ℝ (Fin 2)` with two
distinct points `(0, 0)` and `(1, 0)` labeled by the two colors `0, 1 : Fin 2`. -/
noncomputable def bichromaticPlanarExample : ChromaticDataset 2 (Fin 2) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  exact { points := {p₀, p₁}, labeling := fun x ↦ if x.1 = p₀ then 0 else 1 }

/-- Sanity check on `bichromaticPlanarExample`: both color generators `gen 0` and `gen 1` are
attained in the value set of its induced `FreeDistribLattice (Fin 2)`-fuzzy subset. -/
theorem mem_fuzzyValueSet_bichromaticPlanarExample :
    FreeDistribLattice.gen (0 : Fin 2) ∈ fuzzyValueSet bichromaticPlanarExample.toFuzzySet ∧
      FreeDistribLattice.gen (1 : Fin 2) ∈ fuzzyValueSet bichromaticPlanarExample.toFuzzySet := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : p₁ ≠ p₀ := by
    intro h
    have hn := congrArg norm h
    simp [p₀, p₁] at hn
  refine ⟨⟨⟨p₀, by simp [bichromaticPlanarExample, p₀]⟩, ?_⟩,
    ⟨⟨p₁, by simp [bichromaticPlanarExample, p₁]⟩, ?_⟩⟩
  · simp [bichromaticPlanarExample, ChromaticDataset.toFuzzySet, p₀]
  · simp [bichromaticPlanarExample, ChromaticDataset.toFuzzySet, p₀, p₁, hne]

end IndicatorsAndChromatic

/-! ### Filter Subsets, Support, Core, Cut Properties, and the Cut Functor -/

section FuzzyFiltersAndCuts

variable {L X : Type*}

/-- The weak cut `μ^{\geq ℓ}` equals the preimage `μ ⁻¹' posetGe ℓ` of the upper poset filter. -/
theorem weakCut_eq_preimage_posetGe [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    μ.weakCut ℓ = μ ⁻¹' posetGe ℓ := rfl

/-- The strict cut `μ^{> ℓ}` equals the preimage `μ ⁻¹' posetGt ℓ` of the strict upper poset
filter. -/
theorem strictCut_eq_preimage_posetGt [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    μ.strictCut ℓ = μ ⁻¹' posetGt ℓ := rfl

/-- Lower filter subset `μ^{\leq ℓ} = μ ⁻¹' posetLe ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutLe [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetLe ℓ

lemma fuzzyCutLe_def [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutLe μ ℓ = μ ⁻¹' posetLe ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutLe_iff [LE L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutLe μ ℓ ↔ μ x ≤ ℓ := Iff.rfl

/-- Strict lower filter subset `μ^{< ℓ} = μ ⁻¹' posetLt ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutLt [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetLt ℓ

lemma fuzzyCutLt_def [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutLt μ ℓ = μ ⁻¹' posetLt ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutLt_iff [LT L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutLt μ ℓ ↔ μ x < ℓ := Iff.rfl

/-- Exact-level filter subset `μ^{= ℓ} = μ ⁻¹' posetEq ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutEq (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetEq ℓ

lemma fuzzyCutEq_def (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutEq μ ℓ = μ ⁻¹' posetEq ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutEq_iff {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutEq μ ℓ ↔ μ x = ℓ := Iff.rfl

/-- Complementary filter subset `μ^{\not\geq ℓ} = μ ⁻¹' posetNotGe ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutNotGe [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetNotGe ℓ

lemma fuzzyCutNotGe_def [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNotGe μ ℓ = μ ⁻¹' posetNotGe ℓ := rfl

@[grind =] lemma mem_fuzzyCutNotGe_iff [LE L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutNotGe μ ℓ ↔ ¬ ℓ ≤ μ x := Iff.rfl

@[simp] lemma fuzzyCutNotGe_eq_compl_weakCut [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNotGe μ ℓ = (μ.weakCut ℓ)ᶜ := rfl

/-- Complementary filter subset `μ^{\not\leq ℓ} = μ ⁻¹' posetNotLe ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutNotLe [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetNotLe ℓ

lemma fuzzyCutNotLe_def [LE L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNotLe μ ℓ = μ ⁻¹' posetNotLe ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutNotLe_iff [LE L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutNotLe μ ℓ ↔ ¬ μ x ≤ ℓ := Iff.rfl

/-- Complementary filter subset `μ^{\not> ℓ} = μ ⁻¹' posetNotGt ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutNotGt [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetNotGt ℓ

lemma fuzzyCutNotGt_def [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNotGt μ ℓ = μ ⁻¹' posetNotGt ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutNotGt_iff [LT L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutNotGt μ ℓ ↔ ¬ ℓ < μ x := Iff.rfl

/-- Complementary filter subset `μ^{\not< ℓ} = μ ⁻¹' posetNotLt ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutNotLt [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetNotLt ℓ

lemma fuzzyCutNotLt_def [LT L] (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNotLt μ ℓ = μ ⁻¹' posetNotLt ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutNotLt_iff [LT L] {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutNotLt μ ℓ ↔ ¬ μ x < ℓ := Iff.rfl

/-- Complementary filter subset `μ^{\neq ℓ} = μ ⁻¹' posetNe ℓ` of an $L$-fuzzy subset `μ`. -/
def fuzzyCutNe (μ : FuzzySet.LFuzzySet L X) (ℓ : L) : Set X := μ ⁻¹' posetNe ℓ

lemma fuzzyCutNe_def (μ : FuzzySet.LFuzzySet L X) (ℓ : L) :
    fuzzyCutNe μ ℓ = μ ⁻¹' posetNe ℓ := rfl

@[simp, grind =] lemma mem_fuzzyCutNe_iff {μ : FuzzySet.LFuzzySet L X} {ℓ : L} {x : X} :
    x ∈ fuzzyCutNe μ ℓ ↔ μ x ≠ ℓ := Iff.rfl

/-- The support `μ^* = μ^{> ⊥}` of an $L$-fuzzy subset `μ`. -/
def fuzzySupport [LT L] [Bot L] (μ : FuzzySet.LFuzzySet L X) : Set X := μ.strictCut ⊥

lemma fuzzySupport_def [LT L] [Bot L] (μ : FuzzySet.LFuzzySet L X) :
    fuzzySupport μ = μ.strictCut ⊥ := rfl

@[simp, grind =] lemma mem_fuzzySupport_iff [LT L] [Bot L] {μ : FuzzySet.LFuzzySet L X} {x : X} :
    x ∈ fuzzySupport μ ↔ ⊥ < μ x := Iff.rfl

/-- Over a partial order with bottom, `fuzzySupport μ` coincides with `fuzzyCutNe μ ⊥`. -/
theorem fuzzySupport_eq_fuzzyCutNe_bot [PartialOrder L] [OrderBot L]
    (μ : FuzzySet.LFuzzySet L X) : fuzzySupport μ = fuzzyCutNe μ ⊥ := by
  ext x; simp [bot_lt_iff_ne_bot]

/-- Over a partial order with bottom, the support `fuzzySupport μ` is the union of all positive
weak cuts `⋃ (ℓ : L) (_ : ⊥ < ℓ), μ.weakCut ℓ`. -/
theorem fuzzySupport_eq_biUnion_weakCut [PartialOrder L] [OrderBot L]
    (μ : FuzzySet.LFuzzySet L X) :
    fuzzySupport μ = ⋃ (ℓ : L) (_ : ⊥ < ℓ), μ.weakCut ℓ := by
  ext x
  simp only [mem_fuzzySupport_iff, Set.mem_iUnion, FuzzySet.LFuzzySet.mem_weakCut_iff, exists_prop]
  exact ⟨fun hx ↦ ⟨μ x, hx, le_rfl⟩, fun ⟨ℓ, hℓ, hℓx⟩ ↦ hℓ.trans_le hℓx⟩

/-- The core `μ_* = μ^{= ⊤}` of an $L$-fuzzy subset `μ`. -/
def fuzzyCore [Top L] (μ : FuzzySet.LFuzzySet L X) : Set X := fuzzyCutEq μ ⊤

lemma fuzzyCore_def [Top L] (μ : FuzzySet.LFuzzySet L X) : fuzzyCore μ = fuzzyCutEq μ ⊤ := rfl

@[simp, grind =] lemma mem_fuzzyCore_iff [Top L] {μ : FuzzySet.LFuzzySet L X} {x : X} :
    x ∈ fuzzyCore μ ↔ μ x = ⊤ := Iff.rfl

/-- Over a partial order with top, `fuzzyCore μ` coincides with `μ.weakCut ⊤`. -/
theorem fuzzyCore_eq_weakCut_top [PartialOrder L] [OrderTop L] (μ : FuzzySet.LFuzzySet L X) :
    fuzzyCore μ = μ.weakCut ⊤ := by
  ext x; simp [top_le_iff]

/-- Recovery of the membership grade `μ x` from the system of weak cuts:
`μ x = sSup {ℓ : L | x ∈ μ.weakCut ℓ}`. -/
theorem fuzzy_eq_sSup_weakCut [CompleteLattice L] (μ : FuzzySet.LFuzzySet L X) (x : X) :
    μ x = sSup {ℓ : L | x ∈ μ.weakCut ℓ} := μ.eq_sSup_mem_weakCut x

/-- Order-reversing inclusion of weak cuts: `ℓ₁ ≤ ℓ₂ → μ.weakCut ℓ₂ ⊆ μ.weakCut ℓ₁`. -/
theorem weakCut_subset_of_le [Preorder L] (μ : FuzzySet.LFuzzySet L X) {ℓ₁ ℓ₂ : L}
    (h : ℓ₁ ≤ ℓ₂) : μ.weakCut ℓ₂ ⊆ μ.weakCut ℓ₁ := μ.weakCut_antitone h

/-- Weak cuts convert arbitrary joins `sSup S` in `L` into crisp intersections
`⋂ ℓ ∈ S, μ.weakCut ℓ` in `Set X`. -/
theorem weakCut_sSup [CompleteLattice L] (μ : FuzzySet.LFuzzySet L X) (S : Set L) :
    μ.weakCut (sSup S) = ⋂ ℓ ∈ S, μ.weakCut ℓ := by
  ext x; simp [sSup_le_iff]

/-- The union of weak cuts `⋃ ℓ ∈ S, μ.weakCut ℓ` is contained in the weak cut at the meet
`μ.weakCut (sInf S)`. -/
theorem biUnion_weakCut_subset_weakCut_sInf [CompleteLattice L] (μ : FuzzySet.LFuzzySet L X)
    (S : Set L) : (⋃ ℓ ∈ S, μ.weakCut ℓ) ⊆ μ.weakCut (sInf S) := by
  intro x hx
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨ℓ, hℓS, hxℓ⟩ := hx
  exact (sInf_le hℓS).trans hxℓ

/-- Strict-inclusion witness over `FreeDistribLattice (Fin 2)`: the containment
`(⋃ ℓ ∈ S, μ.weakCut ℓ) ⊆ μ.weakCut (sInf S)` need not be an equality in general. -/
theorem exists_biUnion_weakCut_ssubset_weakCut_sInf :
    ∃ (μ : FuzzySet.LFuzzySet (FreeDistribLattice (Fin 2)) Unit)
      (S : Set (FreeDistribLattice (Fin 2))),
      (⋃ ℓ ∈ S, μ.weakCut ℓ) ⊂ μ.weakCut (sInf S) := by
  let x := FreeDistribLattice.gen (0 : Fin 2)
  let y := FreeDistribLattice.gen (1 : Fin 2)
  let μ : FuzzySet.LFuzzySet (FreeDistribLattice (Fin 2)) Unit := ⟨fun _ ↦ x ⊓ y⟩
  let S : Set (FreeDistribLattice (Fin 2)) := {x, y}
  refine ⟨μ, S, Set.ssubset_iff_subset_ne.mpr ⟨biUnion_weakCut_subset_weakCut_sInf μ S, ?_⟩⟩
  intro heq
  have hmem_rhs : () ∈ μ.weakCut (sInf S) := by simp [μ, S]
  rw [← heq, Set.mem_iUnion₂] at hmem_rhs
  obtain ⟨ℓ, hℓS, hℓ⟩ := hmem_rhs
  rcases hℓS with rfl | rfl
  · exact FreeDistribLattice.not_gen_zero_le_gen_one_fin2 (hℓ.trans inf_le_right)
  · exact FreeDistribLattice.not_gen_one_le_gen_zero_fin2 (hℓ.trans inf_le_left)

/-- The contravariant cut functor `Cut(μ) : Lᵒᵖ ⥤ Set X` sending each threshold `ℓ` to the weak
cut `μ.weakCut (Opposite.unop ℓ)` and each order arrow `ℓ₁ ≤ ℓ₂` to the reverse inclusion
`μ.weakCut ℓ₂ ⊆ μ.weakCut ℓ₁`. -/
def cutFunctor [Preorder L] (μ : FuzzySet.LFuzzySet L X) :
    CategoryTheory.Functor Lᵒᵖ (Set X) where
  obj ℓ := μ.weakCut (Opposite.unop ℓ)
  map f := CategoryTheory.homOfLE (μ.weakCut_antitone (CategoryTheory.leOfHom f.unop))

@[simp, grind =] lemma cutFunctor_obj [Preorder L] (μ : FuzzySet.LFuzzySet L X) (ℓ : Lᵒᵖ) :
    (cutFunctor μ).obj ℓ = μ.weakCut (Opposite.unop ℓ) := rfl

lemma leOfHom_cutFunctor_map [Preorder L] (μ : FuzzySet.LFuzzySet L X) {ℓ₁ ℓ₂ : Lᵒᵖ}
    (f : ℓ₁ ⟶ ℓ₂) :
    CategoryTheory.leOfHom ((cutFunctor μ).map f) =
      μ.weakCut_antitone (CategoryTheory.leOfHom f.unop) := rfl

end FuzzyFiltersAndCuts

end Papers.arxiv_2604_08166
