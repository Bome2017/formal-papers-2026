module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López,
   "Quasi-pseudometric modular spaces as Q-categories", arXiv:2604.27588 (v1),
   https://arxiv.org/abs/2604.27588 (Filomat 39, no. 19 (2025), 6693-6710,
   DOI: 10.2298/FIL2519693L). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.CompleteLattice.ValueQuantale.QuantaleCat
public import PaperLib.Topology.UniformSpace.QuasiMetrizable
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Category.Preord
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UnitInterval

import Mathlib.Basic.ENNReal.Operations

/-!
# Concrete Lattices, Quantales, and Enriched Categories

This module formalizes the concrete lattice, quantale, value-quantale, and quantale-enriched
category examples and categorical isomorphisms from Sections 3 and 4 of `arXiv:2604.27588v1`,
specializing and extending `PaperLib.Order.ValueQuantale` and
`PaperLib.Topology.UniformSpace.QuasiMetrizable`.

Specifically, we provide:
- Concrete complete-lattice, well-below, and completely-distributive examples on the real unit
  interval `Set.Icc (0 : ℝ) 1` (`unitInterval`) and on powersets `Set α`, including both the
  repaired characterization of `∅ ⋖ A` and the disproof of the unqualified claim `∀ A, ∅ ⋖ A`
  when `A = ∅`.
- Concrete value distributive lattices (`Bool` and `ℝ≥0∞`) and concrete quantales:
  - the Boolean frame quantale `Quantale.FrameQuantale Bool`,
  - the extended nonnegative real line `([0, ∞], ≤, +)`: we prove that `AddQuantaleMul ℝ≥0∞` fails
    empty-join distributivity (`1 + sSup ∅ = 1 ≠ 0`), that `ℝ≥0∞` distributes addition over all
    **nonempty** suprema (`add_sSup_nonempty`, `sSup_add_nonempty`), and that adjoining an
    absorbing bottom element `WithBot ℝ≥0∞` (`[-∞, ∞]` / `{⊥} ∪ [0, ∞]`) produces a genuine
    commutative unital non-integral value quantale (`Quantale.AddQuantaleMul (WithBot ℝ≥0∞)`),
    while the Lawvere quantale `LawvereQuantale` (`Quantale.AddQuantaleMul (ℝ≥0∞ᵒᵈ)`) IS a
    commutative integral value quantale,
  - pointwise suprema and infima of the isotone-map sublattice/quantale
    `Quantale.PointwiseOrderHom X Q` inside `X → Q`,
  - the equivalence between `Quantale.IsQuantale (Quantale.FrameQuantale L)` and `Order.Frame L`,
    specialized to `TopologicalSpace.Opens X`,
  - the multiplicative unit-interval value quantale `(Set.Icc (0 : ℝ) 1, ≤, *)`,
  - the powerset quantale `Quantale.FrameQuantale (Set X)` failing to be a value quantale when
    `Nontrivial X`.
- Enriched-category results:
  - equivalence of `Quantale.QuantaleCat.IsSeparated` with the `⊤ ≤ X.hom x y` formulation,
  - strict categorical isomorphism between `Quantale.QuantaleCat (Quantale.FrameQuantale Bool)`
    and `Preord`,
  - the category `EQPMet` of extended quasi-pseudometric spaces and nonexpansive maps, its strict
    categorical isomorphism with `Quantale.QuantaleCat LawvereQuantale`, and the identification
    of Flagg's open-ball topology with `QuasiUniformity.extQuasiPseudometricTopology`.

## Main declarations

- `Papers.arxiv_2604_27588.wellBelow_unitInterval_iff`,
  `Papers.arxiv_2604_27588.eq_sSup_wellBelow_unitInterval`,
  `Papers.arxiv_2604_27588.unitIntervalCompletelyDistribLattice`:
  well-below characterization and complete distributivity on `Set.Icc (0 : ℝ) 1`.
- `Papers.arxiv_2604_27588.wellBelow_set_of_nonempty_iff`,
  `Papers.arxiv_2604_27588.not_empty_wellBelow_empty`,
  `Papers.arxiv_2604_27588.not_forall_empty_wellBelow`,
  `Papers.arxiv_2604_27588.empty_wellBelow_iff`,
  `Papers.arxiv_2604_27588.empty_wellBelow_of_nonempty`,
  `Papers.arxiv_2604_27588.eq_sSup_wellBelow_set`,
  `Papers.arxiv_2604_27588.setOf_wellBelow_empty`:
  powerset well-below characterization, disproof of `∀ A, ∅ ⋖ A`, and complete distributivity.
- `Papers.arxiv_2604_27588.piCompletelyDistribLattice`,
  `Papers.arxiv_2604_27588.iInf_iSup_eq_pi`:
  complete distributivity of arbitrary Cartesian products of completely distributive lattices.
- `Papers.arxiv_2604_27588.isValueDistribLattice_bool`,
  `Papers.arxiv_2604_27588.isValueDistribLattice_ennreal`:
  value distributive lattice structure on `Bool` and `ℝ≥0∞`.
- `Papers.arxiv_2604_27588.isIntegralQuantale_frameQuantale_bool`,
  `Papers.arxiv_2604_27588.isValueQuantale_frameQuantale_bool`:
  commutative integral value quantale structure on `Quantale.FrameQuantale Bool`.
- `Papers.arxiv_2604_27588.not_isAddQuantale_ennreal`,
  `Papers.arxiv_2604_27588.not_isQuantale_addQuantaleMul_ennreal`,
  `Papers.arxiv_2604_27588.ennreal_add_sSup_nonempty`,
  `Papers.arxiv_2604_27588.ennreal_sSup_add_nonempty`,
  `Papers.arxiv_2604_27588.instIsAddQuantaleWithBotENNReal`,
  `Papers.arxiv_2604_27588.not_isIntegralQuantale_addQuantaleMul_withBot_ennreal`,
  `Papers.arxiv_2604_27588.isValueQuantale_addQuantaleMul_withBot_ennreal`,
  `Papers.arxiv_2604_27588.LawvereQuantale`,
  `Papers.arxiv_2604_27588.isIntegralQuantale_lawvereQuantale`,
  `Papers.arxiv_2604_27588.isValueQuantale_lawvereQuantale`:
  exact analysis of `([0, ∞], ≤, +)` (disproof of empty-join distributivity, nonempty-join
  distributivity, and non-integral value quantale on `WithBot ℝ≥0∞`) and `LawvereQuantale`.
- `Papers.arxiv_2604_27588.isQuantale_pi`,
  `Papers.arxiv_2604_27588.pointwiseOrderHom_coe_sSup`,
  `Papers.arxiv_2604_27588.pointwiseOrderHom_coe_sInf`,
  `Papers.arxiv_2604_27588.isQuantale_pointwiseOrderHom`:
  function-space and isotone-map quantales with pointwise suprema and infima.
- `Papers.arxiv_2604_27588.frameQuantale_inf_sSup_le`,
  `Papers.arxiv_2604_27588.frameOfIsQuantaleFrameQuantale`,
  `Papers.arxiv_2604_27588.isQuantale_frameQuantale_iff_nonempty_frame`,
  `Papers.arxiv_2604_27588.isQuantale_frameQuantale_opens`,
  `Papers.arxiv_2604_27588.isIntegralQuantale_frameQuantale_opens`:
  frame / complete Heyting algebra characterization and specialization to open-set lattices.
- `Papers.arxiv_2604_27588.instIsQuantaleUnitInterval`,
  `Papers.arxiv_2604_27588.instIsIntegralQuantaleUnitInterval`,
  `Papers.arxiv_2604_27588.instIsValueQuantaleUnitInterval`:
  commutative integral value quantale structure on `(Set.Icc (0 : ℝ) 1, ≤, *)`.
- `Papers.arxiv_2604_27588.isQuantale_frameQuantale_set`,
  `Papers.arxiv_2604_27588.isIntegralQuantale_frameQuantale_set`,
  `Papers.arxiv_2604_27588.not_isValueQuantale_frameQuantale_set`:
  powerset frame quantale and failure of the value-quantale axiom for nontrivial carriers.
- `Papers.arxiv_2604_27588.isSeparated_iff_top_le`:
  equivalence of separation via `⊤ ≤ X.hom x y` and `X.hom x y = ⊤`.
- `Papers.arxiv_2604_27588.boolQuantaleCatToPreord`,
  `Papers.arxiv_2604_27588.preordToBoolQuantaleCat`,
  `Papers.arxiv_2604_27588.boolQuantaleCatToPreord_comp_preordToBoolQuantaleCat`,
  `Papers.arxiv_2604_27588.preordToBoolQuantaleCat_comp_boolQuantaleCatToPreord`,
  `Papers.arxiv_2604_27588.boolQuantaleCatEquivPreord`:
  strict isomorphism between `QuantaleCat (FrameQuantale Bool)` and `Preord`.
- `Papers.arxiv_2604_27588.EQPMet`, `Papers.arxiv_2604_27588.EQPMetHom`,
  `Papers.arxiv_2604_27588.lawvereQuantaleCatToEQPMet`,
  `Papers.arxiv_2604_27588.eqpMetToLawvereQuantaleCat`,
  `Papers.arxiv_2604_27588.lawvereQuantaleCatToEQPMet_comp_eqpMetToLawvereQuantaleCat`,
  `Papers.arxiv_2604_27588.eqpMetToLawvereQuantaleCat_comp_lawvereQuantaleCatToEQPMet`,
  `Papers.arxiv_2604_27588.lawvereQuantaleCatEquivEQPMet`,
  `Papers.arxiv_2604_27588.eqpMetToLawvereQuantaleCat_topology_eq`:
  strict isomorphism between `QuantaleCat LawvereQuantale` and `EQPMet`, and coincidence of
  Flagg's open-ball topology with the extended quasi-pseudometric topology.

## Source correspondence

Corresponds to Sections 3 and 4 of `arXiv:2604.27588v1` (`ModularQPM.tex`):
- Example 3.3: `wellBelow_unitInterval_iff`.
- Example 3.4: `wellBelow_set_of_nonempty_iff`,
  `not_empty_wellBelow_empty`, `not_forall_empty_wellBelow`, `empty_wellBelow_iff`,
  `empty_wellBelow_of_nonempty`.
- Example 3.8: `eq_sSup_wellBelow_unitInterval`,
  `unitIntervalCompletelyDistribLattice`.
- Example 3.9: `eq_sSup_wellBelow_set`,
  `setOf_wellBelow_empty`.
- Remark 3.10: `piCompletelyDistribLattice`,
  `iInf_iSup_eq_pi`.
- Example 3.13: `isValueDistribLattice_bool`.
- Example 3.14: `isValueDistribLattice_ennreal`.
- Example 3.16 & Example 3.21: `isIntegralQuantale_frameQuantale_bool`,
  `isValueQuantale_frameQuantale_bool`.
- Example 3.17: `not_isAddQuantale_ennreal`,
  `not_isQuantale_addQuantaleMul_ennreal`, `ennreal_add_sSup_nonempty`,
  `ennreal_sSup_add_nonempty`, `instIsAddQuantaleWithBotENNReal`,
  `not_isIntegralQuantale_addQuantaleMul_withBot_ennreal`,
  `isValueQuantale_addQuantaleMul_withBot_ennreal`, `LawvereQuantale`,
  `isIntegralQuantale_lawvereQuantale`, `isValueQuantale_lawvereQuantale`.
- Example 3.18: `isQuantale_pi`, `pointwiseOrderHom_coe_sSup`,
  `pointwiseOrderHom_coe_sInf`, `isQuantale_pointwiseOrderHom`.
- Example 3.19: `frameQuantale_inf_sSup_le`, `frameOfIsQuantaleFrameQuantale`,
  `isQuantale_frameQuantale_iff_nonempty_frame`, `isQuantale_frameQuantale_opens`,
  `isIntegralQuantale_frameQuantale_opens`.
- Example 3.22: `instIsQuantaleUnitInterval`, `instIsIntegralQuantaleUnitInterval`,
  `instIsValueQuantaleUnitInterval`.
- Example 3.23: `isQuantale_frameQuantale_set`, `isIntegralQuantale_frameQuantale_set`,
  `not_isValueQuantale_frameQuantale_set`.
- Section 4, Definition 4.2: `isSeparated_iff_top_le`.
- Section 4, Example 4.3: `boolQuantaleCatToPreord`, `preordToBoolQuantaleCat`,
  `boolQuantaleCatToPreord_comp_preordToBoolQuantaleCat`,
  `preordToBoolQuantaleCat_comp_boolQuantaleCatToPreord`, `boolQuantaleCatEquivPreord`.
- Section 4, Example 4.4: `EQPMet`, `EQPMetHom`,
  `lawvereQuantaleCatToEQPMet`, `eqpMetToLawvereQuantaleCat`,
  `lawvereQuantaleCatToEQPMet_comp_eqpMetToLawvereQuantaleCat`,
  `eqpMetToLawvereQuantaleCat_comp_lawvereQuantaleCatToEQPMet`,
  `lawvereQuantaleCatEquivEQPMet`, `eqpMetToLawvereQuantaleCat_topology_eq`.

## Formalization Notes

- **Section 3, Example 3.4 (`\label{ex: P(X)}`, `arXiv:2604.27588v1`)**: The closing sentence
  states "Observe that $\varnothing \lhd A$ for all $A \in \mathcal{P}(X)$", omitting the
  hypothesis $A \neq \varnothing$. In $(\mathcal{P}(X), \subseteq)$, $\bot = \varnothing$, so by
  the bottom characterization ($\bot \lhd x \iff x \neq \bot$) — and as noted by the authors
  themselves in Example 3.9 (`\{A \subseteq X : A \lhd \varnothing\} = \varnothing`) — one has
  $\neg(\varnothing \lhd \varnothing)$ (taking the empty cover $\mathcal{S} = \varnothing$). We
  formalize both the disproof (`not_empty_wellBelow_empty`, `not_forall_empty_wellBelow`) and the
  sharp repaired characterization (`empty_wellBelow_iff`, `empty_wellBelow_of_nonempty`).
- **Section 3, Example 3.17 (`\label{ex: suma reales}`, `arXiv:2604.27588v1`)**: The opening
  sentence states "$([0,+\infty],\leq,+)$ is a commutative unital quantale, but it is not
  integral since its unit is $0 \neq \top = +\infty$." Under the paper's own quantale axioms
  (q2)/(q3) for arbitrary index sets $I$ (including $I = \varnothing$, where
  $\bigvee \varnothing = \bot$), any quantale satisfies $a \ast \bot = \bot$; in
  $([0, +\infty], \leq, +)$, $\bot = 0$ is the additive identity rather than an absorbing element,
  so $1 + \bigvee \varnothing = 1 + 0 = 1 \neq 0 = \bigvee_{y \in \varnothing} (1 + y)$.
  Distributivity of $+$ over suprema in $([0, +\infty], \leq, +)$ holds for all **nonempty**
  families (`ennreal_add_sSup_nonempty`, `ennreal_sSup_add_nonempty`), while adjoining an absorbing
  bottom element (`WithBot ℝ≥0∞`, corresponding to $[-\infty, +\infty]$ or $\{\bot\} \cup
  [0, +\infty]$) yields a genuine commutative unital non-integral value quantale
  (`instIsAddQuantaleWithBotENNReal`, `not_isIntegralQuantale_addQuantaleMul_withBot_ennreal`).
  By contrast, the Lawvere quantale $\mathsf{P}_+ = ([0, +\infty], \leq^{\mathrm{op}}, +)$ has
  $\bot = +\infty$ (which is absorbing for $+$) and $\top = 0$ (the unit), so it is indeed a
  commutative integral value quantale.
-/

@[expose] public section

namespace Papers.arxiv_2604_27588

open CategoryTheory PaperLib
open scoped ENNReal Quantale

universe u v

/-! ### Section 3: Concrete Complete Lattices and Value Distributive Lattices -/

section UnitIntervalLattice

/-- Helper fact witnessing `(0 : ℝ) ≤ 1` for the complete lattice on `Set.Icc (0 : ℝ) 1`. -/
local instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Complete linear order on the unit interval `Set.Icc (0 : ℝ) 1`. -/
noncomputable scoped instance instCompleteLinearOrderUnitInterval :
    CompleteLinearOrder (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- On the unit interval `Set.Icc (0 : ℝ) 1`, the well-below relation coincides with strict
inequality `<`. -/
@[grind =]
theorem wellBelow_unitInterval_iff {x y : Set.Icc (0 : ℝ) 1} :
    Order.WellBelow x y ↔ x < y :=
  Order.wellBelow_iff_lt

/-- Every element `b` of `Set.Icc (0 : ℝ) 1` is the supremum of all elements strictly below `b`. -/
theorem eq_sSup_wellBelow_unitInterval (b : Set.Icc (0 : ℝ) 1) :
    b = sSup {a : Set.Icc (0 : ℝ) 1 | a < b} := by
  simpa only [wellBelow_unitInterval_iff] using Order.eq_sSup_wellBelow b

/-- The unit interval `Set.Icc (0 : ℝ) 1` is a completely distributive lattice. -/
@[instance_reducible]
noncomputable def unitIntervalCompletelyDistribLattice :
    CompletelyDistribLattice (Set.Icc (0 : ℝ) 1) :=
  inferInstance

end UnitIntervalLattice

section PowersetLattice

variable {X : Type*}

/-- In the powerset lattice `Set X`, a nonempty subset `A` is well below a subset `B` if and only
if `A = {b}` for some `b ∈ B`. -/
theorem wellBelow_set_of_nonempty_iff {A B : Set X} (hA : A.Nonempty) :
    Order.WellBelow A B ↔ ∃ b ∈ B, A = {b} :=
  Order.wellBelow_set_iff hA

/-- In the powerset lattice `Set X`, the empty set is not well below itself (witnessing the
empty cover `∅ : Set (Set X)`). -/
theorem not_empty_wellBelow_empty : ¬ Order.WellBelow (∅ : Set X) (∅ : Set X) :=
  Order.not_wellBelow_bot

/-- Disproof of the unqualified claim that `∅` is well below every `A : Set X`: it fails at
`A = ∅` for every type `X`. -/
theorem not_forall_empty_wellBelow (X : Type*) :
    ¬ ∀ A : Set X, Order.WellBelow (∅ : Set X) A := fun h ↦
  not_empty_wellBelow_empty (h ∅)

/-- Sharp characterization of `∅` being well below `A` in `Set X`: it holds if and only if `A`
is nonempty. -/
@[simp, grind =]
theorem empty_wellBelow_iff {A : Set X} :
    Order.WellBelow (∅ : Set X) A ↔ A.Nonempty := by
  rw [← Set.bot_eq_empty, Order.bot_wellBelow_iff, Set.bot_eq_empty, Set.nonempty_iff_ne_empty]

/-- In `Set X`, `∅` is well below every nonempty subset `A`. -/
theorem empty_wellBelow_of_nonempty {A : Set X} (hA : A.Nonempty) :
    Order.WellBelow (∅ : Set X) A :=
  empty_wellBelow_iff.mpr hA

/-- In the completely distributive lattice `Set X`, every subset `B` is the union of all subsets
well below `B`. -/
theorem eq_sSup_wellBelow_set (B : Set X) :
    B = sSup {A : Set X | Order.WellBelow A B} :=
  Order.eq_sSup_wellBelow B

/-- In `Set X`, the set of subsets well below `∅` is empty. -/
@[simp]
theorem setOf_wellBelow_empty :
    {A : Set X | Order.WellBelow A (∅ : Set X)} = ∅ := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact Order.not_wellBelow_bot

end PowersetLattice

section ProductCompletelyDistribLattice

/-- The Cartesian product `(∀ l, L l)` of an arbitrary family of completely distributive lattices
carries a `CompletelyDistribLattice` structure under the componentwise order. -/
@[instance_reducible]
noncomputable def piCompletelyDistribLattice {Λ : Type*} (L : Λ → Type*)
    [∀ l, CompletelyDistribLattice (L l)] : CompletelyDistribLattice (∀ l, L l) :=
  inferInstance

/-- Componentwise complete distributivity law for Cartesian products of completely distributive
lattices: `⨅ i, ⨆ j, a i j = ⨆ f, ⨅ i, a i (f i)`. -/
theorem iInf_iSup_eq_pi {Λ : Type*} (L : Λ → Type*) [∀ l, CompletelyDistribLattice (L l)]
    {ι : Sort*} {κ : ι → Sort*} (a : ∀ i, κ i → (∀ l, L l)) :
    (⨅ i, ⨆ j, a i j) = ⨆ f : (∀ i, κ i), ⨅ i, a i (f i) :=
  funext fun l ↦ by
    simp only [iInf_apply, iSup_apply, iInf_iSup_eq]

end ProductCompletelyDistribLattice

section ValueDistribLatticeExamples

/-- The two-element Boolean chain `Bool` is a value distributive lattice. -/
theorem isValueDistribLattice_bool : Order.IsValueDistribLattice Bool :=
  inferInstance

/-- The extended nonnegative real line `ℝ≥0∞` is a value distributive lattice. -/
theorem isValueDistribLattice_ennreal : Order.IsValueDistribLattice ℝ≥0∞ :=
  inferInstance

end ValueDistribLatticeExamples

/-! ### Section 3: Concrete Quantales and Value Quantales -/

section ConcreteQuantales

/-- `Quantale.FrameQuantale Bool` (`(2, ≤, ∧)`) is an integral quantale. -/
theorem isIntegralQuantale_frameQuantale_bool :
    Quantale.IsIntegralQuantale (Quantale.FrameQuantale Bool) :=
  inferInstance

/-- `Quantale.FrameQuantale Bool` (`(2, ≤, ∧)`) is a value quantale. -/
theorem isValueQuantale_frameQuantale_bool :
    Quantale.IsValueQuantale (Quantale.FrameQuantale Bool) :=
  inferInstance

/-- `(ℝ≥0∞, ≤, +)` is not an additive quantale with respect to empty suprema, since
`1 + sSup ∅ = 1 + 0 = 1 ≠ 0 = ⨆ y ∈ ∅, 1 + y`. -/
theorem not_isAddQuantale_ennreal : ¬ IsAddQuantale ℝ≥0∞ := by
  intro h
  have h1 : (1 : ℝ≥0∞) + ⊥ = ⊥ := @AddQuantale.add_bot ℝ≥0∞ _ _ h 1
  simp only [bot_eq_zero, add_zero, one_ne_zero] at h1

/-- `Quantale.AddQuantaleMul ℝ≥0∞` is not a quantale with respect to empty suprema, since
`(1 : ℝ≥0∞)` does not absorb `⊥ = 0`. -/
theorem not_isQuantale_addQuantaleMul_ennreal :
    ¬ IsQuantale (Quantale.AddQuantaleMul ℝ≥0∞) := by
  intro h
  have h1 : (⟨1⟩ : Quantale.AddQuantaleMul ℝ≥0∞) * ⊥ = ⊥ :=
    @Quantale.mul_bot (Quantale.AddQuantaleMul ℝ≥0∞) _ _ h ⟨1⟩
  have hval : (1 : ℝ≥0∞) + 0 = 0 := congrArg Quantale.AddQuantaleMul.val h1
  simp only [add_zero, one_ne_zero] at hval

/-- In `(ℝ≥0∞, ≤, +)`, addition distributes from the left over every nonempty supremum. -/
theorem ennreal_add_sSup_nonempty (a : ℝ≥0∞) {s : Set ℝ≥0∞} (hs : s.Nonempty) :
    a + sSup s = ⨆ b ∈ s, a + b :=
  ENNReal.add_sSup hs

/-- In `(ℝ≥0∞, ≤, +)`, addition distributes from the right over every nonempty supremum. -/
theorem ennreal_sSup_add_nonempty {s : Set ℝ≥0∞} (hs : s.Nonempty) (a : ℝ≥0∞) :
    sSup s + a = ⨆ b ∈ s, b + a :=
  ENNReal.sSup_add hs

private theorem withBot_ennreal_add_sSup (a : WithBot ℝ≥0∞) (s : Set (WithBot ℝ≥0∞)) :
    a + sSup s = ⨆ y ∈ s, a + y := by
  cases a with
  | bot =>
    simp only [WithBot.bot_add, iSup_bot]
  | coe a =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [sSup_empty, WithBot.add_bot, Set.mem_empty_iff_false, iSup_false, iSup_bot]
    · refine le_antisymm ?_ (iSup₂_le fun y hy ↦ add_le_add_right (le_sSup hy) _)
      by_cases hall : ∀ y ∈ s, y = (⊥ : WithBot ℝ≥0∞)
      · have hs_eq : sSup s = ⊥ := le_bot_iff.mp (sSup_le fun y hy ↦ (hall y hy).le)
        rw [hs_eq, WithBot.add_bot]
        exact bot_le
      · push Not at hall
        obtain ⟨y₀, hy₀s, hy₀ne⟩ := hall
        set t : Set ℝ≥0∞ := {x : ℝ≥0∞ | (x : WithBot ℝ≥0∞) ∈ s}
        have ht : t.Nonempty := by
          cases y₀ with
          | bot => exact (hy₀ne rfl).elim
          | coe x₀ => exact ⟨x₀, hy₀s⟩
        have hs_le : sSup s ≤ ((sSup t : ℝ≥0∞) : WithBot ℝ≥0∞) := by
          refine sSup_le fun y hy ↦ ?_
          cases y with
          | bot => exact bot_le
          | coe x => exact WithBot.coe_le_coe.mpr (le_sSup hy)
        calc
          (a : WithBot ℝ≥0∞) + sSup s
            ≤ (a : WithBot ℝ≥0∞) + ((sSup t : ℝ≥0∞) : WithBot ℝ≥0∞) :=
              add_le_add_right hs_le _
          _ = ((a + sSup t : ℝ≥0∞) : WithBot ℝ≥0∞) := rfl
          _ = ((⨆ x ∈ t, a + x : ℝ≥0∞) : WithBot ℝ≥0∞) := by rw [ENNReal.add_sSup ht]
          _ ≤ ⨆ y ∈ s, (a : WithBot ℝ≥0∞) + y := by
              have hle : ∀ z : WithBot ℝ≥0∞,
                  (∀ y ∈ s, (a : WithBot ℝ≥0∞) + y ≤ z) →
                  ((⨆ x ∈ t, a + x : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ z := by
                intro z hz
                cases z with
                | bot =>
                  obtain ⟨x₀, hx₀⟩ := ht
                  have hbot := hz (x₀ : WithBot ℝ≥0∞) hx₀
                  exact (WithBot.coe_ne_bot (le_bot_iff.mp hbot)).elim
                | coe z =>
                  refine WithBot.coe_le_coe.mpr (iSup₂_le fun x hx ↦ ?_)
                  exact WithBot.coe_le_coe.mp (hz (x : WithBot ℝ≥0∞) hx)
              exact hle _ fun y hy ↦ le_iSup₂ (f := fun y _ ↦ (a : WithBot ℝ≥0∞) + y) y hy

/-- Adjoining an absorbing bottom element to `(ℝ≥0∞, ≤, +)` yields a genuine commutative unital
additive quantale `WithBot ℝ≥0∞`. -/
noncomputable scoped instance instIsAddQuantaleWithBotENNReal : IsAddQuantale (WithBot ℝ≥0∞) where
  add_sSup_distrib := withBot_ennreal_add_sSup
  sSup_add_distrib s a := by
    simpa only [add_comm] using withBot_ennreal_add_sSup a s

/-- The commutative unital value quantale `Quantale.AddQuantaleMul (WithBot ℝ≥0∞)` is not
integral, because its multiplicative unit `0` is strictly below `⊤ = ∞`. -/
theorem not_isIntegralQuantale_addQuantaleMul_withBot_ennreal :
    ¬ Quantale.IsIntegralQuantale (Quantale.AddQuantaleMul (WithBot ℝ≥0∞)) := by
  intro h
  have h1 : ((0 : ℝ≥0∞) : WithBot ℝ≥0∞) = ((⊤ : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    congrArg Quantale.AddQuantaleMul.val h.one_eq_top
  exact ENNReal.zero_ne_top (WithBot.coe_inj.mp h1)

/-- `Quantale.AddQuantaleMul (WithBot ℝ≥0∞)` is a value quantale. -/
theorem isValueQuantale_addQuantaleMul_withBot_ennreal :
    Quantale.IsValueQuantale (Quantale.AddQuantaleMul (WithBot ℝ≥0∞)) :=
  inferInstance

/-- The Lawvere quantale $\mathsf{P}_+ = ([0, +\infty], \le^{\mathrm{op}}, +)$, represented as
`Quantale.AddQuantaleMul (ℝ≥0∞ᵒᵈ)`. -/
abbrev LawvereQuantale : Type := Quantale.AddQuantaleMul (ℝ≥0∞ᵒᵈ)

/-- The Lawvere quantale `LawvereQuantale` is an integral quantale. -/
theorem isIntegralQuantale_lawvereQuantale : Quantale.IsIntegralQuantale LawvereQuantale :=
  inferInstance

/-- The Lawvere quantale `LawvereQuantale` is a value quantale. -/
theorem isValueQuantale_lawvereQuantale : Quantale.IsValueQuantale LawvereQuantale :=
  inferInstance

/-- Function spaces `X → Q` into a quantale `Q` form a quantale under pointwise operations. -/
theorem isQuantale_pi (X Q : Type*) [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] :
    IsQuantale (X → Q) :=
  Pi.instIsQuantale

/-- The supremum of a subset `s` in `Quantale.PointwiseOrderHom X Q` agrees pointwise with its
supremum in `X → Q`. -/
theorem pointwiseOrderHom_coe_sSup {X Q : Type*} [Preorder X] [CompleteLattice Q]
    (s : Set (Quantale.PointwiseOrderHom X Q)) :
    (⇑(sSup s) : X → Q) = sSup ((fun f : Quantale.PointwiseOrderHom X Q ↦ (f : X → Q)) '' s) := by
  funext x
  rw [Quantale.PointwiseOrderHom.sSup_apply, sSup_apply]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun f hf ↦ le_iSup_of_le ⟨f, ⟨f, hf, rfl⟩⟩ le_rfl
  · refine iSup_le fun g ↦ ?_
    obtain ⟨f, hf, hEq⟩ := g.2
    exact le_iSup₂_of_le f hf (congrFun hEq x).ge

/-- The infimum of a subset `s` in `Quantale.PointwiseOrderHom X Q` agrees pointwise with its
infimum in `X → Q`. -/
theorem pointwiseOrderHom_coe_sInf {X Q : Type*} [Preorder X] [CompleteLattice Q]
    (s : Set (Quantale.PointwiseOrderHom X Q)) :
    (⇑(sInf s) : X → Q) = sInf ((fun f : Quantale.PointwiseOrderHom X Q ↦ (f : X → Q)) '' s) := by
  funext x
  rw [Quantale.PointwiseOrderHom.sInf_apply, sInf_apply]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun ⟨_, f, hf, hEq⟩ ↦ iInf₂_le_of_le f hf (hEq ▸ le_rfl)
  · exact le_iInf₂ fun f hf ↦ iInf_le_of_le ⟨f, ⟨f, hf, rfl⟩⟩ le_rfl

/-- The isotone maps `Quantale.PointwiseOrderHom X Q` from a preorder `X` into a quantale `Q` form
a quantale under pointwise operations. -/
theorem isQuantale_pointwiseOrderHom (X Q : Type*) [Preorder X] [Semigroup Q]
    [CompleteLattice Q] [IsQuantale Q] :
    IsQuantale (Quantale.PointwiseOrderHom X Q) :=
  inferInstance

/-- Helper lemma extracting frame distributivity `a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b` from
`IsQuantale (Quantale.FrameQuantale L)`. -/
theorem frameQuantale_inf_sSup_le {L : Type*} [CompleteLattice L]
    [IsQuantale (Quantale.FrameQuantale L)] (a : L) (s : Set L) :
    a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b := by
  have h : Quantale.FrameQuantale.mk a * sSup (Quantale.FrameQuantale.mk '' s) =
      ⨆ y ∈ Quantale.FrameQuantale.mk '' s, Quantale.FrameQuantale.mk a * y :=
    mul_sSup_distrib
  have hval := congrArg Quantale.FrameQuantale.val h
  simp only [Quantale.FrameQuantale.val_mul, Quantale.FrameQuantale.val_sSup,
    Quantale.FrameQuantale.val_iSup, iSup_image] at hval
  rw [← sSup_eq_iSup] at hval
  exact hval.le

/-- Every complete lattice `L` whose meet-quantale `Quantale.FrameQuantale L` satisfies
`IsQuantale` carries a canonical `Order.Frame L` structure. -/
@[instance_reducible]
def frameOfIsQuantaleFrameQuantale (L : Type*) [CompleteLattice L]
    [IsQuantale (Quantale.FrameQuantale L)] : Order.Frame L :=
  Order.Frame.ofMinimalAxioms { inf_sSup_le_iSup_inf := frameQuantale_inf_sSup_le }

/-- Definitional formula for `frameOfIsQuantaleFrameQuantale`. -/
theorem frameOfIsQuantaleFrameQuantale_def (L : Type*) [CompleteLattice L]
    [IsQuantale (Quantale.FrameQuantale L)] :
    frameOfIsQuantaleFrameQuantale L =
      Order.Frame.ofMinimalAxioms { inf_sSup_le_iSup_inf := frameQuantale_inf_sSup_le } := rfl

/-- A complete lattice `L` yields a quantale `(L, ≤, ⊓)` (`Quantale.FrameQuantale L`) if and only
if `L` admits a compatible `Order.Frame` structure (sharing the same `CompleteLattice`). -/
theorem isQuantale_frameQuantale_iff_nonempty_frame (L : Type*) [inst : CompleteLattice L] :
    Nonempty (IsQuantale (Quantale.FrameQuantale L)) ↔
      ∃ f : Order.Frame L, f.toCompleteLattice = inst :=
  ⟨fun ⟨_⟩ ↦ ⟨frameOfIsQuantaleFrameQuantale L, rfl⟩,
    fun ⟨f, hf⟩ ↦ ⟨by cases hf; exact Quantale.FrameQuantale.instIsQuantale⟩⟩

/-- The open-set lattice `TopologicalSpace.Opens X` of a topological space `X` yields a
commutative quantale `Quantale.FrameQuantale (TopologicalSpace.Opens X)`. -/
theorem isQuantale_frameQuantale_opens (X : Type*) [TopologicalSpace X] :
    IsQuantale (Quantale.FrameQuantale (TopologicalSpace.Opens X)) :=
  inferInstance

/-- `Quantale.FrameQuantale (TopologicalSpace.Opens X)` is an integral quantale. -/
theorem isIntegralQuantale_frameQuantale_opens (X : Type*) [TopologicalSpace X] :
    Quantale.IsIntegralQuantale (Quantale.FrameQuantale (TopologicalSpace.Opens X)) :=
  inferInstance

/-- Helper fact witnessing `(0 : ℝ) ≤ 1` for the quantale instances on `Set.Icc (0 : ℝ) 1`. -/
local instance instFactZeroLeOneRealQuantale : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private theorem unitInterval_mul_sSup (x : Set.Icc (0 : ℝ) 1) (s : Set (Set.Icc (0 : ℝ) 1)) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [sSup_empty, Set.mem_empty_iff_false, iSup_false, iSup_bot]
    exact Subtype.ext (mul_zero (x : ℝ))
  · refine le_antisymm ?_ (iSup₂_le fun y hy ↦ mul_le_mul_of_nonneg_left (le_sSup hy) x.2.1)
    rcases eq_or_lt_of_le (x.2.1 : (0 : ℝ) ≤ x) with hx0 | hxpos
    · have hx : x = 0 := Subtype.ext hx0.symm
      rw [hx, zero_mul]
      exact bot_le
    · rw [← Subtype.coe_le_coe]
      change (x : ℝ) * (sSup s : Set.Icc (0 : ℝ) 1) ≤ (⨆ y ∈ s, x * y : Set.Icc (0 : ℝ) 1)
      rw [Set.Icc.coe_sSup zero_le_one hs]
      have hle : sSup ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) '' s) ≤
          ((⨆ y ∈ s, x * y : Set.Icc (0 : ℝ) 1) : ℝ) / (x : ℝ) := by
        refine csSup_le (hs.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [le_div_iff₀ hxpos, mul_comm]
        exact Subtype.coe_le_coe.mpr (le_iSup₂ (f := fun y _ ↦ x * y) y hy)
      exact (le_div_iff₀' hxpos).mp hle

/-- The unit interval `Set.Icc (0 : ℝ) 1` with its standard order and multiplication is a
quantale. -/
noncomputable scoped instance instIsQuantaleUnitInterval : IsQuantale (Set.Icc (0 : ℝ) 1) where
  mul_sSup_distrib := unitInterval_mul_sSup
  sSup_mul_distrib s x := by
    simpa only [mul_comm] using unitInterval_mul_sSup x s

/-- The multiplicative unit-interval quantale `(Set.Icc (0 : ℝ) 1, ≤, *)` is integral. -/
noncomputable scoped instance instIsIntegralQuantaleUnitInterval :
    Quantale.IsIntegralQuantale (Set.Icc (0 : ℝ) 1) where
  one_eq_top := rfl

/-- The multiplicative unit-interval quantale `(Set.Icc (0 : ℝ) 1, ≤, *)` is a value quantale. -/
noncomputable scoped instance instIsValueQuantaleUnitInterval :
    Quantale.IsValueQuantale (Set.Icc (0 : ℝ) 1) where

/-- The powerset frame quantale `Quantale.FrameQuantale (Set X)` (`(P(X), ⊆, ∩)`) is a quantale. -/
theorem isQuantale_frameQuantale_set (X : Type*) :
    IsQuantale (Quantale.FrameQuantale (Set X)) :=
  inferInstance

/-- The powerset frame quantale `Quantale.FrameQuantale (Set X)` is an integral quantale. -/
theorem isIntegralQuantale_frameQuantale_set (X : Type*) :
    Quantale.IsIntegralQuantale (Quantale.FrameQuantale (Set X)) :=
  inferInstance

/-- Whenever `X` has at least two distinct elements (`Nontrivial X`), the powerset frame quantale
`Quantale.FrameQuantale (Set X)` is not a value quantale. -/
theorem not_isValueQuantale_frameQuantale_set (X : Type*) [Nontrivial X] :
    ¬ Quantale.IsValueQuantale (Quantale.FrameQuantale (Set X)) := fun h ↦ by
  have hval : Order.IsValueDistribLattice (Set X) :=
    Order.IsValueDistribLattice.of_orderIso (Quantale.FrameQuantale.orderIso (L := Set X))
  exact Order.not_isValueDistribLattice_set hval

end ConcreteQuantales

/-! ### Section 4: Enriched Categories, Preorders, and Extended Quasi-Pseudometric Spaces -/

section Separation

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

omit [IsQuantale Q] in
/-- Separation of a `QuantaleCat Q` is equivalent to the `⊤ ≤ X.hom x y` formulation:
`∀ x y, ⊤ ≤ X.hom x y → ⊤ ≤ X.hom y x → x = y`. -/
theorem isSeparated_iff_top_le (X : Quantale.QuantaleCat.{u} Q) :
    (∀ x y : X, (⊤ : Q) ≤ X.hom x y → (⊤ : Q) ≤ X.hom y x → x = y) ↔ X.IsSeparated := by
  rw [Quantale.QuantaleCat.isSeparated_iff]
  simp only [top_le_iff]

end Separation

section BoolQuantaleCatPreord

/-- Underlying preorder on the carrier of a `Quantale.FrameQuantale Bool`-enriched category,
defined by `x ≤ y ↔ (X.hom x y).val = true`. -/
@[instance_reducible]
def preorderOfBoolQuantaleCat (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) :
    Preorder X where
  le x y := (X.hom x y).val = true
  le_refl x := by
    have h := X.hom_self x
    exact congrArg Quantale.FrameQuantale.val h
  le_trans x y z hxy hyz := by
    have h := X.mul_le_hom x z y
    rw [Quantale.FrameQuantale.le_iff, Quantale.FrameQuantale.val_mul, hxy, hyz] at h
    exact top_unique h

/-- Definitional formula for `preorderOfBoolQuantaleCat`. -/
theorem preorderOfBoolQuantaleCat_def
    (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) :
    preorderOfBoolQuantaleCat X =
      { le := fun x y ↦ (X.hom x y).val = true
        le_refl := fun x ↦ congrArg Quantale.FrameQuantale.val (X.hom_self x)
        le_trans := fun x y z hxy hyz ↦ by
          have h := X.mul_le_hom x z y
          rw [Quantale.FrameQuantale.le_iff, Quantale.FrameQuantale.val_mul, hxy, hyz] at h
          exact top_unique h } := rfl

/-- Characterization of `≤` in `preorderOfBoolQuantaleCat X`. -/
@[simp, grind =]
theorem preorderOfBoolQuantaleCat_le_iff
    (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) (x y : X) :
    (preorderOfBoolQuantaleCat X).le x y ↔ (X.hom x y).val = true := Iff.rfl

/-- Functor from `QuantaleCat (FrameQuantale Bool)` to `Preord`, sending a `2`-category `(X, a)`
to the preordered set `(X, fun x y ↦ (a x y).val = true)`. -/
def boolQuantaleCatToPreord :
    Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool) ⥤ Preord.{u} where
  obj X := @Preord.of X (preorderOfBoolQuantaleCat X)
  map {X Y} f :=
    @Preord.ofHom X Y (preorderOfBoolQuantaleCat X) (preorderOfBoolQuantaleCat Y)
      (@OrderHom.mk X Y (preorderOfBoolQuantaleCat X) (preorderOfBoolQuantaleCat Y) f.toFun
        fun x y hxy ↦ by
          have h := f.map_hom_le x y
          rw [Quantale.FrameQuantale.le_iff, hxy] at h
          exact top_unique h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `boolQuantaleCatToPreord`. -/
@[simp, grind =]
theorem boolQuantaleCatToPreord_obj
    (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) :
    boolQuantaleCatToPreord.obj X = @Preord.of X (preorderOfBoolQuantaleCat X) := rfl

/-- Morphism action of `boolQuantaleCatToPreord` on elements. -/
@[grind =]
theorem boolQuantaleCatToPreord_map_apply
    {X Y : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)} (f : X ⟶ Y) (x : X) :
    (boolQuantaleCatToPreord.map f) x = f.toFun x := rfl

/-- Functor from `Preord` to `QuantaleCat (FrameQuantale Bool)`, sending a preordered set
`(X, ≤)` to `Quantale.QuantaleCat.ofPreorderBool X`. -/
noncomputable def preordToBoolQuantaleCat :
    Preord.{u} ⥤ Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool) where
  obj X := Quantale.QuantaleCat.ofPreorderBool X
  map {X Y} f :=
    { toFun := fun x : X ↦ f x
      le_hom := fun (x y : X) ↦ by
        classical
        change decide (x ≤ y) ≤ decide (f x ≤ f y)
        by_cases h : x ≤ y
        · simp only [h, f.hom.monotone h, decide_true, le_refl]
        · simp only [h, decide_false, Bool.false_le] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `preordToBoolQuantaleCat`. -/
@[simp, grind =]
theorem preordToBoolQuantaleCat_obj (X : Preord.{u}) :
    preordToBoolQuantaleCat.obj X = Quantale.QuantaleCat.ofPreorderBool X := rfl

/-- Morphism action of `preordToBoolQuantaleCat` on elements. -/
@[simp, grind =]
theorem preordToBoolQuantaleCat_map_apply {X Y : Preord.{u}} (f : X ⟶ Y) (x : X) :
    (preordToBoolQuantaleCat.map f).toFun x = f x := rfl

/-- Round-trip identity on hom-objects for converting a `2`-category to a preorder and back. -/
theorem ofPreorderBool_hom_preorderOfBoolQuantaleCat
    (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) (x y : X) :
    (@Quantale.QuantaleCat.ofPreorderBool X (preorderOfBoolQuantaleCat X)).hom x y =
      X.hom x y := by
  have hof := @Quantale.QuantaleCat.ofPreorderBool_hom X (preorderOfBoolQuantaleCat X) x y
  rw [hof]
  apply Quantale.FrameQuantale.ext
  apply Bool.eq_iff_iff.mpr
  classical
  exact decide_eq_true_iff

private theorem boolQuantaleCat_hom_roundtrip
    (X : Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) :
    (boolQuantaleCatToPreord ⋙ preordToBoolQuantaleCat).obj X = X := by
  cases X with
  | mk carrier hom top_le_self mul_le_hom =>
    have hhom : (@Quantale.QuantaleCat.ofPreorderBool carrier
        (preorderOfBoolQuantaleCat ⟨carrier, hom, top_le_self, mul_le_hom⟩)).hom = hom :=
      funext fun x ↦ funext fun y ↦
        ofPreorderBool_hom_preorderOfBoolQuantaleCat ⟨carrier, hom, top_le_self, mul_le_hom⟩ x y
    change Quantale.QuantaleCat.mk carrier
      (@Quantale.QuantaleCat.ofPreorderBool carrier
        (preorderOfBoolQuantaleCat ⟨carrier, hom, top_le_self, mul_le_hom⟩)).hom _ _ =
      Quantale.QuantaleCat.mk carrier hom top_le_self mul_le_hom
    congr 1

private theorem preorderOfBoolQuantaleCat_ofPreorderBool (X : Type u) [inst : Preorder X] :
    preorderOfBoolQuantaleCat (Quantale.QuantaleCat.ofPreorderBool X) = inst := by
  apply Preorder.ext
  intro x y
  classical
  change decide (inst.le x y) = true ↔ inst.le x y
  exact decide_eq_true_iff

private theorem preord_obj_roundtrip (X : Preord.{u}) :
    (preordToBoolQuantaleCat ⋙ boolQuantaleCatToPreord).obj X = X := by
  cases X with
  | of carrier =>
    change @Preord.of carrier
      (preorderOfBoolQuantaleCat (Quantale.QuantaleCat.ofPreorderBool carrier)) =
      Preord.of carrier
    congr 1
    exact preorderOfBoolQuantaleCat_ofPreorderBool carrier

private theorem quantaleFunctor_heq_of_hom_eq
    {Q : Type v} [Semigroup Q] [CompleteLattice Q]
    {A₁ A₂ B₁ B₂ : Quantale.QuantaleCat.{u} Q} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂) (hfun : g₁.toFun ≍ g₂.toFun) : g₁ ≍ g₂ := by
  subst hA
  subst hB
  exact heq_of_eq (Quantale.QuantaleFunctor.ext (congrFun (eq_of_heq hfun)))

private theorem preord_hom_heq_of_fun_eq
    {A₁ A₂ B₁ B₂ : Preord.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂) (hfun : (⇑g₁.hom : A₁ → B₁) ≍ (⇑g₂.hom : A₂ → B₂)) :
    g₁ ≍ g₂ := by
  subst hA
  subst hB
  exact heq_of_eq (Preord.ext (congrFun (eq_of_heq hfun)))

/-- Strict isomorphism law `boolQuantaleCatToPreord ⋙ preordToBoolQuantaleCat = 𝟭 _`. -/
theorem boolQuantaleCatToPreord_comp_preordToBoolQuantaleCat :
    boolQuantaleCatToPreord.{u} ⋙ preordToBoolQuantaleCat.{u} =
      𝟭 (Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool)) := by
  refine Functor.hext boolQuantaleCat_hom_roundtrip fun X Y f ↦ ?_
  exact quantaleFunctor_heq_of_hom_eq (boolQuantaleCat_hom_roundtrip X)
    (boolQuantaleCat_hom_roundtrip Y) _ _ HEq.rfl

/-- Strict isomorphism law `preordToBoolQuantaleCat ⋙ boolQuantaleCatToPreord = 𝟭 Preord`. -/
theorem preordToBoolQuantaleCat_comp_boolQuantaleCatToPreord :
    preordToBoolQuantaleCat.{u} ⋙ boolQuantaleCatToPreord.{u} = 𝟭 Preord.{u} := by
  refine Functor.hext preord_obj_roundtrip fun X Y f ↦ ?_
  exact preord_hom_heq_of_fun_eq (preord_obj_roundtrip X) (preord_obj_roundtrip Y) _ _ HEq.rfl

/-- Equivalence of categories between `QuantaleCat (FrameQuantale Bool)` and `Preord`. -/
noncomputable def boolQuantaleCatEquivPreord :
    Quantale.QuantaleCat.{u} (Quantale.FrameQuantale Bool) ≌ Preord.{u} where
  functor := boolQuantaleCatToPreord
  inverse := preordToBoolQuantaleCat
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom :=
          { toFun := id
            le_hom := fun x y ↦ (ofPreorderBool_hom_preorderOfBoolQuantaleCat X x y).ge }
        inv :=
          { toFun := id
            le_hom := fun x y ↦ (ofPreorderBool_hom_preorderOfBoolQuantaleCat X x y).le }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom :=
          Preord.ofHom
            (X := (preordToBoolQuantaleCat ⋙ boolQuantaleCatToPreord).obj X) (Y := X)
            { toFun := id
              monotone' := fun x y hxy ↦ by
                classical
                exact of_decide_eq_true hxy }
        inv :=
          Preord.ofHom
            (X := X) (Y := (preordToBoolQuantaleCat ⋙ boolQuantaleCatToPreord).obj X)
            { toFun := id
              monotone' := fun x y hxy ↦ by
                classical
                exact decide_eq_true hxy }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

end BoolQuantaleCatPreord

section LawvereEQPMet

/-- An **extended quasi-pseudometric space**: a carrier type `carrier` equipped with a distance
function `edist : carrier → carrier → ℝ≥0∞` satisfying `QuasiUniformity.IsExtQuasiPseudometric`. -/
structure EQPMet where
  /-- The underlying set of points. -/
  carrier : Type u
  /-- The extended quasi-pseudometric distance function. -/
  edist : carrier → carrier → ℝ≥0∞
  /-- Proof that `edist` satisfies the extended quasi-pseudometric axioms. -/
  isExtQuasiPseudometric : QuasiUniformity.IsExtQuasiPseudometric edist

namespace EQPMet

/-- Coerce an `EQPMet` to its underlying carrier type. -/
instance instCoeSort : CoeSort EQPMet.{u} (Type u) := ⟨EQPMet.carrier⟩

/-- Diagonal distance vanishes in an `EQPMet`. -/
@[simp, grind =]
theorem edist_self (X : EQPMet.{u}) (x : X) : X.edist x x = 0 :=
  X.isExtQuasiPseudometric.self x

/-- Triangle inequality in an `EQPMet`. -/
theorem edist_triangle (X : EQPMet.{u}) (x y z : X) : X.edist x z ≤ X.edist x y + X.edist y z :=
  X.isExtQuasiPseudometric.triangle x y z

end EQPMet

/-- A **nonexpansive map** between extended quasi-pseudometric spaces `X` and `Y`: a function
`toFun : X → Y` satisfying `Y.edist (toFun x) (toFun y) ≤ X.edist x y` for all `x, y : X`. -/
structure EQPMetHom (X Y : EQPMet.{u}) where
  /-- The underlying function on points. -/
  toFun : X → Y
  /-- Nonexpansiveness: `Y.edist (toFun x) (toFun y) ≤ X.edist x y`. -/
  edist_le (x y : X) : Y.edist (toFun x) (toFun y) ≤ X.edist x y

namespace EQPMetHom

variable {X Y Z W : EQPMet.{u}}

/-- `FunLike` instance for `EQPMetHom`. -/
instance instFunLike : FunLike (EQPMetHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `EQPMetHom`. -/
@[ext]
theorem ext {f g : EQPMetHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `EQPMetHom.mk`. -/
@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : ∀ x y : X, Y.edist (f x) (f y) ≤ X.edist x y) :
    ⇑(mk f hf) = f := rfl

/-- Coercion to function agrees with `toFun`. -/
@[simp, grind =]
theorem toFun_eq_coe (f : EQPMetHom X Y) : f.toFun = f := rfl

/-- Nonexpansiveness inequality using function coercion. -/
theorem map_edist_le (f : EQPMetHom X Y) (x y : X) : Y.edist (f x) (f y) ≤ X.edist x y :=
  f.edist_le x y

variable (X) in
/-- Identity nonexpansive map on `X`. -/
def id : EQPMetHom X X where
  toFun x := x
  edist_le _ _ := le_rfl

/-- Evaluation of `EQPMetHom.id`. -/
@[simp, grind =]
theorem id_apply (x : X) : EQPMetHom.id X x = x := rfl

/-- Composition of nonexpansive maps between extended quasi-pseudometric spaces. -/
def comp (g : EQPMetHom Y Z) (f : EQPMetHom X Y) : EQPMetHom X Z where
  toFun x := g (f x)
  edist_le x y := (g.edist_le (f x) (f y)).trans (f.edist_le x y)

/-- Evaluation of `EQPMetHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : EQPMetHom Y Z) (f : EQPMetHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end EQPMetHom

namespace EQPMet

/-- Category instance on `EQPMet.{u}` with nonexpansive maps `EQPMetHom` as morphisms. -/
instance instCategory : Category.{u} EQPMet.{u} where
  Hom X Y := EQPMetHom X Y
  id X := EQPMetHom.id X
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Categorical identity on `EQPMet` is `EQPMetHom.id`. -/
@[simp, grind =]
theorem id_eq_eqpMetHom_id (X : EQPMet.{u}) : (𝟙 X : X ⟶ X) = EQPMetHom.id X := rfl

/-- Categorical composition on `EQPMet` is `EQPMetHom.comp`. -/
@[simp, grind =]
theorem comp_eq_eqpMetHom_comp {X Y Z : EQPMet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = g.comp f := rfl

/-- Pointwise evaluation of the identity morphism in `EQPMet`. -/
@[simp, grind =]
theorem id_apply (X : EQPMet.{u}) (x : X) : (𝟙 X : X ⟶ X).toFun x = x := rfl

/-- Pointwise evaluation of morphism composition in `EQPMet`. -/
@[simp, grind =]
theorem comp_apply {X Y Z : EQPMet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

end EQPMet

/-- Functor from `QuantaleCat LawvereQuantale` to `EQPMet`, extracting the extended
quasi-pseudometric `d(x, y) = ofDual (X.hom x y).val`. -/
def lawvereQuantaleCatToEQPMet :
    Quantale.QuantaleCat.{u} LawvereQuantale ⥤ EQPMet.{u} where
  obj X :=
    { carrier := X
      edist := fun x y ↦ OrderDual.ofDual (X.hom x y).val
      isExtQuasiPseudometric :=
        ⟨fun x ↦ by
          have h := X.hom_self x
          exact congrArg (OrderDual.ofDual ∘ Quantale.AddQuantaleMul.val) h,
        fun x y z ↦ X.mul_le_hom x z y⟩ }
  map {X Y} f :=
    { toFun := f.toFun
      edist_le := fun x y ↦ f.map_hom_le x y }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `lawvereQuantaleCatToEQPMet` on extended distances. -/
@[simp, grind =]
theorem lawvereQuantaleCatToEQPMet_obj_edist
    (X : Quantale.QuantaleCat.{u} LawvereQuantale) (x y : X) :
    (lawvereQuantaleCatToEQPMet.obj X).edist x y = OrderDual.ofDual (X.hom x y).val := rfl

/-- Morphism action of `lawvereQuantaleCatToEQPMet` on elements. -/
@[simp, grind =]
theorem lawvereQuantaleCatToEQPMet_map_apply
    {X Y : Quantale.QuantaleCat.{u} LawvereQuantale} (f : X ⟶ Y) (x : X) :
    (lawvereQuantaleCatToEQPMet.map f).toFun x = f.toFun x := rfl

/-- Functor from `EQPMet` to `QuantaleCat LawvereQuantale`, viewing an extended quasi-pseudometric
space `(X, d)` as a `LawvereQuantale`-enriched category. -/
def eqpMetToLawvereQuantaleCat :
    EQPMet.{u} ⥤ Quantale.QuantaleCat.{u} LawvereQuantale where
  obj X :=
    { carrier := X
      hom := fun x y ↦ ⟨OrderDual.toDual (X.edist x y)⟩
      top_le_self := fun x ↦ by
        change X.edist x x ≤ 0
        exact (X.edist_self x).le
      mul_le_hom := fun x y z ↦ X.edist_triangle x z y }
  map {X Y} f :=
    { toFun := f.toFun
      le_hom := fun x y ↦ f.map_edist_le x y }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `eqpMetToLawvereQuantaleCat` on hom-objects. -/
@[simp, grind =]
theorem eqpMetToLawvereQuantaleCat_obj_hom (X : EQPMet.{u}) (x y : X) :
    (eqpMetToLawvereQuantaleCat.obj X).hom x y = ⟨OrderDual.toDual (X.edist x y)⟩ := rfl

/-- Morphism action of `eqpMetToLawvereQuantaleCat` on elements. -/
@[simp, grind =]
theorem eqpMetToLawvereQuantaleCat_map_apply {X Y : EQPMet.{u}} (f : X ⟶ Y) (x : X) :
    (eqpMetToLawvereQuantaleCat.map f).toFun x = f.toFun x := rfl

/-- Strict isomorphism law
`lawvereQuantaleCatToEQPMet ⋙ eqpMetToLawvereQuantaleCat = 𝟭 _`. -/
theorem lawvereQuantaleCatToEQPMet_comp_eqpMetToLawvereQuantaleCat :
    lawvereQuantaleCatToEQPMet.{u} ⋙ eqpMetToLawvereQuantaleCat.{u} =
      𝟭 (Quantale.QuantaleCat.{u} LawvereQuantale) := by
  refine Functor.hext ?_ ?_
  · intro X
    cases X
    rfl
  · intro X Y f
    cases X
    cases Y
    cases f
    rfl

/-- Strict isomorphism law
`eqpMetToLawvereQuantaleCat ⋙ lawvereQuantaleCatToEQPMet = 𝟭 EQPMet`. -/
theorem eqpMetToLawvereQuantaleCat_comp_lawvereQuantaleCatToEQPMet :
    eqpMetToLawvereQuantaleCat.{u} ⋙ lawvereQuantaleCatToEQPMet.{u} = 𝟭 EQPMet.{u} := by
  refine Functor.hext ?_ ?_
  · intro X
    cases X
    rfl
  · intro X Y f
    cases X
    cases Y
    cases f
    rfl

/-- Equivalence of categories between `QuantaleCat LawvereQuantale` and `EQPMet`. -/
noncomputable def lawvereQuantaleCatEquivEQPMet :
    Quantale.QuantaleCat.{u} LawvereQuantale ≌ EQPMet.{u} where
  functor := lawvereQuantaleCatToEQPMet
  inverse := eqpMetToLawvereQuantaleCat
  unitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨id, fun _ _ ↦ le_rfl⟩
        inv := ⟨id, fun _ _ ↦ le_rfl⟩
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨id, fun _ _ ↦ le_rfl⟩
        inv := ⟨id, fun _ _ ↦ le_rfl⟩
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Characterization of `Order.WellBelow` in `LawvereQuantale`: `r` is well below `a` if and only
if `ofDual a.val < ofDual r.val` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem wellBelow_lawvereQuantale_iff {r a : LawvereQuantale} :
    Order.WellBelow r a ↔ OrderDual.ofDual a.val < OrderDual.ofDual r.val := by
  have h1 : Order.WellBelow r a ↔
      Order.WellBelow (Quantale.AddQuantaleMul.orderIso r)
        (Quantale.AddQuantaleMul.orderIso a) :=
    (OrderIso.wellBelow_iff (Quantale.AddQuantaleMul.orderIso (Q := ℝ≥0∞ᵒᵈ))).symm
  rw [h1, Order.wellBelow_iff_lt]
  rfl

/-- For every extended quasi-pseudometric space `X : EQPMet`, Flagg's open-ball topology on the
associated `LawvereQuantale`-category `eqpMetToLawvereQuantaleCat.obj X` coincides with
`QuasiUniformity.extQuasiPseudometricTopology X.isExtQuasiPseudometric`. -/
theorem eqpMetToLawvereQuantaleCat_topology_eq (X : EQPMet.{u}) :
    (eqpMetToLawvereQuantaleCat.obj X).topology =
      QuasiUniformity.extQuasiPseudometricTopology X.isExtQuasiPseudometric := by
  ext U
  have hL := Quantale.QuantaleCat.isOpen_topology_iff (eqpMetToLawvereQuantaleCat.obj X) U
  have hR := QuasiUniformity.isOpen_extQuasiPseudometricTopology_iff X.isExtQuasiPseudometric
    (s := U)
  refine hL.trans (Iff.trans ?_ hR.symm)
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨r, hr, hsub⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · rw [wellBelow_lawvereQuantale_iff] at hr
    have hr_pos : (0 : ℝ≥0∞) < OrderDual.ofDual r.val := hr
    rcases eq_or_ne (OrderDual.ofDual r.val) ⊤ with htop | hne
    · refine ⟨1, zero_lt_one, fun y hy ↦ hsub ?_⟩
      change Order.WellBelow r ((eqpMetToLawvereQuantaleCat.obj X).hom x y)
      rw [wellBelow_lawvereQuantale_iff]
      change X.edist x y < OrderDual.ofDual r.val
      rw [htop]
      exact hy.trans_le le_top
    · refine ⟨(OrderDual.ofDual r.val).toReal, ENNReal.toReal_pos hr_pos.ne' hne,
        fun y hy ↦ hsub ?_⟩
      change Order.WellBelow r ((eqpMetToLawvereQuantaleCat.obj X).hom x y)
      rw [wellBelow_lawvereQuantale_iff]
      change X.edist x y < OrderDual.ofDual r.val
      have hy' : X.edist x y < ENNReal.ofReal (OrderDual.ofDual r.val).toReal := hy
      simpa only [ENNReal.ofReal_toReal hne] using hy'
  · refine ⟨⟨OrderDual.toDual (ENNReal.ofReal ε)⟩, ?_, fun y hy ↦ hsub ?_⟩
    · rw [wellBelow_lawvereQuantale_iff]
      exact ENNReal.ofReal_pos.mpr hε
    · change Order.WellBelow ⟨OrderDual.toDual (ENNReal.ofReal ε)⟩
        ((eqpMetToLawvereQuantaleCat.obj X).hom x y) at hy
      rw [wellBelow_lawvereQuantale_iff] at hy
      exact hy

end LawvereEQPMet

end Papers.arxiv_2604_27588
