module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Fujishige, Ryuhei Mizutani, "A Note
   on Ordinal Submodularity", arXiv:2602.16203 (v1), https://arxiv.org/abs/2602.16203. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SupClosed
public import Papers.arxiv_2602_16203.OrdinalSubmodular
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Powerset

/-!
# Minimizers of Ordinally Submodular Functions

This module formalizes Section 3 of Satoru Fujishige and Ryuhei Mizutani, *A Note on Ordinal
Submodularity* (`arXiv:2602.16203v1`), under standard Lean axioms, together with the general-lattice
and integer vector lattice (`E → ℤ`) extensions noted in Section 1.

It develops the local-to-global characterizations of minimizers for `(Q1)`-submodular,
`(Q2)`-submodular, quasisubmodular, ordinary submodular, and injective `(Q4)`-submodular
functions on general lattices attaining a global minimum, finite lattices, and finite Boolean
lattices `Finset E`, together with the sublattice structure of the global minimizer set
`\mathcal{D}_f` and non-vacuity and sharpness witnesses on `Finset (Fin 2)` and `Fin 2 → ℤ`.

## Main declarations

- `Papers.«arxiv-2602.16203».minimizerSet`,
  `Papers.«arxiv-2602.16203».minimizerSet_nonempty`,
  `Papers.«arxiv-2602.16203».minimizerSet_finset_nonempty`: global minimizer set `\mathcal{D}_f`
  and nonemptiness on finite nonempty orders and `Finset E`.
- `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_sup`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.exists_isMinOn_univ_mem_Ici_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.exists_isMinOn_univ_mem_Ici`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.exists_isMinOn_univ_mem_Icc_top`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.exists_isMinOn_univ_mem_Icc_univ`: constructive join
  witness and upper-interval global minimizer existence for `(Q1)`-submodular functions.
- `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_of_isMinOn_Icc_union`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_iff_isMinOn_Icc_union`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.isMinOn_univ_iff_isMinOn_finset_Icc_union`:
  local-to-global minimizer characterization for `(Q1)`-submodular functions on general and
  finite lattices, plus corollaries for `IsQuasisubmodular` and `TauCeti.IsSubmodular`.
- `Papers.«arxiv-2602.16203».IsQ1Submodular.supClosed_minimizerSet`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.infClosed_minimizerSet`,
  `Papers.«arxiv-2602.16203».IsQuasisubmodular.isSublattice_minimizerSet`,
  `Papers.«arxiv-2602.16203».IsQuasisubmodular.union_inter_mem_minimizerSet`: join/meet closure
  and sublattice structure of `\mathcal{D}_f`.
- `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_inf`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.exists_isMinOn_univ_mem_Iic_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.exists_isMinOn_univ_mem_Iic`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.exists_isMinOn_univ_mem_Icc_bot`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.exists_isMinOn_univ_mem_Icc_empty`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_of_isMinOn_Icc_union`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`: dual
  `(Q2)`-submodular minimizer theorems on general and finite lattices.
- `Papers.«arxiv-2602.16203».inducedLinearOrder`,
  `Papers.«arxiv-2602.16203».minimizerSet_subsingleton_of_injective`,
  `Papers.«arxiv-2602.16203».existsUnique_isMinOn_univ_of_injective`,
  `IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ4Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_injective_of_nonempty`,
  `Papers.«arxiv-2602.16203».IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici`,
  `Papers.«arxiv-2602.16203».IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Icc_union`,
  `Papers.«arxiv-2602.16203».IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union`:
  condition `(*)`, induced linear order, unique global minimizer, and local-to-global minimizer
  characterization for injective `(Q4)`-submodular functions.
- `Papers.«arxiv-2602.16203».strictQ4WitnessFinTwo_section32_witness`,
  `Papers.«arxiv-2602.16203».q3LocalNotGlobalFn`,
  `Papers.«arxiv-2602.16203».q4NonInjLocalNotGlobalFn`,
  `Papers.«arxiv-2602.16203».q1NotInfClosedFn_theorem32_witness`,
  `Papers.«arxiv-2602.16203».q2NotSupClosedFn_remark6_witness`,
  `Papers.«arxiv-2602.16203».intVecAbsSum`,
  `Papers.«arxiv-2602.16203».intVecAbsSum_section1_witness`: non-vacuity and sharpness witnesses
  on `Finset (Fin 2)` and the infinite integer vector lattice `Fin 2 → ℤ`.

## Source correspondence

From `note02-27a.tex` (`arXiv:2602.16203v1`, Sections 1 and 3):

- Section 1 (`\label{sec:1}`, lines 120–125) & Section 3 (`\label{sec:3}`, lines 270–274):
  order intervals `[X, Y]` modeled as `Set.Icc X Y`, global minimizer set `minimizerSet`,
  existence on finite lattices and `Finset E`, and infinite-lattice `Fin 2 → ℤ` witness
  (`intVecAbsSum`, `intVecAbsSum_section1_witness`).
- Section 3.1, Lemma 3.1 (`\label{lem:1a}`, lines 286–302): `IsQ1Submodular.isMinOn_univ_sup`,
  `IsQ1Submodular.exists_isMinOn_univ_mem_Ici_of_nonempty`,
  `IsQ1Submodular.exists_isMinOn_univ_mem_Ici`,
  `IsQ1Submodular.exists_isMinOn_univ_mem_Icc_top`, and
  `IsQ1Submodular.exists_isMinOn_univ_mem_Icc_univ`.
- Section 3.1, Theorem 3.2 (`\label{th:1}`, lines 309–321):
  `IsQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ1Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ1Submodular.isMinOn_univ_of_isMinOn_Icc_union`,
  `IsQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`, the equality `f X^* = f Z^*`, and
  `q1NotInfClosedFn_theorem32_witness`.
- Remark 4 (lines 323–335): specialization to `IsQuasisubmodular` (Murota–Shioura 2003,
  Corollary 6.3) and `TauCeti.IsSubmodular` (Fujishige 2005, Theorem 7.2).
- Remark 5 (lines 337–348): `IsQ1Submodular.supClosed_minimizerSet`,
  `IsQ2Submodular.infClosed_minimizerSet`, `IsQuasisubmodular.isSublattice_minimizerSet`, and
  `IsQuasisubmodular.union_inter_mem_minimizerSet`.
- Remark 6 (lines 350–356): dual `(Q2)`-submodular minimizer theorems
  (`IsQ2Submodular.isMinOn_univ_inf`,
  `IsQ2Submodular.exists_isMinOn_univ_mem_Iic_of_nonempty`,
  `IsQ2Submodular.exists_isMinOn_univ_mem_Iic`,
  `IsQ2Submodular.exists_isMinOn_univ_mem_Icc_bot`,
  `IsQ2Submodular.exists_isMinOn_univ_mem_Icc_empty`,
  `IsQ2Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ2Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ2Submodular.isMinOn_univ_of_isMinOn_Icc_union`,
  `IsQ2Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`, and
  `q2NotSupClosedFn_remark6_witness`).
- Section 3.2, Condition `(*)` and Theorem 3.3 (`\label{th:2}`, lines 361–405):
  `inducedLinearOrder`, `existsUnique_isMinOn_univ_of_injective`,
  `IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici_of_nonempty`,
  `IsQ4Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_injective_of_nonempty`,
  `IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Icc_union`,
  `IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union`,
  `IsQ4Submodular.eq_of_injective_of_isMinOn_finset_Icc_union`, and
  `strictQ4WitnessFinTwo_section32_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16203

section MinimizerSet

variable {E L P : Type*}

private lemma Icc_bot_eq_Iic [Preorder L] [OrderBot L] (x : L) :
    Set.Icc (⊥ : L) x = Set.Iic x :=
  Set.Icc_bot

private lemma Icc_top_eq_Ici [Preorder L] [OrderTop L] (x : L) :
    Set.Icc x (⊤ : L) = Set.Ici x :=
  Set.Icc_top

private lemma Icc_empty_eq_Iic (X : Finset E) :
    Set.Icc (∅ : Finset E) X = Set.Iic X :=
  Set.Icc_bot

private lemma Icc_univ_eq_Ici [Fintype E] (X : Finset E) :
    Set.Icc X (Finset.univ : Finset E) = Set.Ici X :=
  Set.Icc_top

/-- The set of global minimizers of `f : L → P`, corresponding to `\mathcal{D}_f` in the
minimization of ordinal submodular functions. -/
def minimizerSet {L P : Type*} [Preorder P] (f : L → P) : Set L :=
  {x : L | IsMinOn f Set.univ x}

/-- Definitional equality for `minimizerSet`. -/
lemma minimizerSet_def [Preorder P] (f : L → P) :
    minimizerSet f = {x : L | IsMinOn f Set.univ x} :=
  rfl

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
lemma mem_minimizerSet_iff [Preorder P] {f : L → P} {x : L} :
    x ∈ minimizerSet f ↔ IsMinOn f Set.univ x :=
  Iff.rfl

/-- Pointwise characterization of membership in `minimizerSet`. -/
lemma mem_minimizerSet_iff_forall [Preorder P] {f : L → P} {x : L} :
    x ∈ minimizerSet f ↔ ∀ y : L, f x ≤ f y :=
  isMinOn_univ_iff

/-- Every function from a nonempty finite type into a linear order attains a global minimum. -/
theorem minimizerSet_nonempty [Nonempty L] [Finite L] [LinearOrder P] (f : L → P) :
    (minimizerSet f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
  exact ⟨x₀, isMinOn_univ_iff.mpr hx₀⟩

/-- Every set function `Finset E → P` on a finite ground set `E` into a linear order `P` attains a
global minimum. -/
theorem minimizerSet_finset_nonempty [Finite E] [LinearOrder P] (f : Finset E → P) :
    (minimizerSet f).Nonempty := by
  have : Fintype E := Fintype.ofFinite E
  exact minimizerSet_nonempty f

end MinimizerSet

section Q1Minimizers

variable {E L P : Type*}

/-- Constructive join witness for `(Q1)`-submodular functions: if `x` minimizes `f` on `Set.Iic x`
and `z` is a global minimizer of `f`, then `z ⊔ x` is also a global minimizer of `f`. -/
theorem IsQ1Submodular.isMinOn_univ_sup [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQ1Submodular f) {x z : L} (hx : IsMinOn f (Set.Iic x) x)
    (hz : IsMinOn f Set.univ z) : IsMinOn f Set.univ (z ⊔ x) := by
  have hle : f x ≤ f (x ⊓ z) := hx (inf_le_left : x ⊓ z ≤ x)
  have hsup : f (z ⊔ x) ≤ f z := by
    simpa only [sup_comm] using hf.apply hle
  intro y _
  exact hsup.trans (hz (Set.mem_univ y))

/-- Order-bounded interval variant of the `(Q1)` constructive join witness using `Set.Icc ⊥ x`. -/
theorem IsQ1Submodular.isMinOn_univ_sup_of_Icc_bot [Lattice L] [OrderBot L] [Preorder P]
    {f : L → P} (hf : IsQ1Submodular f) {x z : L} (hx : IsMinOn f (Set.Icc ⊥ x) x)
    (hz : IsMinOn f Set.univ z) : IsMinOn f Set.univ (z ⊔ x) := by
  rw [Icc_bot_eq_Iic] at hx
  exact hf.isMinOn_univ_sup hx hz

/-- Finite-set constructive join witness for `(Q1)`-submodular functions: if `X` minimizes `f` on
`Set.Icc ∅ X` and `Z` is a global minimizer of `f`, then `Z ∪ X` is a global minimizer. -/
theorem IsQ1Submodular.isMinOn_univ_sup_of_Icc_empty [DecidableEq E] [Preorder P]
    {f : Finset E → P} (hf : IsQ1Submodular f) {X Z : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ X) X) (hZ : IsMinOn f Set.univ Z) :
    IsMinOn f Set.univ (Z ∪ X) := by
  rw [Icc_empty_eq_Iic] at hX
  exact hf.isMinOn_univ_sup hX hZ

/-- On a general lattice, if `f` attains a global minimum (`(minimizerSet f).Nonempty`) and `x`
minimizes a `(Q1)`-submodular function `f` on `Set.Iic x`, then there exists a global minimizer
`zStar ∈ Set.Ici x`. -/
theorem IsQ1Submodular.exists_isMinOn_univ_mem_Ici_of_nonempty [Lattice L] [Preorder P]
    {f : L → P} (hf : IsQ1Submodular f) (hmin : (minimizerSet f).Nonempty) {x : L}
    (hx : IsMinOn f (Set.Iic x) x) :
    ∃ zStar ∈ Set.Ici x, IsMinOn f Set.univ zStar := by
  obtain ⟨z, hz⟩ := hmin
  exact ⟨z ⊔ x, le_sup_right, hf.isMinOn_univ_sup hx hz⟩

/-- On a finite nonempty lattice, if `x` minimizes a `(Q1)`-submodular function `f` on `Set.Iic x`,
then there exists a global minimizer `zStar ∈ Set.Ici x`. -/
theorem IsQ1Submodular.exists_isMinOn_univ_mem_Ici [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) {x : L}
    (hx : IsMinOn f (Set.Iic x) x) :
    ∃ zStar ∈ Set.Ici x, IsMinOn f Set.univ zStar :=
  hf.exists_isMinOn_univ_mem_Ici_of_nonempty (minimizerSet_nonempty f) hx

/-- On a finite bounded lattice, if `x` minimizes a `(Q1)`-submodular function `f` on
`Set.Icc ⊥ x`, then there exists a global minimizer `zStar ∈ Set.Icc x ⊤`. -/
theorem IsQ1Submodular.exists_isMinOn_univ_mem_Icc_top [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) {x : L}
    (hx : IsMinOn f (Set.Icc ⊥ x) x) :
    ∃ zStar ∈ Set.Icc x ⊤, IsMinOn f Set.univ zStar := by
  rw [Icc_bot_eq_Iic] at hx
  obtain ⟨zStar, hzMem, hzMin⟩ := hf.exists_isMinOn_univ_mem_Ici hx
  exact ⟨zStar, (Icc_top_eq_Ici x).symm ▸ hzMem, hzMin⟩

/-- For a `(Q1)`-submodular set function `f : Finset E → P` on a finite ground set `E`, if `X`
minimizes `f` over `Set.Icc ∅ X`, then there exists a global minimizer `ZStar ∈ Set.Icc X univ`. -/
theorem IsQ1Submodular.exists_isMinOn_univ_mem_Icc_univ [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ1Submodular f) {X : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ X) X) :
    ∃ ZStar ∈ Set.Icc X Finset.univ, IsMinOn f Set.univ ZStar := by
  rw [Icc_empty_eq_Iic] at hX
  obtain ⟨ZStar, hZMem, hZMin⟩ := hf.exists_isMinOn_univ_mem_Ici hX
  exact ⟨ZStar, (Icc_univ_eq_Ici X).symm ▸ hZMem, hZMin⟩

/-- Local-to-global minimizer sufficiency for `(Q1)`-submodular functions on a general lattice
over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty [Lattice L] [Preorder P]
    {f : L → P} (hf : IsQ1Submodular f) (hmin : (minimizerSet f).Nonempty) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar := by
  obtain ⟨zStar, hzMem, hzMin⟩ :=
    hf.exists_isMinOn_univ_mem_Ici_of_nonempty hmin (hx.of_subset Set.subset_union_left)
  have hle : f xStar ≤ f zStar := hx (Set.mem_union_right _ hzMem)
  intro y _
  exact hle.trans (hzMin (Set.mem_univ y))

/-- Local-to-global minimizer equivalence for `(Q1)`-submodular functions on a general lattice
over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ1Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty [Lattice L] [Preorder P]
    {f : L → P} (hf : IsQ1Submodular f) (hmin : (minimizerSet f).Nonempty) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _),
    hf.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty hmin⟩

/-- Local-to-global minimizer sufficiency for `(Q1)`-submodular functions on a finite nonempty
lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar :=
  hf.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty (minimizerSet_nonempty f) hx

/-- Local-to-global minimizer equivalence for `(Q1)`-submodular functions on a finite nonempty
lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ1Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  hf.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty (minimizerSet_nonempty f) xStar

/-- Local-to-global minimizer sufficiency for `(Q1)`-submodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ1Submodular.isMinOn_univ_of_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) {xStar : L}
    (hx : IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar) :
    IsMinOn f Set.univ xStar := by
  rw [Icc_bot_eq_Iic, Icc_top_eq_Ici] at hx
  exact hf.isMinOn_univ_of_isMinOn_Iic_union_Ici hx

/-- Local-to-global minimizer equivalence for `(Q1)`-submodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ1Submodular.isMinOn_univ_iff_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _), hf.isMinOn_univ_of_isMinOn_Icc_union⟩

/-- Local-to-global minimizer sufficiency for `(Q1)`-submodular set functions `Finset E → P` over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ1Submodular f) {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    IsMinOn f Set.univ XStar := by
  rw [Icc_empty_eq_Iic, Icc_univ_eq_Ici] at hX
  exact hf.isMinOn_univ_of_isMinOn_Iic_union_Ici hX

/-- Local-to-global minimizer equivalence for `(Q1)`-submodular set functions `Finset E → P` over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ1Submodular.isMinOn_univ_iff_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ1Submodular f) (XStar : Finset E) :
    IsMinOn f Set.univ XStar ↔
      IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _), hf.isMinOn_univ_of_isMinOn_finset_Icc_union⟩

/-- Existence of an upper-interval global minimizer `ZStar ∈ Set.Icc XStar Finset.univ` achieving
`f XStar = f ZStar` when `XStar` minimizes a `(Q1)`-submodular function over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ1Submodular.exists_eq_isMinOn_univ_of_isMinOn_finset_Icc_union [Fintype E]
    [DecidableEq E] [LinearOrder P] {f : Finset E → P} (hf : IsQ1Submodular f)
    {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    ∃ ZStar ∈ Set.Icc XStar Finset.univ, IsMinOn f Set.univ ZStar ∧ f XStar = f ZStar := by
  obtain ⟨ZStar, hZMem, hZMin⟩ :=
    hf.exists_isMinOn_univ_mem_Icc_univ (hX.of_subset Set.subset_union_left)
  exact ⟨ZStar, hZMem, hZMin,
    le_antisymm (hX (Set.mem_union_right _ hZMem)) (hZMin (Set.mem_univ XStar))⟩

/-- Any global minimizer `ZStar` has the same value as a local minimizer `XStar` of a
`(Q1)`-submodular set function over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ1Submodular.eq_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E] [LinearOrder P]
    {f : Finset E → P} (hf : IsQ1Submodular f) {XStar ZStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar)
    (hZ : IsMinOn f Set.univ ZStar) : f XStar = f ZStar :=
  le_antisymm ((hf.isMinOn_univ_of_isMinOn_finset_Icc_union hX) (Set.mem_univ ZStar))
    (hZ (Set.mem_univ XStar))

end Q1Minimizers

section Remarks456

variable {E L P : Type*}

/-! ### Corollaries for quasisubmodular and ordinary submodular functions -/

/-- Local-to-global minimizer sufficiency for quasisubmodular functions on a finite nonempty
lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQuasisubmodular.isMinOn_univ_of_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L]
    [Finite L] [LinearOrder P] {f : L → P} (hf : IsQuasisubmodular f) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar :=
  hf.isQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici hx

/-- Local-to-global minimizer equivalence for quasisubmodular functions on a finite nonempty
lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQuasisubmodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L]
    [Finite L] [LinearOrder P] {f : L → P} (hf : IsQuasisubmodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  hf.isQ1Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici xStar

/-- Local-to-global minimizer sufficiency for quasisubmodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQuasisubmodular.isMinOn_univ_of_isMinOn_Icc_union [Lattice L] [BoundedOrder L]
    [Finite L] [LinearOrder P] {f : L → P} (hf : IsQuasisubmodular f) {xStar : L}
    (hx : IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar) :
    IsMinOn f Set.univ xStar :=
  hf.isQ1Submodular.isMinOn_univ_of_isMinOn_Icc_union hx

/-- Local-to-global minimizer equivalence for quasisubmodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQuasisubmodular.isMinOn_univ_iff_isMinOn_Icc_union [Lattice L] [BoundedOrder L]
    [Finite L] [LinearOrder P] {f : L → P} (hf : IsQuasisubmodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar :=
  hf.isQ1Submodular.isMinOn_univ_iff_isMinOn_Icc_union xStar

/-- Local-to-global minimizer sufficiency for quasisubmodular set functions `Finset E → P` over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ` (Murota–Shioura 2003, Corollary 6.3). -/
theorem IsQuasisubmodular.isMinOn_univ_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQuasisubmodular f) {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    IsMinOn f Set.univ XStar :=
  hf.isQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union hX

/-- Local-to-global minimizer equivalence for quasisubmodular set functions `Finset E → P` over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQuasisubmodular.isMinOn_univ_iff_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQuasisubmodular f) (XStar : Finset E) :
    IsMinOn f Set.univ XStar ↔
      IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar :=
  hf.isQ1Submodular.isMinOn_univ_iff_isMinOn_finset_Icc_union XStar

/-- Local-to-global minimizer sufficiency for ordinary submodular functions (`TauCeti.IsSubmodular`)
on a finite bounded lattice into a linearly ordered cancellative commutative monoid. -/
theorem isMinOn_univ_of_isSubmodular_of_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [AddCommMonoid P] [LinearOrder P] [IsOrderedCancelAddMonoid P] {f : L → P}
    (hf : TauCeti.IsSubmodular f) {xStar : L}
    (hx : IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar) :
    IsMinOn f Set.univ xStar :=
  (IsQuasisubmodular.of_isSubmodular hf).isMinOn_univ_of_isMinOn_Icc_union hx

/-- Local-to-global minimizer equivalence for ordinary submodular functions
(`TauCeti.IsSubmodular`) on a finite bounded lattice. -/
theorem isMinOn_univ_iff_isSubmodular_of_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [AddCommMonoid P] [LinearOrder P] [IsOrderedCancelAddMonoid P] {f : L → P}
    (hf : TauCeti.IsSubmodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar :=
  (IsQuasisubmodular.of_isSubmodular hf).isMinOn_univ_iff_isMinOn_Icc_union xStar

/-- Local-to-global minimizer sufficiency for ordinary submodular set functions `Finset E → P`
(Fujishige 2005, Theorem 7.2). -/
theorem isMinOn_univ_of_isSubmodular_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [AddCommMonoid P] [LinearOrder P] [IsOrderedCancelAddMonoid P] {f : Finset E → P}
    (hf : TauCeti.IsSubmodular f) {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    IsMinOn f Set.univ XStar :=
  (IsQuasisubmodular.of_isSubmodular hf).isMinOn_univ_of_isMinOn_finset_Icc_union hX

/-- Local-to-global minimizer equivalence for ordinary submodular set functions `Finset E → P`. -/
theorem isMinOn_univ_iff_isSubmodular_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [AddCommMonoid P] [LinearOrder P] [IsOrderedCancelAddMonoid P] {f : Finset E → P}
    (hf : TauCeti.IsSubmodular f) (XStar : Finset E) :
    IsMinOn f Set.univ XStar ↔
      IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar :=
  (IsQuasisubmodular.of_isSubmodular hf).isMinOn_univ_iff_isMinOn_finset_Icc_union XStar

/-! ### Sublattice structure of the global minimizer set `\mathcal{D}_f` -/

/-- The global minimizer set `minimizerSet f` of a `(Q1)`-submodular function is closed under
joins (`SupClosed`). -/
theorem IsQ1Submodular.supClosed_minimizerSet [Lattice L] [Preorder P] {f : L → P}
    (hf : IsQ1Submodular f) : SupClosed (minimizerSet f) := by
  intro x hx y hy
  have hle : f x ≤ f (x ⊓ y) := hx (Set.mem_univ (x ⊓ y))
  have hsup : f (x ⊔ y) ≤ f y := hf.apply hle
  intro z _
  exact hsup.trans (hy (Set.mem_univ z))

/-- The global minimizer set `minimizerSet f` of a `(Q2)`-submodular function valued in a linear
order is closed under meets (`InfClosed`). -/
theorem IsQ2Submodular.infClosed_minimizerSet [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQ2Submodular f) : InfClosed (minimizerSet f) := by
  intro x hx y hy z _
  have hinf : f (x ⊓ y) ≤ f x := by
    by_contra hnot
    have hlt : f x < f (x ⊓ y) := lt_of_not_ge hnot
    have hsup : f (x ⊔ y) < f y := hf.apply hlt
    exact not_le_of_gt hsup (hy (Set.mem_univ (x ⊔ y)))
  exact hinf.trans (hx (Set.mem_univ z))

/-- The global minimizer set `minimizerSet f` of a quasisubmodular function valued in a linear
order is a sublattice (`IsSublattice`). -/
theorem IsQuasisubmodular.isSublattice_minimizerSet [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsSublattice (minimizerSet f) :=
  ⟨hf.isQ1Submodular.supClosed_minimizerSet, hf.isQ2Submodular.infClosed_minimizerSet⟩

/-- The global minimizer set `minimizerSet f` of an ordinary submodular function valued in a
linearly ordered cancellative commutative monoid is a sublattice (`IsSublattice`). -/
theorem isSublattice_minimizerSet_of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsSublattice (minimizerSet f) :=
  (IsQuasisubmodular.of_isSubmodular hf).isSublattice_minimizerSet

/-- Explicit union and intersection closure of `minimizerSet f` for quasisubmodular set functions
`Finset E → P`. -/
theorem IsQuasisubmodular.union_inter_mem_minimizerSet [DecidableEq E] [LinearOrder P]
    {f : Finset E → P} (hf : IsQuasisubmodular f) {X Y : Finset E}
    (hX : X ∈ minimizerSet f) (hY : Y ∈ minimizerSet f) :
    X ∪ Y ∈ minimizerSet f ∧ X ∩ Y ∈ minimizerSet f :=
  ⟨hf.isSublattice_minimizerSet.supClosed hX hY,
    hf.isSublattice_minimizerSet.infClosed hX hY⟩

/-! ### Dual `(Q2)`-submodular minimizer characterizations -/

/-- Constructive meet witness for `(Q2)`-submodular functions: if `x` minimizes `f` on `Set.Ici x`
and `z` is a global minimizer of `f`, then `z ⊓ x` is also a global minimizer of `f`. -/
theorem IsQ2Submodular.isMinOn_univ_inf [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQ2Submodular f) {x z : L} (hx : IsMinOn f (Set.Ici x) x)
    (hz : IsMinOn f Set.univ z) : IsMinOn f Set.univ (z ⊓ x) := by
  have hle : f (z ⊓ x) ≤ f z := by
    by_contra hnot
    have hlt : f z < f (z ⊓ x) := lt_of_not_ge hnot
    have hsup : f (z ⊔ x) < f x := hf.apply hlt
    exact not_le_of_gt hsup (hx (le_sup_right : x ≤ z ⊔ x))
  intro y _
  exact hle.trans (hz (Set.mem_univ y))

/-- Order-bounded interval variant of the `(Q2)` constructive meet witness using `Set.Icc x ⊤`. -/
theorem IsQ2Submodular.isMinOn_univ_inf_of_Icc_top [Lattice L] [OrderTop L] [LinearOrder P]
    {f : L → P} (hf : IsQ2Submodular f) {x z : L} (hx : IsMinOn f (Set.Icc x ⊤) x)
    (hz : IsMinOn f Set.univ z) : IsMinOn f Set.univ (z ⊓ x) := by
  rw [Icc_top_eq_Ici] at hx
  exact hf.isMinOn_univ_inf hx hz

/-- Finite-set constructive meet witness for `(Q2)`-submodular functions: if `X` minimizes `f` on
`Set.Icc X Finset.univ` and `Z` is a global minimizer of `f`, then `Z ∩ X` is a global
minimizer. -/
theorem IsQ2Submodular.isMinOn_univ_inf_of_Icc_univ [Fintype E] [DecidableEq E] [LinearOrder P]
    {f : Finset E → P} (hf : IsQ2Submodular f) {X Z : Finset E}
    (hX : IsMinOn f (Set.Icc X Finset.univ) X) (hZ : IsMinOn f Set.univ Z) :
    IsMinOn f Set.univ (Z ∩ X) := by
  rw [Icc_univ_eq_Ici] at hX
  exact hf.isMinOn_univ_inf hX hZ

/-- Dual lower-interval global minimizer existence on a general lattice for `(Q2)`-submodular
functions: if `f` attains a global minimum (`(minimizerSet f).Nonempty`) and `x` minimizes `f`
on `Set.Ici x`, then there exists a global minimizer `zStar ∈ Set.Iic x`. -/
theorem IsQ2Submodular.exists_isMinOn_univ_mem_Iic_of_nonempty [Lattice L] [LinearOrder P]
    {f : L → P} (hf : IsQ2Submodular f) (hmin : (minimizerSet f).Nonempty) {x : L}
    (hx : IsMinOn f (Set.Ici x) x) :
    ∃ zStar ∈ Set.Iic x, IsMinOn f Set.univ zStar := by
  obtain ⟨z, hz⟩ := hmin
  exact ⟨z ⊓ x, inf_le_right, hf.isMinOn_univ_inf hx hz⟩

/-- Dual lower-interval global minimizer existence on a finite nonempty lattice for
`(Q2)`-submodular functions: minimizing `f` on `Set.Ici x` yields a global minimizer in
`Set.Iic x`. -/
theorem IsQ2Submodular.exists_isMinOn_univ_mem_Iic [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) {x : L}
    (hx : IsMinOn f (Set.Ici x) x) :
    ∃ zStar ∈ Set.Iic x, IsMinOn f Set.univ zStar :=
  hf.exists_isMinOn_univ_mem_Iic_of_nonempty (minimizerSet_nonempty f) hx

/-- Dual lower-interval global minimizer existence on a finite bounded lattice for
`(Q2)`-submodular functions: minimizing `f` on `Set.Icc x ⊤` yields a global minimizer in
`Set.Icc ⊥ x`. -/
theorem IsQ2Submodular.exists_isMinOn_univ_mem_Icc_bot [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) {x : L}
    (hx : IsMinOn f (Set.Icc x ⊤) x) :
    ∃ zStar ∈ Set.Icc ⊥ x, IsMinOn f Set.univ zStar := by
  rw [Icc_top_eq_Ici] at hx
  obtain ⟨zStar, hzMem, hzMin⟩ := hf.exists_isMinOn_univ_mem_Iic hx
  exact ⟨zStar, (Icc_bot_eq_Iic x).symm ▸ hzMem, hzMin⟩

/-- For a `(Q2)`-submodular set function `f : Finset E → P` on a finite ground set `E`, if `X`
minimizes `f` over `Set.Icc X Finset.univ`, then there exists a global minimizer
`ZStar ∈ Set.Icc ∅ X`. -/
theorem IsQ2Submodular.exists_isMinOn_univ_mem_Icc_empty [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ2Submodular f) {X : Finset E}
    (hX : IsMinOn f (Set.Icc X Finset.univ) X) :
    ∃ ZStar ∈ Set.Icc ∅ X, IsMinOn f Set.univ ZStar := by
  rw [Icc_univ_eq_Ici] at hX
  obtain ⟨ZStar, hZMem, hZMin⟩ := hf.exists_isMinOn_univ_mem_Iic hX
  exact ⟨ZStar, (Icc_empty_eq_Iic X).symm ▸ hZMem, hZMin⟩

/-- Dual local-to-global minimizer sufficiency for `(Q2)`-submodular functions on a general lattice
over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ2Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty [Lattice L] [LinearOrder P]
    {f : L → P} (hf : IsQ2Submodular f) (hmin : (minimizerSet f).Nonempty) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar := by
  obtain ⟨zStar, hzMem, hzMin⟩ :=
    hf.exists_isMinOn_univ_mem_Iic_of_nonempty hmin (hx.of_subset Set.subset_union_right)
  have hle : f xStar ≤ f zStar := hx (Set.mem_union_left _ hzMem)
  intro y _
  exact hle.trans (hzMin (Set.mem_univ y))

/-- Dual local-to-global minimizer equivalence for `(Q2)`-submodular functions on a general lattice
over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ2Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty [Lattice L]
    [LinearOrder P]
    {f : L → P} (hf : IsQ2Submodular f) (hmin : (minimizerSet f).Nonempty) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _),
    hf.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty hmin⟩

/-- Dual local-to-global minimizer sufficiency for `(Q2)`-submodular functions on a finite nonempty
lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ2Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar :=
  hf.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty (minimizerSet_nonempty f) hx

/-- Dual local-to-global minimizer equivalence for `(Q2)`-submodular functions on a finite
nonempty lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ2Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici [Lattice L] [Nonempty L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  hf.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_nonempty (minimizerSet_nonempty f) xStar

/-- Dual local-to-global minimizer sufficiency for `(Q2)`-submodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ2Submodular.isMinOn_univ_of_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) {xStar : L}
    (hx : IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar) :
    IsMinOn f Set.univ xStar := by
  rw [Icc_bot_eq_Iic, Icc_top_eq_Ici] at hx
  exact hf.isMinOn_univ_of_isMinOn_Iic_union_Ici hx

/-- Dual local-to-global minimizer equivalence for `(Q2)`-submodular functions on a finite bounded
lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ2Submodular.isMinOn_univ_iff_isMinOn_Icc_union [Lattice L] [BoundedOrder L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ2Submodular f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _), hf.isMinOn_univ_of_isMinOn_Icc_union⟩

/-- Dual local-to-global minimizer sufficiency for `(Q2)`-submodular set functions `Finset E → P`
over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ2Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ2Submodular f) {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    IsMinOn f Set.univ XStar := by
  rw [Icc_empty_eq_Iic, Icc_univ_eq_Ici] at hX
  exact hf.isMinOn_univ_of_isMinOn_Iic_union_Ici hX

/-- Dual local-to-global minimizer equivalence for `(Q2)`-submodular set functions `Finset E → P`
over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ2Submodular.isMinOn_univ_iff_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ2Submodular f) (XStar : Finset E) :
    IsMinOn f Set.univ XStar ↔
      IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _), hf.isMinOn_univ_of_isMinOn_finset_Icc_union⟩

/-- Existence of a lower-interval global minimizer `ZStar ∈ Set.Icc ∅ XStar` achieving
`f XStar = f ZStar` when `XStar` minimizes a `(Q2)`-submodular function over
`Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ2Submodular.exists_eq_isMinOn_univ_of_isMinOn_finset_Icc_union [Fintype E]
    [DecidableEq E] [LinearOrder P] {f : Finset E → P} (hf : IsQ2Submodular f)
    {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    ∃ ZStar ∈ Set.Icc ∅ XStar, IsMinOn f Set.univ ZStar ∧ f XStar = f ZStar := by
  obtain ⟨ZStar, hZMem, hZMin⟩ :=
    hf.exists_isMinOn_univ_mem_Icc_empty (hX.of_subset Set.subset_union_right)
  exact ⟨ZStar, hZMem, hZMin,
    le_antisymm (hX (Set.mem_union_left _ hZMem)) (hZMin (Set.mem_univ XStar))⟩

/-- Any global minimizer `ZStar` has the same value as a local minimizer `XStar` of a
`(Q2)`-submodular set function over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ2Submodular.eq_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E] [LinearOrder P]
    {f : Finset E → P} (hf : IsQ2Submodular f) {XStar ZStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar)
    (hZ : IsMinOn f Set.univ ZStar) : f XStar = f ZStar :=
  le_antisymm ((hf.isMinOn_univ_of_isMinOn_finset_Icc_union hX) (Set.mem_univ ZStar))
    (hZ (Set.mem_univ XStar))

end Remarks456

section Q4Minimizers

variable {E L P : Type*}

/-- The linear order induced on `L` (in particular on `Finset E`) by an injective map
`f : L → P` into a linear order `P`, corresponding to condition `(*)`. -/
@[instance_reducible]
def inducedLinearOrder {L P : Type*} [LinearOrder P] (f : L → P)
    (hf : Function.Injective f) : LinearOrder L :=
  LinearOrder.lift' f hf

/-- The inequality relation of `inducedLinearOrder f hf` agrees with `f x ≤ f y`. -/
lemma inducedLinearOrder_le_iff [LinearOrder P] {f : L → P} (hf : Function.Injective f)
    (x y : L) : (inducedLinearOrder f hf).le x y ↔ f x ≤ f y :=
  Iff.rfl

/-- The strict inequality relation of `inducedLinearOrder f hf` agrees with `f x < f y`. -/
lemma inducedLinearOrder_lt_iff [LinearOrder P] {f : L → P} (hf : Function.Injective f)
    (x y : L) : (inducedLinearOrder f hf).lt x y ↔ f x < f y :=
  Iff.rfl

/-- An injective function into a partial order has at most one global minimizer. -/
theorem minimizerSet_subsingleton_of_injective [PartialOrder P] {f : L → P}
    (hf : Function.Injective f) : (minimizerSet f).Subsingleton := by
  intro x hx y hy
  exact hf (le_antisymm (hx (Set.mem_univ y)) (hy (Set.mem_univ x)))

/-- An injective function from a nonempty finite type into a linear order has a unique global
minimizer. -/
theorem existsUnique_isMinOn_univ_of_injective [Nonempty L] [Finite L] [LinearOrder P]
    {f : L → P} (hf : Function.Injective f) :
    ∃! zStar : L, IsMinOn f Set.univ zStar := by
  obtain ⟨zStar, hzStar⟩ := minimizerSet_nonempty f
  exact ⟨zStar, hzStar, fun y hy ↦ minimizerSet_subsingleton_of_injective hf hy hzStar⟩

/-- An injective set function `Finset E → P` on a finite ground set `E` into a linear order `P`
has a unique global minimizer. -/
theorem existsUnique_isMinOn_univ_finset_of_injective [Finite E] [LinearOrder P]
    {f : Finset E → P} (hf : Function.Injective f) :
    ∃! ZStar : Finset E, IsMinOn f Set.univ ZStar := by
  have : Fintype E := Fintype.ofFinite E
  exact existsUnique_isMinOn_univ_of_injective hf

/-- Constructive equality between a local minimizer `xStar` over `Set.Iic xStar ∪ Set.Ici xStar`
and any global minimizer `zStar` for an injective `(Q4)`-submodular function on an arbitrary
lattice. -/
theorem IsQ4Submodular.eq_of_injective_of_isMinOn_Iic_union_Ici_of_isMinOn_univ [Lattice L]
    [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f) (hf_inj : Function.Injective f)
    {xStar zStar : L} (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar)
    (hz : IsMinOn f Set.univ zStar) : zStar = xStar := by
  have hzx : f zStar ≤ f xStar := hz (Set.mem_univ xStar)
  have hmax : max (f xStar) (f zStar) = f xStar := max_eq_left hzx
  have hsup : f xStar ≤ f (xStar ⊔ zStar) :=
    hx (Set.mem_union_right _ (le_sup_left : xStar ≤ xStar ⊔ zStar))
  have hinf : f xStar ≤ f (xStar ⊓ zStar) :=
    hx (Set.mem_union_left _ (inf_le_left : xStar ⊓ zStar ≤ xStar))
  have hmin_ge : f xStar ≤ min (f (xStar ⊔ zStar)) (f (xStar ⊓ zStar)) := le_min hsup hinf
  have hmin_le : min (f (xStar ⊔ zStar)) (f (xStar ⊓ zStar)) ≤ f xStar := by
    simpa only [hmax] using hf.apply xStar zStar
  have hmin_eq : min (f (xStar ⊔ zStar)) (f (xStar ⊓ zStar)) = f xStar :=
    le_antisymm hmin_le hmin_ge
  have hzMem : zStar ∈ Set.Iic xStar ∪ Set.Ici xStar := by
    rcases min_choice (f (xStar ⊔ zStar)) (f (xStar ⊓ zStar)) with hsup_eq | hinf_eq
    · have hEq : xStar ⊔ zStar = xStar := hf_inj (hsup_eq.symm.trans hmin_eq)
      exact Set.mem_union_left _ (sup_eq_left.mp hEq)
    · have hEq : xStar ⊓ zStar = xStar := hf_inj (hinf_eq.symm.trans hmin_eq)
      exact Set.mem_union_right _ (inf_eq_left.mp hEq)
  exact hf_inj (le_antisymm hzx (hx hzMem))

/-- Local-to-global minimizer sufficiency for injective `(Q4)`-submodular functions on a general
lattice over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici_of_nonempty [Lattice L]
    [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f) (hf_inj : Function.Injective f)
    (hmin : (minimizerSet f).Nonempty) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar := by
  obtain ⟨zStar, hzMin⟩ := hmin
  have hEq : zStar = xStar :=
    hf.eq_of_injective_of_isMinOn_Iic_union_Ici_of_isMinOn_univ hf_inj hx hzMin
  rwa [← hEq]

/-- Local-to-global minimizer equivalence for injective `(Q4)`-submodular functions on a general
lattice over `Set.Iic xStar ∪ Set.Ici xStar` whenever `f` attains a global minimum. -/
theorem IsQ4Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_injective_of_nonempty [Lattice L]
    [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f) (hf_inj : Function.Injective f)
    (hmin : (minimizerSet f).Nonempty) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _),
    hf.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici_of_nonempty hf_inj hmin⟩

/-- Local-to-global minimizer sufficiency for injective `(Q4)`-submodular functions on a finite
nonempty lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici [Lattice L]
    [Nonempty L] [Finite L] [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) {xStar : L}
    (hx : IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar) :
    IsMinOn f Set.univ xStar :=
  hf.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici_of_nonempty hf_inj
    (minimizerSet_nonempty f) hx

/-- Local-to-global minimizer equivalence for injective `(Q4)`-submodular functions on a finite
nonempty lattice over `Set.Iic xStar ∪ Set.Ici xStar`. -/
theorem IsQ4Submodular.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_injective [Lattice L]
    [Nonempty L] [Finite L] [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Iic xStar ∪ Set.Ici xStar) xStar :=
  hf.isMinOn_univ_iff_isMinOn_Iic_union_Ici_of_injective_of_nonempty hf_inj
    (minimizerSet_nonempty f) xStar

/-- Local-to-global minimizer sufficiency for injective `(Q4)`-submodular functions on a finite
bounded lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_Icc_union [Lattice L]
    [BoundedOrder L] [Finite L] [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) {xStar : L}
    (hx : IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar) :
    IsMinOn f Set.univ xStar := by
  rw [Icc_bot_eq_Iic, Icc_top_eq_Ici] at hx
  exact hf.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici hf_inj hx

/-- Local-to-global minimizer equivalence for injective `(Q4)`-submodular functions on a finite
bounded lattice over `Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤`. -/
theorem IsQ4Submodular.isMinOn_univ_iff_isMinOn_Icc_union_of_injective [Lattice L]
    [BoundedOrder L] [Finite L] [LinearOrder P] {f : L → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) (xStar : L) :
    IsMinOn f Set.univ xStar ↔ IsMinOn f (Set.Icc ⊥ xStar ∪ Set.Icc xStar ⊤) xStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _),
    hf.isMinOn_univ_of_injective_of_isMinOn_Icc_union hf_inj⟩

/-- Local-to-global minimizer sufficiency for injective `(Q4)`-submodular set functions
`Finset E → P` over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union [Fintype E]
    [DecidableEq E] [LinearOrder P] {f : Finset E → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) {XStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar) :
    IsMinOn f Set.univ XStar := by
  rw [Icc_empty_eq_Iic, Icc_univ_eq_Ici] at hX
  exact hf.isMinOn_univ_of_injective_of_isMinOn_Iic_union_Ici hf_inj hX

/-- Local-to-global minimizer equivalence for injective `(Q4)`-submodular set functions
`Finset E → P` over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ`. -/
theorem IsQ4Submodular.isMinOn_univ_iff_isMinOn_finset_Icc_union_of_injective [Fintype E]
    [DecidableEq E] [LinearOrder P] {f : Finset E → P} (hf : IsQ4Submodular f)
    (hf_inj : Function.Injective f) (XStar : Finset E) :
    IsMinOn f Set.univ XStar ↔
      IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar :=
  ⟨fun h ↦ h.of_subset (Set.subset_univ _),
    hf.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union hf_inj⟩

/-- Equality `ZStar = XStar` between the unique global minimizer `ZStar` and a local minimizer
`XStar` over `Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ` for an injective `(Q4)`-submodular
set function. -/
theorem IsQ4Submodular.eq_of_injective_of_isMinOn_finset_Icc_union [Fintype E] [DecidableEq E]
    [LinearOrder P] {f : Finset E → P} (hf : IsQ4Submodular f) (hf_inj : Function.Injective f)
    {XStar ZStar : Finset E}
    (hX : IsMinOn f (Set.Icc ∅ XStar ∪ Set.Icc XStar Finset.univ) XStar)
    (hZ : IsMinOn f Set.univ ZStar) : ZStar = XStar := by
  rw [Icc_empty_eq_Iic, Icc_univ_eq_Ici] at hX
  exact hf.eq_of_injective_of_isMinOn_Iic_union_Ici_of_isMinOn_univ hf_inj hX hZ

end Q4Minimizers

section Witnesses

private lemma fin2_mem_cases (X : Finset (Fin 2)) :
    X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inl ?_)
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inl ?_
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]

private lemma fin2_pair_cases (X Y : Finset (Fin 2)) :
    X ⊆ Y ∨ Y ⊆ X ∨ (X = {0} ∧ Y = {1}) ∨ (X = {1} ∧ Y = {0}) := by
  rcases fin2_mem_cases X with rfl | rfl | rfl | rfl <;>
    rcases fin2_mem_cases Y with rfl | rfl | rfl | rfl
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Finset.Subset.refl _)

private lemma fin2_inter_zero_one : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
private lemma fin2_union_zero_one : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
private lemma fin2_inter_one_zero : ({1} : Finset (Fin 2)) ⊓ {0} = ∅ := by decide
private lemma fin2_union_one_zero : ({1} : Finset (Fin 2)) ⊔ {0} = {0, 1} := by decide

private lemma q1_pair_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun _ ↦ le_rfl
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact id

private lemma q2_pair_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x < f (x ⊓ y) → f (x ⊔ y) < f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun hlt ↦ absurd hlt (lt_irrefl _)
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact id

private lemma q3_pair_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x < f (x ⊓ y) → f (x ⊔ y) ≤ f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
    exact fun hlt ↦ absurd hlt (lt_irrefl _)
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    exact le_of_lt

private lemma q4_pair_comparable {L P : Type*} [Lattice L] [LinearOrder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : min (f (x ⊔ y)) (f (x ⊓ y)) ≤ max (f x) (f y) := by
  rcases h with hxy | hyx
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy]
    exact (min_le_right _ _).trans (le_max_left _ _)
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]
    exact (min_le_left _ _).trans (le_max_left _ _)

private lemma isQ1_fin2_iff (f : Finset (Fin 2) → ℤ) :
    IsQ1Submodular f ↔
      (f {0} ≤ f ∅ → f {0, 1} ≤ f {1}) ∧ (f {1} ≤ f ∅ → f {0, 1} ≤ f {0}) := by
  rw [isQ1Submodular_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ X Y ↦ ?_⟩
  · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h {0} {1}
  · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h {1} {0}
  · rcases fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact q1_pair_comparable (Or.inl hXY)
    · exact q1_pair_comparable (Or.inr hYX)
    · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h1
    · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h2

private lemma isQ2_fin2_iff (f : Finset (Fin 2) → ℤ) :
    IsQ2Submodular f ↔
      (f {0} < f ∅ → f {0, 1} < f {1}) ∧ (f {1} < f ∅ → f {0, 1} < f {0}) := by
  rw [isQ2Submodular_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ X Y ↦ ?_⟩
  · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h {0} {1}
  · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h {1} {0}
  · rcases fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact q2_pair_comparable (Or.inl hXY)
    · exact q2_pair_comparable (Or.inr hYX)
    · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h1
    · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h2

private lemma isQ3_fin2_iff (f : Finset (Fin 2) → ℤ) :
    IsQ3Submodular f ↔
      (f {0} < f ∅ → f {0, 1} ≤ f {1}) ∧ (f {1} < f ∅ → f {0, 1} ≤ f {0}) := by
  rw [isQ3Submodular_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ X Y ↦ ?_⟩
  · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h {0} {1}
  · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h {1} {0}
  · rcases fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact q3_pair_comparable (Or.inl hXY)
    · exact q3_pair_comparable (Or.inr hYX)
    · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h1
    · simpa only [fin2_inter_one_zero, fin2_union_one_zero] using h2

private lemma isQ4_fin2_iff (f : Finset (Fin 2) → ℤ) :
    IsQ4Submodular f ↔ min (f {0, 1}) (f ∅) ≤ max (f {0}) (f {1}) := by
  rw [isQ4Submodular_iff]
  refine ⟨fun h ↦ ?_, fun h X Y ↦ ?_⟩
  · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h {0} {1}
  · rcases fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact q4_pair_comparable (Or.inl hXY)
    · exact q4_pair_comparable (Or.inr hYX)
    · simpa only [fin2_inter_zero_one, fin2_union_zero_one] using h
    · simpa only [fin2_inter_one_zero, fin2_union_one_zero, max_comm] using h

/-! ### Non-vacuity witness on `strictQ4WitnessFinTwo` -/

/-- `{0}` is a local minimizer of `strictQ4WitnessFinTwo` over
`Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ`. -/
theorem isMinOn_strictQ4WitnessFinTwo_Icc_union :
    IsMinOn strictQ4WitnessFinTwo (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} := by
  intro X hX
  rcases fin2_mem_cases X with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exfalso
    rcases hX with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
  · simp

/-- `{0}` is a global minimizer of `strictQ4WitnessFinTwo`, derived via the injective
`(Q4)`-submodular local-to-global theorem. -/
theorem isMinOn_strictQ4WitnessFinTwo_univ : IsMinOn strictQ4WitnessFinTwo Set.univ {0} :=
  isQ4Submodular_strictQ4WitnessFinTwo.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union
    strictQ4WitnessFinTwo_injective isMinOn_strictQ4WitnessFinTwo_Icc_union

/-- `{0}` is the unique global minimizer of `strictQ4WitnessFinTwo`. -/
theorem eq_singleton_zero_of_isMinOn_strictQ4WitnessFinTwo {Z : Finset (Fin 2)}
    (hZ : IsMinOn strictQ4WitnessFinTwo Set.univ Z) : Z = {0} :=
  isQ4Submodular_strictQ4WitnessFinTwo.eq_of_injective_of_isMinOn_finset_Icc_union
    strictQ4WitnessFinTwo_injective isMinOn_strictQ4WitnessFinTwo_Icc_union hZ

/-- Intended-domain witness showing that an injective `(Q4)`-submodular function need not be
`(Q3)`-submodular (hence neither `(Q1)`- nor `(Q2)`-submodular), while `{0}` satisfies the local
interval condition and is the unique global minimizer. -/
theorem strictQ4WitnessFinTwo_section32_witness :
    IsQ4Submodular strictQ4WitnessFinTwo ∧
      Function.Injective strictQ4WitnessFinTwo ∧
      ¬ IsQ3Submodular strictQ4WitnessFinTwo ∧
      ¬ IsQ1Submodular strictQ4WitnessFinTwo ∧
      ¬ IsQ2Submodular strictQ4WitnessFinTwo ∧
      IsMinOn strictQ4WitnessFinTwo (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} ∧
      IsMinOn strictQ4WitnessFinTwo Set.univ {0} ∧
      (∀ Z : Finset (Fin 2), IsMinOn strictQ4WitnessFinTwo Set.univ Z → Z = {0}) :=
  ⟨isQ4Submodular_strictQ4WitnessFinTwo,
    strictQ4WitnessFinTwo_injective,
    not_isQ3Submodular_strictQ4WitnessFinTwo,
    fun h1 ↦ not_isQ3Submodular_strictQ4WitnessFinTwo h1.isQ3Submodular,
    fun h2 ↦ not_isQ3Submodular_strictQ4WitnessFinTwo h2.isQ3Submodular,
    isMinOn_strictQ4WitnessFinTwo_Icc_union,
    isMinOn_strictQ4WitnessFinTwo_univ,
    fun _ hZ ↦ eq_singleton_zero_of_isMinOn_strictQ4WitnessFinTwo hZ⟩

/-! ### Sharpness of `(Q1)`/`(Q2)` versus `(Q3)` in local-to-global minimization -/

/-- Set function on `Finset (Fin 2) → ℤ` taking values `∅ ↦ 1`, `{0} ↦ 1`, `{1} ↦ 0`,
`{0, 1} ↦ 1`. It is `(Q3)`-submodular, yet `{0}` minimizes over
`Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ` without being a global minimizer. -/
def q3LocalNotGlobalFn (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then 1 else (if (1 : Fin 2) ∈ X then 0 else 1)

/-- Value of `q3LocalNotGlobalFn` on `∅`. -/
@[simp, grind =]
lemma q3LocalNotGlobalFn_empty : q3LocalNotGlobalFn ∅ = 1 := rfl

/-- Value of `q3LocalNotGlobalFn` on `{0}`. -/
@[simp, grind =]
lemma q3LocalNotGlobalFn_singleton_zero : q3LocalNotGlobalFn {0} = 1 := by
  simp [q3LocalNotGlobalFn]

/-- Value of `q3LocalNotGlobalFn` on `{1}`. -/
@[simp, grind =]
lemma q3LocalNotGlobalFn_singleton_one : q3LocalNotGlobalFn {1} = 0 := by
  simp [q3LocalNotGlobalFn]

/-- Value of `q3LocalNotGlobalFn` on `{0, 1}`. -/
@[simp, grind =]
lemma q3LocalNotGlobalFn_univ : q3LocalNotGlobalFn {0, 1} = 1 := by
  simp [q3LocalNotGlobalFn]

/-- `q3LocalNotGlobalFn` is `(Q3)`-submodular. -/
theorem isQ3Submodular_q3LocalNotGlobalFn : IsQ3Submodular q3LocalNotGlobalFn := by
  rw [isQ3_fin2_iff]
  simp

/-- `q3LocalNotGlobalFn` is not `(Q1)`-submodular. -/
theorem not_isQ1Submodular_q3LocalNotGlobalFn : ¬ IsQ1Submodular q3LocalNotGlobalFn := by
  rw [isQ1_fin2_iff]
  simp

/-- `q3LocalNotGlobalFn` is not `(Q2)`-submodular. -/
theorem not_isQ2Submodular_q3LocalNotGlobalFn : ¬ IsQ2Submodular q3LocalNotGlobalFn := by
  rw [isQ2_fin2_iff]
  simp

/-- `{0}` minimizes `q3LocalNotGlobalFn` over `Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ`. -/
theorem isMinOn_q3LocalNotGlobalFn_Icc_union :
    IsMinOn q3LocalNotGlobalFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} := by
  intro X hX
  rcases fin2_mem_cases X with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exfalso
    rcases hX with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
  · simp

/-- `{0}` is not a global minimizer of `q3LocalNotGlobalFn`. -/
theorem not_isMinOn_q3LocalNotGlobalFn_univ : ¬ IsMinOn q3LocalNotGlobalFn Set.univ {0} := by
  intro h
  have hle := h (Set.mem_univ {1})
  simp at hle

/-- Sharpness of `(Q1)`/`(Q2)` against `(Q3)` in local-to-global minimization: there exists a
`(Q3)`-submodular set function `Finset (Fin 2) → ℤ` with a local minimizer over
`Set.Icc ∅ X ∪ Set.Icc X Finset.univ` that is not a global minimizer. -/
theorem exists_isQ3Submodular_local_not_global :
    ∃ (f : Finset (Fin 2) → ℤ) (X : Finset (Fin 2)),
      IsQ3Submodular f ∧
      IsMinOn f (Set.Icc ∅ X ∪ Set.Icc X Finset.univ) X ∧
      ¬ IsMinOn f Set.univ X :=
  ⟨q3LocalNotGlobalFn, {0}, isQ3Submodular_q3LocalNotGlobalFn,
    isMinOn_q3LocalNotGlobalFn_Icc_union, not_isMinOn_q3LocalNotGlobalFn_univ⟩

/-! ### Sharpness of injectivity `(*)` for `(Q4)`-submodular functions -/

/-- Set function on `Finset (Fin 2) → ℤ` taking values `∅ ↦ 2`, `{0} ↦ 1`, `{1} ↦ 0`,
`{0, 1} ↦ 1`. It is `(Q4)`-submodular and non-injective, and `{0}` minimizes over
`Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ` without being a global minimizer. -/
def q4NonInjLocalNotGlobalFn (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then 1 else (if (1 : Fin 2) ∈ X then 0 else 2)

/-- Value of `q4NonInjLocalNotGlobalFn` on `∅`. -/
@[simp, grind =]
lemma q4NonInjLocalNotGlobalFn_empty : q4NonInjLocalNotGlobalFn ∅ = 2 := rfl

/-- Value of `q4NonInjLocalNotGlobalFn` on `{0}`. -/
@[simp, grind =]
lemma q4NonInjLocalNotGlobalFn_singleton_zero : q4NonInjLocalNotGlobalFn {0} = 1 := by
  simp [q4NonInjLocalNotGlobalFn]

/-- Value of `q4NonInjLocalNotGlobalFn` on `{1}`. -/
@[simp, grind =]
lemma q4NonInjLocalNotGlobalFn_singleton_one : q4NonInjLocalNotGlobalFn {1} = 0 := by
  simp [q4NonInjLocalNotGlobalFn]

/-- Value of `q4NonInjLocalNotGlobalFn` on `{0, 1}`. -/
@[simp, grind =]
lemma q4NonInjLocalNotGlobalFn_univ : q4NonInjLocalNotGlobalFn {0, 1} = 1 := by
  simp [q4NonInjLocalNotGlobalFn]

/-- `q4NonInjLocalNotGlobalFn` is `(Q4)`-submodular. -/
theorem isQ4Submodular_q4NonInjLocalNotGlobalFn : IsQ4Submodular q4NonInjLocalNotGlobalFn := by
  rw [isQ4_fin2_iff]
  simp

/-- `q4NonInjLocalNotGlobalFn` is not `(Q3)`-submodular. -/
theorem not_isQ3Submodular_q4NonInjLocalNotGlobalFn :
    ¬ IsQ3Submodular q4NonInjLocalNotGlobalFn := by
  rw [isQ3_fin2_iff]
  simp

/-- `q4NonInjLocalNotGlobalFn` fails injectivity because `f {0} = f {0, 1} = 1`. -/
theorem not_injective_q4NonInjLocalNotGlobalFn :
    ¬ Function.Injective q4NonInjLocalNotGlobalFn := by
  intro hinj
  have heq : ({0} : Finset (Fin 2)) = {0, 1} := hinj (by simp)
  exact absurd heq (by decide)

/-- `{0}` minimizes `q4NonInjLocalNotGlobalFn` over `Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ`. -/
theorem isMinOn_q4NonInjLocalNotGlobalFn_Icc_union :
    IsMinOn q4NonInjLocalNotGlobalFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} := by
  intro X hX
  rcases fin2_mem_cases X with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exfalso
    rcases hX with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
  · simp

/-- `{0}` is not a global minimizer of `q4NonInjLocalNotGlobalFn`. -/
theorem not_isMinOn_q4NonInjLocalNotGlobalFn_univ :
    ¬ IsMinOn q4NonInjLocalNotGlobalFn Set.univ {0} := by
  intro h
  have hle := h (Set.mem_univ {1})
  simp at hle

/-- Sharpness of injectivity in `(Q4)`-submodular local-to-global minimization: there exists a
non-injective `(Q4)`-submodular set function `Finset (Fin 2) → ℤ` (not `(Q3)`-submodular) with a
local minimizer over `Set.Icc ∅ X ∪ Set.Icc X Finset.univ` that is not a global minimizer. -/
theorem exists_isQ4Submodular_non_injective_local_not_global :
    ∃ (f : Finset (Fin 2) → ℤ) (X : Finset (Fin 2)),
      IsQ4Submodular f ∧
      ¬ Function.Injective f ∧
      ¬ IsQ3Submodular f ∧
      IsMinOn f (Set.Icc ∅ X ∪ Set.Icc X Finset.univ) X ∧
      ¬ IsMinOn f Set.univ X :=
  ⟨q4NonInjLocalNotGlobalFn, {0}, isQ4Submodular_q4NonInjLocalNotGlobalFn,
    not_injective_q4NonInjLocalNotGlobalFn, not_isQ3Submodular_q4NonInjLocalNotGlobalFn,
    isMinOn_q4NonInjLocalNotGlobalFn_Icc_union, not_isMinOn_q4NonInjLocalNotGlobalFn_univ⟩

/-! ### Sharpness of sublattice closure of `\mathcal{D}_f` -/

/-- Set function on `Finset (Fin 2) → ℤ` taking values `∅ ↦ 1`, `{0} ↦ 0`, `{1} ↦ 0`,
`{0, 1} ↦ 0`. It is `(Q1)`-submodular, yet its global minimizer set `minimizerSet` is not
`InfClosed`. -/
def q1NotInfClosedFn (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then 0 else (if (1 : Fin 2) ∈ X then 0 else 1)

/-- Value of `q1NotInfClosedFn` on `∅`. -/
@[simp, grind =]
lemma q1NotInfClosedFn_empty : q1NotInfClosedFn ∅ = 1 := rfl

/-- Value of `q1NotInfClosedFn` on `{0}`. -/
@[simp, grind =]
lemma q1NotInfClosedFn_singleton_zero : q1NotInfClosedFn {0} = 0 := by
  simp [q1NotInfClosedFn]

/-- Value of `q1NotInfClosedFn` on `{1}`. -/
@[simp, grind =]
lemma q1NotInfClosedFn_singleton_one : q1NotInfClosedFn {1} = 0 := by
  simp [q1NotInfClosedFn]

/-- Value of `q1NotInfClosedFn` on `{0, 1}`. -/
@[simp, grind =]
lemma q1NotInfClosedFn_univ : q1NotInfClosedFn {0, 1} = 0 := by
  simp [q1NotInfClosedFn]

/-- `q1NotInfClosedFn` is `(Q1)`-submodular. -/
theorem isQ1Submodular_q1NotInfClosedFn : IsQ1Submodular q1NotInfClosedFn := by
  rw [isQ1_fin2_iff]
  simp

/-- `q1NotInfClosedFn` is not `(Q2)`-submodular. -/
theorem not_isQ2Submodular_q1NotInfClosedFn : ¬ IsQ2Submodular q1NotInfClosedFn := by
  rw [isQ2_fin2_iff]
  simp

/-- The global minimizer set of `q1NotInfClosedFn` is not closed under meets (`InfClosed`),
since `{0}` and `{1}` are global minimizers while `{0} ∩ {1} = ∅` is not. -/
theorem not_infClosed_minimizerSet_q1NotInfClosedFn :
    ¬ InfClosed (minimizerSet q1NotInfClosedFn) := by
  intro hinf
  have h0 : ({0} : Finset (Fin 2)) ∈ minimizerSet q1NotInfClosedFn := by
    rw [mem_minimizerSet_iff_forall]
    intro X
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl <;> simp
  have h1 : ({1} : Finset (Fin 2)) ∈ minimizerSet q1NotInfClosedFn := by
    rw [mem_minimizerSet_iff_forall]
    intro X
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl <;> simp
  have hinter : ({0} : Finset (Fin 2)) ⊓ {1} ∈ minimizerSet q1NotInfClosedFn := hinf h0 h1
  rw [fin2_inter_zero_one, mem_minimizerSet_iff_forall] at hinter
  have hle := hinter {0}
  simp at hle

/-- There exists a `(Q1)`-submodular set function `Finset (Fin 2) → ℤ` whose global minimizer
set is not `InfClosed`. -/
theorem exists_isQ1Submodular_minimizerSet_not_infClosed :
    ∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ InfClosed (minimizerSet f) :=
  ⟨q1NotInfClosedFn, isQ1Submodular_q1NotInfClosedFn, not_infClosed_minimizerSet_q1NotInfClosedFn⟩

/-- Non-vacuity witness for Theorem 3.2 (`(Q1)`-submodular local-to-global minimization):
`q1NotInfClosedFn` is `(Q1)`-submodular but not `(Q2)`-submodular, `{0}` minimizes it over
`Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ`, and Theorem 3.2 deduces global optimality on
`Set.univ`. -/
theorem q1NotInfClosedFn_theorem32_witness :
    IsQ1Submodular q1NotInfClosedFn ∧
      ¬ IsQ2Submodular q1NotInfClosedFn ∧
      IsMinOn q1NotInfClosedFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} ∧
      IsMinOn q1NotInfClosedFn Set.univ {0} := by
  have hloc : IsMinOn q1NotInfClosedFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} := by
    intro X hX
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      rcases hX with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
    · simp
  exact ⟨isQ1Submodular_q1NotInfClosedFn,
    not_isQ2Submodular_q1NotInfClosedFn,
    hloc,
    isQ1Submodular_q1NotInfClosedFn.isMinOn_univ_of_isMinOn_finset_Icc_union hloc⟩

/-- Set function on `Finset (Fin 2) → ℤ` taking values `∅ ↦ 0`, `{0} ↦ 0`, `{1} ↦ 0`,
`{0, 1} ↦ 1`. It is `(Q2)`-submodular, yet its global minimizer set `minimizerSet` is not
`SupClosed`. -/
def q2NotSupClosedFn (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 1 else 0) else 0

/-- Value of `q2NotSupClosedFn` on `∅`. -/
@[simp, grind =]
lemma q2NotSupClosedFn_empty : q2NotSupClosedFn ∅ = 0 := rfl

/-- Value of `q2NotSupClosedFn` on `{0}`. -/
@[simp, grind =]
lemma q2NotSupClosedFn_singleton_zero : q2NotSupClosedFn {0} = 0 := by
  simp [q2NotSupClosedFn]

/-- Value of `q2NotSupClosedFn` on `{1}`. -/
@[simp, grind =]
lemma q2NotSupClosedFn_singleton_one : q2NotSupClosedFn {1} = 0 := by
  simp [q2NotSupClosedFn]

/-- Value of `q2NotSupClosedFn` on `{0, 1}`. -/
@[simp, grind =]
lemma q2NotSupClosedFn_univ : q2NotSupClosedFn {0, 1} = 1 := by
  simp [q2NotSupClosedFn]

/-- `q2NotSupClosedFn` is `(Q2)`-submodular. -/
theorem isQ2Submodular_q2NotSupClosedFn : IsQ2Submodular q2NotSupClosedFn := by
  rw [isQ2_fin2_iff]
  simp

/-- `q2NotSupClosedFn` is not `(Q1)`-submodular. -/
theorem not_isQ1Submodular_q2NotSupClosedFn : ¬ IsQ1Submodular q2NotSupClosedFn := by
  rw [isQ1_fin2_iff]
  simp

/-- The global minimizer set of `q2NotSupClosedFn` is not closed under joins (`SupClosed`),
since `{0}` and `{1}` are global minimizers while `{0} ∪ {1} = {0, 1}` is not. -/
theorem not_supClosed_minimizerSet_q2NotSupClosedFn :
    ¬ SupClosed (minimizerSet q2NotSupClosedFn) := by
  intro hsup
  have h0 : ({0} : Finset (Fin 2)) ∈ minimizerSet q2NotSupClosedFn := by
    rw [mem_minimizerSet_iff_forall]
    intro X
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl <;> simp
  have h1 : ({1} : Finset (Fin 2)) ∈ minimizerSet q2NotSupClosedFn := by
    rw [mem_minimizerSet_iff_forall]
    intro X
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl <;> simp
  have hunion : ({0} : Finset (Fin 2)) ⊔ {1} ∈ minimizerSet q2NotSupClosedFn := hsup h0 h1
  rw [fin2_union_zero_one, mem_minimizerSet_iff_forall] at hunion
  have hle := hunion {0}
  simp at hle

/-- There exists a `(Q2)`-submodular set function `Finset (Fin 2) → ℤ` whose global minimizer
set is not `SupClosed`. -/
theorem exists_isQ2Submodular_minimizerSet_not_supClosed :
    ∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ SupClosed (minimizerSet f) :=
  ⟨q2NotSupClosedFn, isQ2Submodular_q2NotSupClosedFn, not_supClosed_minimizerSet_q2NotSupClosedFn⟩

/-- Non-vacuity witness for Remark 6 (`(Q2)`-submodular local-to-global minimization):
`q2NotSupClosedFn` is `(Q2)`-submodular but not `(Q1)`-submodular, `{0}` minimizes it over
`Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ`, and Remark 6 deduces global optimality on `Set.univ`. -/
theorem q2NotSupClosedFn_remark6_witness :
    IsQ2Submodular q2NotSupClosedFn ∧
      ¬ IsQ1Submodular q2NotSupClosedFn ∧
      IsMinOn q2NotSupClosedFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} ∧
      IsMinOn q2NotSupClosedFn Set.univ {0} := by
  have hloc : IsMinOn q2NotSupClosedFn (Set.Icc ∅ {0} ∪ Set.Icc {0} Finset.univ) {0} := by
    intro X hX
    rcases fin2_mem_cases X with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      rcases hX with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
    · simp
  exact ⟨isQ2Submodular_q2NotSupClosedFn,
    not_isQ1Submodular_q2NotSupClosedFn,
    hloc,
    isQ2Submodular_q2NotSupClosedFn.isMinOn_univ_of_isMinOn_finset_Icc_union hloc⟩

/-! ### Infinite integer vector lattice witness (`Fin 2 → ℤ`) -/

/-- Concrete ordinary submodular function `x ↦ |x 0| + |x 1|` on the infinite integer vector
lattice `Fin 2 → ℤ`. -/
def intVecAbsSum (x : Fin 2 → ℤ) : ℤ :=
  |x 0| + |x 1|

/-- Evaluation of `intVecAbsSum` on `x : Fin 2 → ℤ`. -/
@[simp, grind =]
lemma intVecAbsSum_apply (x : Fin 2 → ℤ) : intVecAbsSum x = |x 0| + |x 1| :=
  rfl

private lemma abs_sup_add_abs_inf (a b : ℤ) : |a ⊔ b| + |a ⊓ b| = |a| + |b| := by
  rcases le_total a b with hab | hba
  · rw [sup_eq_right.mpr hab, inf_eq_left.mpr hab, add_comm]
  · rw [sup_eq_left.mpr hba, inf_eq_right.mpr hba]

/-- Non-vacuity witness on the infinite integer vector lattice `Fin 2 → ℤ` (Section 1 and
Theorem 3.2): `intVecAbsSum` is ordinary submodular (hence quasisubmodular), attains a global
minimum, is locally minimized at `0` on `Set.Iic 0 ∪ Set.Ici 0`, and is deduced globally optimal on
`Set.univ` via the general-lattice theorem `isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty`. -/
theorem intVecAbsSum_section1_witness :
    TauCeti.IsSubmodular intVecAbsSum ∧
      IsQuasisubmodular intVecAbsSum ∧
      (minimizerSet intVecAbsSum).Nonempty ∧
      IsMinOn intVecAbsSum (Set.Iic (0 : Fin 2 → ℤ) ∪ Set.Ici 0) 0 ∧
      IsMinOn intVecAbsSum Set.univ 0 := by
  have hsub : TauCeti.IsSubmodular intVecAbsSum := by
    rw [TauCeti.isSubmodular_def]
    intro x y
    simp only [intVecAbsSum_apply]
    have h0 : |(x ⊔ y) 0| + |(x ⊓ y) 0| = |x 0| + |y 0| := abs_sup_add_abs_inf (x 0) (y 0)
    have h1 : |(x ⊔ y) 1| + |(x ⊓ y) 1| = |x 1| + |y 1| := abs_sup_add_abs_inf (x 1) (y 1)
    omega
  have hq : IsQuasisubmodular intVecAbsSum := IsQuasisubmodular.of_isSubmodular hsub
  have hmin : (minimizerSet intVecAbsSum).Nonempty := by
    refine ⟨0, fun y _ ↦ ?_⟩
    change |(0 : ℤ)| + |(0 : ℤ)| ≤ |y 0| + |y 1|
    rw [abs_zero, add_zero]
    exact add_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))
  have hloc : IsMinOn intVecAbsSum (Set.Iic (0 : Fin 2 → ℤ) ∪ Set.Ici 0) 0 := by
    intro y hy
    change |(0 : ℤ)| + |(0 : ℤ)| ≤ |y 0| + |y 1|
    rw [abs_zero, add_zero]
    rcases hy with hy | hy
    · rw [abs_of_nonpos (hy 0), abs_of_nonpos (hy 1)]
      have h0 : y 0 ≤ 0 := hy 0
      have h1 : y 1 ≤ 0 := hy 1
      omega
    · rw [abs_of_nonneg (hy 0), abs_of_nonneg (hy 1)]
      have h0 : 0 ≤ y 0 := hy 0
      have h1 : 0 ≤ y 1 := hy 1
      omega
  have hglob : IsMinOn intVecAbsSum Set.univ 0 :=
    hq.isQ1Submodular.isMinOn_univ_of_isMinOn_Iic_union_Ici_of_nonempty hmin hloc
  exact ⟨hsub, hq, hmin, hloc, hglob⟩

end Witnesses

end Papers.arxiv_2602_16203
