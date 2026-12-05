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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2602_16203.OrdinalSubmodular

/-!
# `(Qh)`-Submodularity and Hierarchical Lattices

This module formalizes the first part of Section 4 ("Discussions") of Satoru Fujishige and Ryuhei
Mizutani, *A Note on Ordinal Submodularity* (`arXiv:2602.16203v1`), under standard Lean axioms.
The independence witnesses and constrained minimization over `k`-hierarchical lattice complements
are developed in `Papers.«arxiv-2602.16203».ConstrainedMinimization`.

It develops `(Qh)`-submodular functions, inclusion of quasisubmodular and ordinary submodular
functions, the strictly nested sublevel chain induced by sorted distinct values, and the
bidirectional equivalence with `k`-hierarchical lattices (both in chain form and level-partition
form).

## Main declarations

- `Papers.«arxiv-2602.16203».IsQhSubmodular`: `(Qh)`-submodularity predicate and unfolding,
  constancy, lattice-homomorphism, strict-monotone, and order-dual / Boolean-complement duality
  theorems.
- `Papers.«arxiv-2602.16203».IsQuasisubmodular.isQhSubmodular`,
  `Papers.«arxiv-2602.16203».IsQhSubmodular.of_isSubmodular`: inclusion of quasisubmodular and
  ordinary submodular functions into `(Qh)`-submodular functions.
- `Papers.«arxiv-2602.16203».valueFinset`, `Papers.«arxiv-2602.16203».numValues`,
  `Papers.«arxiv-2602.16203».sortedValue`, `Papers.«arxiv-2602.16203».sublevelFamily`:
  distinct sorted values `μ₁ < μ₂ < ... < μₚ` and the strict nested sublevel chain
  `∅ = F₀ ⊂ F₁ ⊂ ... ⊂ Fₚ = univ`.
- `Papers.«arxiv-2602.16203».IsHierarchicalStep`,
  `Papers.«arxiv-2602.16203».IsKHierarchicalLattice`,
  `Papers.«arxiv-2602.16203».IsHierarchicalLevelPartition`,
  `Papers.«arxiv-2602.16203».isKHierarchicalLattice_iff_levelPartition`,
  `Papers.«arxiv-2602.16203».isKHierarchicalLattice_one_iff`: chain and level-partition
  formulations of `k`-hierarchical lattices and the `k = 1` sublattice characterization.
- `Papers.«arxiv-2602.16203».IsQhSubmodular.isKHierarchicalLattice_sublevelFamily`,
  `Papers.«arxiv-2602.16203».hierarchicalRankFn`,
  `Papers.«arxiv-2602.16203».exists_isQhSubmodular_of_isKHierarchicalLattice`,
  `Papers.«arxiv-2602.16203».isKHierarchicalLattice_iff_exists_sublevelFamily`: bidirectional
  equivalence between `k`-hierarchical lattices and `k`-th sublevel families of `(Qh)`-submodular
  functions.

## Source correspondence

From `note02-27a.tex` (`arXiv:2602.16203v1`, Section 4):

- Lines 411–422: `(Qh)`-submodularity (`IsQhSubmodular`) and inclusion of quasisubmodular
  functions (`IsQuasisubmodular.isQhSubmodular`); strict separation witnesses are formalized in
  `Papers.«arxiv-2602.16203».ConstrainedMinimization`.
- Lines 424–432 and Equation `(4.1)` (`\label{eq:4-1}`): sorted distinct values
  `sortedValue` (`μ₁ < ... < μₚ`) and strictly increasing sublevel chain `sublevelFamily`
  (`sublevelFamily_zero`, `sublevelFamily_numValues`, `mem_sublevelFamily_iff_le`,
  `sublevelFamily_strictMonoOn`, `mem_sublevelFamily_sdiff_iff`).
- Lines 433–438: `k`-hierarchical lattice equivalence in both directions
  (`IsQhSubmodular.isKHierarchicalLattice_sublevelFamily`, `hierarchicalRankFn`,
  `exists_isQhSubmodular_of_isKHierarchicalLattice`,
  `isKHierarchicalLattice_iff_exists_sublevelFamily`).
-/

@[expose] public section

namespace Papers.arxiv_2602_16203

section QhSubmodular

variable {E L M P Q : Type*}

/-- A function `f : L → P` on a lattice `L` into a preorder `P` is `(Qh)`-submodular if whenever
`f x = f y`, either `f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x`, or `f (x ⊔ y) < f x`, or
`f (x ⊓ y) < f x`. -/
def IsQhSubmodular {L P : Type*} [Lattice L] [Preorder P] (f : L → P) : Prop :=
  ∀ x y : L, f x = f y →
    (f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x) ∨ f (x ⊔ y) < f x ∨ f (x ⊓ y) < f x

/-- Definitional equality for `IsQhSubmodular`. -/
lemma isQhSubmodular_def [Lattice L] [Preorder P] (f : L → P) :
    IsQhSubmodular f =
      (∀ x y : L, f x = f y →
        (f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x) ∨ f (x ⊔ y) < f x ∨ f (x ⊓ y) < f x) :=
  rfl

/-- Unfolding equivalence for `IsQhSubmodular`. -/
@[simp, grind =]
lemma isQhSubmodular_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQhSubmodular f ↔
      ∀ x y : L, f x = f y →
        (f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x) ∨ f (x ⊔ y) < f x ∨ f (x ⊓ y) < f x :=
  Iff.rfl

/-- Extract the `(Qh)`-submodularity disjunction at a pair of lattice elements with equal
values. -/
lemma IsQhSubmodular.apply [Lattice L] [Preorder P] {f : L → P} (hf : IsQhSubmodular f)
    {x y : L} (h : f x = f y) :
    (f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x) ∨ f (x ⊔ y) < f x ∨ f (x ⊓ y) < f x :=
  hf x y h

/-- Every constant function on a lattice is `(Qh)`-submodular. -/
theorem isQhSubmodular_const [Lattice L] [Preorder P] (c : P) :
    IsQhSubmodular (fun _ : L ↦ c) :=
  fun _ _ _ ↦ Or.inl ⟨rfl, rfl⟩

/-- Characterization of `(Qh)`-submodularity for set functions `Finset E → P` in terms of
`∪` and `∩`. -/
theorem isQhSubmodular_finset_iff [DecidableEq E] [Preorder P] (f : Finset E → P) :
    IsQhSubmodular f ↔
      ∀ X Y : Finset E, f X = f Y →
        (f (X ∪ Y) = f X ∧ f (X ∩ Y) = f X) ∨ f (X ∪ Y) < f X ∨ f (X ∩ Y) < f X :=
  Iff.rfl

/-- Every injective function on a lattice is vacuously `(Qh)`-submodular, since `f x = f y` forces
`x = y`. -/
theorem IsQhSubmodular.of_injective [Lattice L] [Preorder P] {f : L → P}
    (hf : Function.Injective f) : IsQhSubmodular f := by
  intro x y hxy
  rcases hf hxy with rfl
  simp

/-- Precomposition with a lattice homomorphism preserves `(Qh)`-submodularity. -/
theorem IsQhSubmodular.comp_latticeHom [Lattice L] [Lattice M] [Preorder P] {f : L → P}
    (hf : IsQhSubmodular f) (g : LatticeHom M L) : IsQhSubmodular (f ∘ g) := by
  intro x y hxy
  simpa only [Function.comp_apply, map_sup, map_inf] using hf.apply hxy

/-- Precomposition with a domain order isomorphism preserves and reflects `(Qh)`-submodularity. -/
theorem isQhSubmodular_comp_orderIso_iff [Lattice L] [Lattice M] [Preorder P]
    {f : L → P} (e : M ≃o L) :
    IsQhSubmodular (f ∘ e) ↔ IsQhSubmodular f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ h.comp_latticeHom (e : LatticeHom M L)⟩
  have hres := h.apply (x := e.symm x) (y := e.symm y)
    (by simp only [Function.comp_apply, e.apply_symm_apply]; exact hxy)
  simpa only [Function.comp_apply, map_sup, map_inf, e.apply_symm_apply] using hres

/-- Postcomposition with a strictly monotone codomain transformation preserves `(Qh)`-submodularity
when the domain codomain is linearly ordered. -/
theorem IsQhSubmodular.comp_strictMono [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} (hf : IsQhSubmodular f) {g : P → Q} (hg : StrictMono g) :
    IsQhSubmodular (g ∘ f) := by
  intro x y hxy
  have hfeq : f x = f y := hg.injective hxy
  rcases hf.apply hfeq with ⟨hsup, hinf⟩ | hsup | hinf
  · exact Or.inl ⟨by simp [hsup], by simp [hinf]⟩
  · exact Or.inr (Or.inl (hg hsup))
  · exact Or.inr (Or.inr (hg hinf))

/-- Postcomposition with a strictly monotone codomain transformation preserves and reflects
`(Qh)`-submodularity between preorders whenever `g` is strictly monotone on a linear order `P`. -/
theorem isQhSubmodular_strictMono_comp_iff [Lattice L] [LinearOrder P] [Preorder Q]
    {f : L → P} {g : P → Q} (hg : StrictMono g) :
    IsQhSubmodular (g ∘ f) ↔ IsQhSubmodular f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ h.comp_strictMono hg⟩
  have hgx : g (f x) = g (f y) := congrArg g hxy
  rcases h.apply hgx with ⟨hsup, hinf⟩ | hsup | hinf
  · exact Or.inl ⟨hg.injective hsup, hg.injective hinf⟩
  · exact Or.inr (Or.inl (hg.lt_iff_lt.mp hsup))
  · exact Or.inr (Or.inr (hg.lt_iff_lt.mp hinf))

/-- `(Qh)`-submodularity is self-dual under reversing the domain lattice `L` (`Lᵒᵈ`). -/
theorem isQhSubmodular_orderDual_iff [Lattice L] [Preorder P] (f : L → P) :
    IsQhSubmodular (f ∘ OrderDual.ofDual) ↔ IsQhSubmodular f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hdual := h.apply (x := OrderDual.toDual x) (y := OrderDual.toDual y) hxy
    simpa [Function.comp_apply, and_comm, or_comm] using hdual
  · have horig := h.apply (x := OrderDual.ofDual x) (y := OrderDual.ofDual y) hxy
    simpa [Function.comp_apply, and_comm, or_comm] using horig

/-- `(Qh)`-submodularity is invariant under Boolean complementation `X ↦ f Xᶜ`. -/
theorem isQhSubmodular_compl_iff {B : Type*} [BooleanAlgebra B] [Preorder P] (f : B → P) :
    IsQhSubmodular (fun X : B ↦ f Xᶜ) ↔ IsQhSubmodular f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hc := h.apply (x := xᶜ) (y := yᶜ) (by simpa using hxy)
    simpa [compl_sup, compl_inf, and_comm, or_comm] using hc
  · have ho := h.apply (x := xᶜ) (y := yᶜ) hxy
    simpa [compl_sup, compl_inf, and_comm, or_comm] using ho

/-- Every quasisubmodular function into a linear order is `(Qh)`-submodular. -/
theorem IsQuasisubmodular.isQhSubmodular [Lattice L] [LinearOrder P] {f : L → P}
    (hf : IsQuasisubmodular f) : IsQhSubmodular f := by
  have hq1 : IsQ1Submodular f := (isQuasisubmodular_iff f).mp hf |>.1
  have hq2 : IsQ2Submodular f := (isQuasisubmodular_iff f).mp hf |>.2
  intro x y hxy
  rcases lt_or_ge (f (x ⊓ y)) (f x) with hinf | hinf
  · exact Or.inr (Or.inr hinf)
  · have hsup : f (x ⊔ y) ≤ f y := hq1.apply (x := x) (y := y) (hxy ▸ hinf)
    rcases eq_or_lt_of_le (hxy ▸ hsup) with hsupEq | hsupLt
    · refine Or.inl ⟨hsupEq, ?_⟩
      by_contra hinfNe
      have hinfGt : f x < f (x ⊓ y) := lt_of_le_of_ne hinf (Ne.symm hinfNe)
      have hsupLt' : f (x ⊔ y) < f y := hq2.apply (x := x) (y := y) hinfGt
      exact absurd (hxy ▸ hsupEq) (ne_of_lt hsupLt')
    · exact Or.inr (Or.inl hsupLt)

/-- Every ordinary submodular function into a linearly ordered cancellative additive commutative
monoid is `(Qh)`-submodular. -/
theorem IsQhSubmodular.of_isSubmodular [Lattice L] [AddCommMonoid P] [LinearOrder P]
    [IsOrderedCancelAddMonoid P] {f : L → P} (hf : TauCeti.IsSubmodular f) :
    IsQhSubmodular f :=
  (IsQuasisubmodular.of_isSubmodular hf).isQhSubmodular

end QhSubmodular

section SublevelChain

variable {E L P : Type*}

/-- The finite set of all distinct values attained by `f : L → P` on a finite domain `L`. -/
noncomputable def valueFinset [Finite L] (f : L → P) : Finset P :=
  (Set.finite_range f).toFinset

/-- Membership in `valueFinset f` characterizes the range of `f`. -/
@[simp, grind =]
lemma mem_valueFinset_iff [Finite L] (f : L → P) (y : P) :
    y ∈ valueFinset f ↔ ∃ x : L, f x = y := by
  simp [valueFinset]

/-- The number `p` of distinct values attained by `f : L → P` on a finite domain `L`. -/
noncomputable def numValues [Finite L] (f : L → P) : ℕ :=
  (valueFinset f).card

/-- Characterization of `numValues` as the cardinality of `valueFinset f`. -/
lemma numValues_eq_card_valueFinset [Finite L] (f : L → P) :
    numValues f = (valueFinset f).card :=
  rfl

/-- When the domain `L` is nonempty, `f` attains at least one value (`0 < numValues f`). -/
theorem numValues_pos [Finite L] [Nonempty L] (f : L → P) : 0 < numValues f := by
  classical
  let x₀ : L := Classical.arbitrary L
  exact Finset.card_pos.mpr ⟨f x₀, (mem_valueFinset_iff f (f x₀)).mpr ⟨x₀, rfl⟩⟩

/-- Every `Finset E` domain over a `Finite E` is nonempty (`∅ ∈ Finset E`) and finite,
so `0 < numValues f`. -/
theorem numValues_pos_finset [Finite E] (f : Finset E → P) : 0 < numValues f :=
  numValues_pos f

/-- The strictly increasing enumeration `μ₁ < μ₂ < ... < μₚ` (0-indexed on `Fin (numValues f)`) of
all distinct values attained by `f : L → P`. -/
noncomputable def sortedValue [Finite L] [LinearOrder P] (f : L → P) :
    Fin (numValues f) ↪o P :=
  (valueFinset f).orderEmbOfFin rfl

/-- The sorted value enumeration `sortedValue f` is strictly increasing. -/
theorem sortedValue_strictMono [Finite L] [LinearOrder P] (f : L → P) :
    StrictMono (sortedValue f) :=
  (sortedValue f).strictMono

/-- The range of `sortedValue f` equals `(valueFinset f : Set P)`. -/
@[simp, grind =]
lemma range_sortedValue [Finite L] [LinearOrder P] (f : L → P) :
    Set.range (sortedValue f) = (valueFinset f : Set P) := by
  change Set.range ((valueFinset f).orderEmbOfFin rfl) = (valueFinset f : Set P)
  exact Finset.range_orderEmbOfFin (valueFinset f) rfl

/-- Membership in the range of `sortedValue f` coincides with membership in `valueFinset f`. -/
@[grind =]
lemma mem_range_sortedValue_iff [Finite L] [LinearOrder P] (f : L → P) (y : P) :
    y ∈ Set.range (sortedValue f) ↔ y ∈ valueFinset f := by
  rw [range_sortedValue, Finset.mem_coe]

/-- Every value `y ∈ valueFinset f` equals `sortedValue f i` for a unique index `i`. -/
theorem exists_eq_sortedValue [Finite L] [LinearOrder P] (f : L → P) {y : P}
    (hy : y ∈ valueFinset f) : ∃ i : Fin (numValues f), sortedValue f i = y :=
  (mem_range_sortedValue_iff f y).mpr hy

/-- Every point `x : L` attains some sorted value `sortedValue f i`. -/
theorem exists_apply_eq_sortedValue [Finite L] [LinearOrder P] (f : L → P) (x : L) :
    ∃ i : Fin (numValues f), f x = sortedValue f i := by
  rcases exists_eq_sortedValue f ((mem_valueFinset_iff f (f x)).mpr ⟨x, rfl⟩) with ⟨i, hi⟩
  exact ⟨i, hi.symm⟩

/-- Every sorted value `sortedValue f i` is attained by some `x : L`. -/
theorem exists_apply_eq_sortedValue_of_index [Finite L] [LinearOrder P] (f : L → P)
    (i : Fin (numValues f)) : ∃ x : L, f x = sortedValue f i := by
  have hmem : sortedValue f i ∈ valueFinset f :=
    (mem_range_sortedValue_iff f (sortedValue f i)).mp ⟨i, rfl⟩
  exact (mem_valueFinset_iff f (sortedValue f i)).mp hmem

/-- The `i`-th induced sublevel family `Fᵢ = {x : L | f x ≤ μᵢ}` for `1 ≤ i ≤ p`, with
`F₀ = ∅`. -/
def sublevelFamily [Finite L] [LinearOrder P] (f : L → P) (i : ℕ) : Set L :=
  {x : L | ∃ j : Fin (numValues f), (j : ℕ) < i ∧ f x ≤ sortedValue f j}

/-- At `i = 0`, the sublevel family is empty (`F₀ = ∅`). -/
@[simp, grind =]
lemma sublevelFamily_zero [Finite L] [LinearOrder P] (f : L → P) :
    sublevelFamily f 0 = ∅ := by
  ext x; simp [sublevelFamily]

/-- For `1 ≤ i ≤ numValues f`, `x ∈ sublevelFamily f i` if and only if
`f x ≤ sortedValue f ⟨i - 1, _⟩`. -/
theorem mem_sublevelFamily_iff_le [Finite L] [LinearOrder P] (f : L → P) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ numValues f) (x : L) :
    x ∈ sublevelFamily f i ↔ f x ≤ sortedValue f ⟨i - 1, by omega⟩ := by
  constructor
  · rintro ⟨j, hjlt, hle⟩
    exact hle.trans ((sortedValue_strictMono f).monotone (by change (j : ℕ) ≤ i - 1; omega))
  · intro hle
    exact ⟨⟨i - 1, by omega⟩, by simp; omega, hle⟩

/-- At `i = numValues f`, the sublevel family covers the whole lattice (`Fₚ = univ`). -/
@[simp, grind =]
lemma sublevelFamily_numValues [Finite L] [LinearOrder P] (f : L → P) :
    sublevelFamily f (numValues f) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases exists_apply_eq_sortedValue f x with ⟨j, hj⟩
  exact ⟨j, j.isLt, le_of_eq hj⟩

/-- Monotonicity of `sublevelFamily f` in the index `i`. -/
theorem sublevelFamily_mono [Finite L] [LinearOrder P] (f : L → P) :
    Monotone (sublevelFamily f) := by
  intro i j hij x ⟨k, hklt, hle⟩
  exact ⟨k, lt_of_lt_of_le hklt hij, hle⟩

/-- On `{0, ..., numValues f}`, the sublevel chain `F₀ ⊂ F₁ ⊂ ... ⊂ Fₚ` is strictly increasing. -/
theorem sublevelFamily_strictMonoOn [Finite L] [LinearOrder P] (f : L → P) :
    StrictMonoOn (sublevelFamily f) (Set.Iic (numValues f)) := by
  intro a ha b hb hab
  have hb_le : b ≤ numValues f := hb
  have hb1 : 1 ≤ b := by omega
  refine lt_of_le_of_ne (sublevelFamily_mono f (le_of_lt hab)) ?_
  intro heq
  let jb : Fin (numValues f) := ⟨b - 1, by omega⟩
  rcases exists_apply_eq_sortedValue_of_index f jb with ⟨x, hx⟩
  have hxa : x ∈ sublevelFamily f a :=
    heq ▸ (mem_sublevelFamily_iff_le f hb1 hb_le x).mpr (le_of_eq hx)
  rcases hxa with ⟨j, hjlt, hle⟩
  have hlt : sortedValue f j < sortedValue f jb :=
    sortedValue_strictMono f (by change (j : ℕ) < b - 1; omega)
  rw [← hx] at hlt
  exact absurd (hle.trans_lt hlt) (lt_irrefl _)

/-- For `1 ≤ i ≤ numValues f`, the layer difference `Fᵢ \ Fᵢ₋₁` consists precisely of the
elements attaining value `sortedValue f ⟨i - 1, _⟩`. -/
theorem mem_sublevelFamily_sdiff_iff [Finite L] [LinearOrder P] (f : L → P) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ numValues f) (x : L) :
    x ∈ sublevelFamily f i \ sublevelFamily f (i - 1) ↔
      f x = sortedValue f ⟨i - 1, by omega⟩ := by
  rw [Set.mem_sdiff, mem_sublevelFamily_iff_le f hi1 hip x]
  constructor
  · rintro ⟨hle, hnot⟩
    by_contra hne
    have hlt : f x < sortedValue f ⟨i - 1, by omega⟩ := lt_of_le_of_ne hle hne
    rcases exists_apply_eq_sortedValue f x with ⟨j, hj⟩
    rw [hj] at hlt
    exact hnot ⟨j, (sortedValue_strictMono f).lt_iff_lt.mp hlt, le_of_eq hj⟩
  · intro heq
    refine ⟨le_of_eq heq, ?_⟩
    rintro ⟨j, hjlt, hle⟩
    have hlt : sortedValue f j < sortedValue f ⟨i - 1, by omega⟩ :=
      sortedValue_strictMono f hjlt
    rw [← heq] at hlt
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)

end SublevelChain

section HierarchicalLattices

variable {E L P : Type*}

/-- One step `(prev, cur)` of a hierarchical lattice chain: whenever two elements
`x, y ∈ cur \ prev` lie in the new layer, either both `x ⊔ y` and `x ⊓ y` stay in `cur`, or at
least one of them drops into `prev`. -/
def IsHierarchicalStep {L : Type*} [Lattice L] (prev cur : Set L) : Prop :=
  ∀ x ∈ cur \ prev, ∀ y ∈ cur \ prev,
    (x ⊔ y ∈ cur ∧ x ⊓ y ∈ cur) ∨ x ⊔ y ∈ prev ∨ x ⊓ y ∈ prev

/-- Definitional equality for `IsHierarchicalStep`. -/
lemma isHierarchicalStep_def [Lattice L] (prev cur : Set L) :
    IsHierarchicalStep prev cur =
      (∀ x ∈ cur \ prev, ∀ y ∈ cur \ prev,
        (x ⊔ y ∈ cur ∧ x ⊓ y ∈ cur) ∨ x ⊔ y ∈ prev ∨ x ⊓ y ∈ prev) :=
  rfl

/-- Unfolding equivalence for `IsHierarchicalStep`. -/
@[simp, grind =]
lemma isHierarchicalStep_iff [Lattice L] (prev cur : Set L) :
    IsHierarchicalStep prev cur ↔
      ∀ x ∈ cur \ prev, ∀ y ∈ cur \ prev,
        (x ⊔ y ∈ cur ∧ x ⊓ y ∈ cur) ∨ x ⊔ y ∈ prev ∨ x ⊓ y ∈ prev :=
  Iff.rfl

/-- A set `F : Set L` is a `k`-hierarchical lattice if `1 ≤ k` and `F` is the terminal family of a
strictly increasing chain `∅ = F₀ ⊂ F₁ ⊂ ... ⊂ Fₖ = F` such that each step
`IsHierarchicalStep (chain i.castSucc) (chain i.succ)` holds. -/
def IsKHierarchicalLattice {L : Type*} [Lattice L] (k : ℕ) (F : Set L) : Prop :=
  1 ≤ k ∧
    ∃ chain : Fin (k + 1) → Set L,
      chain 0 = ∅ ∧
        chain (Fin.last k) = F ∧
        StrictMono chain ∧
        ∀ i : Fin k, IsHierarchicalStep (chain i.castSucc) (chain i.succ)

/-- Definitional equality for `IsKHierarchicalLattice`. -/
lemma isKHierarchicalLattice_def [Lattice L] (k : ℕ) (F : Set L) :
    IsKHierarchicalLattice k F =
      (1 ≤ k ∧
        ∃ chain : Fin (k + 1) → Set L,
          chain 0 = ∅ ∧
            chain (Fin.last k) = F ∧
            StrictMono chain ∧
            ∀ i : Fin k, IsHierarchicalStep (chain i.castSucc) (chain i.succ)) :=
  rfl

/-- Unfolding equivalence for `IsKHierarchicalLattice`. -/
@[simp, grind =]
lemma isKHierarchicalLattice_iff [Lattice L] (k : ℕ) (F : Set L) :
    IsKHierarchicalLattice k F ↔
      1 ≤ k ∧
        ∃ chain : Fin (k + 1) → Set L,
          chain 0 = ∅ ∧
            chain (Fin.last k) = F ∧
            StrictMono chain ∧
            ∀ i : Fin k, IsHierarchicalStep (chain i.castSucc) (chain i.succ) :=
  Iff.rfl

/-- Level-partition formulation of Mizutani's `k`-hierarchical lattice: `F = ⋃ i : Fin k, level i`
where the layers `level i` are nonempty, pairwise disjoint, and for every `i` and
`x, y ∈ level i`, either both `x ⊔ y` and `x ⊓ y` lie in `⋃ j ≤ i, level j`, or at least one of
`x ⊔ y` or `x ⊓ y` belongs to an earlier layer `⋃ j < i, level j`. -/
def IsHierarchicalLevelPartition {L : Type*} [Lattice L] (k : ℕ) (F : Set L) : Prop :=
  1 ≤ k ∧
    ∃ level : Fin k → Set L,
      F = (⋃ i : Fin k, level i) ∧
        (∀ i : Fin k, (level i).Nonempty) ∧
        Pairwise (fun i j : Fin k ↦ Disjoint (level i) (level j)) ∧
        ∀ i : Fin k, ∀ x ∈ level i, ∀ y ∈ level i,
          (x ⊔ y ∈ (⋃ j ≤ i, level j) ∧ x ⊓ y ∈ (⋃ j ≤ i, level j)) ∨
            x ⊔ y ∈ (⋃ j < i, level j) ∨
            x ⊓ y ∈ (⋃ j < i, level j)

private lemma chain_mem_iff_exists_layer {L : Type*} {k : ℕ} {chain : Fin (k + 1) → Set L}
    (hmono : StrictMono chain) (h0 : chain 0 = ∅) (i : Fin (k + 1)) (x : L) :
    x ∈ chain i ↔ ∃ j : Fin k, (j : ℕ) < (i : ℕ) ∧ x ∈ chain j.succ \ chain j.castSucc := by
  induction i using Fin.induction with
  | zero => simp [h0]
  | succ m ih =>
    constructor
    · intro hxm
      by_cases hxprev : x ∈ chain m.castSucc
      · rcases (ih.mp hxprev) with ⟨j, hjlt, hxj⟩
        exact ⟨j, lt_trans hjlt (by simp), hxj⟩
      · exact ⟨m, by simp, hxm, hxprev⟩
    · rintro ⟨j, hjlt, hxj⟩
      have hjle : j.succ ≤ m.succ := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hjlt)
      exact hmono.monotone hjle hxj.1

private lemma nonempty_sdiff_of_ssubset {L : Type*} {A B : Set L} (hAB : A ⊂ B) :
    (B \ A).Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr ?_
  intro hemp
  apply hAB.not_subset
  intro x hx
  by_contra hnot
  have hmem : x ∈ B \ A := ⟨hx, hnot⟩
  rw [hemp] at hmem
  exact hmem

/-- Equivalence between the nested-chain definition `IsKHierarchicalLattice` and the
level-partition definition `IsHierarchicalLevelPartition`. -/
theorem isKHierarchicalLattice_iff_levelPartition [Lattice L] (k : ℕ) (F : Set L) :
    IsKHierarchicalLattice k F ↔ IsHierarchicalLevelPartition k F := by
  constructor
  · rintro ⟨hk, chain, h0, hlast, hmono, hstep⟩
    refine ⟨hk, fun i ↦ chain i.succ \ chain i.castSucc, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [← hlast, chain_mem_iff_exists_layer hmono h0 (Fin.last k) x]
      simp [Fin.val_last]
    · intro i
      exact nonempty_sdiff_of_ssubset (hmono Fin.castSucc_lt_succ)
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_trichotomy i j with hijlt | rfl | hjilt
      · exact hxj.2 (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hijlt) hxi.1)
      · exact hij rfl
      · exact hxi.2 (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hjilt) hxj.1)
    · intro i x hx y hy
      have hchain_le : ∀ m : Fin k,
          (⋃ j ≤ m, chain j.succ \ chain j.castSucc) = chain m.succ := by
        intro m; ext z
        rw [chain_mem_iff_exists_layer hmono h0 m.succ z]
        simp only [Set.mem_iUnion, Fin.val_succ]
        exact ⟨fun ⟨j, hjle, hzj⟩ ↦ ⟨j, Nat.lt_succ_of_le hjle, hzj⟩,
          fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, Nat.lt_succ_iff.mp hjlt, hzj⟩⟩
      have hchain_lt : ∀ m : Fin k,
          (⋃ j < m, chain j.succ \ chain j.castSucc) = chain m.castSucc := by
        intro m; ext z
        rw [chain_mem_iff_exists_layer hmono h0 m.castSucc z]
        simp only [Set.mem_iUnion, Fin.val_castSucc]
        exact ⟨fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, hjlt, hzj⟩,
          fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, hjlt, hzj⟩⟩
      rw [hchain_le i, hchain_lt i]
      exact hstep i x hx y hy
  · rintro ⟨hk, level, hF, hne, hdisj, hpart⟩
    let chain : Fin (k + 1) → Set L :=
      fun i ↦ ⋃ j : Fin k, if (j : ℕ) < (i : ℕ) then level j else ∅
    have hchain_mem : ∀ (i : Fin (k + 1)) (x : L),
        x ∈ chain i ↔ ∃ j : Fin k, (j : ℕ) < (i : ℕ) ∧ x ∈ level j := by
      intro i x
      simp only [chain, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with hlt
        · exact ⟨j, hlt, hj⟩
        · exact False.elim hj
      · rintro ⟨j, hlt, hx⟩
        exact ⟨j, by simp [hlt, hx]⟩
    have hlayer : ∀ m : Fin k, chain m.succ \ chain m.castSucc = level m := by
      intro m; ext x
      rw [Set.mem_sdiff, hchain_mem, hchain_mem]
      constructor
      · rintro ⟨⟨j, hjlt, hxj⟩, hnot⟩
        have hjm : (j : ℕ) = (m : ℕ) := by
          change (j : ℕ) < (m : ℕ) + 1 at hjlt
          by_contra hne_jm
          exact hnot ⟨j, by change (j : ℕ) < (m : ℕ); omega, hxj⟩
        simpa [Fin.ext hjm] using hxj
      · intro hxm
        refine ⟨⟨m, by simp, hxm⟩, ?_⟩
        rintro ⟨j, hjlt, hxj⟩
        exact Set.disjoint_left.mp (hdisj (Fin.ne_of_lt hjlt)) hxj hxm
    refine ⟨hk, chain, ?_, ?_, ?_, ?_⟩
    · ext x; rw [hchain_mem]; simp
    · ext x; rw [hF, hchain_mem]; simp [Fin.val_last]
    · intro a b hab
      have hsub : chain a ⊆ chain b := by
        intro x hx; rw [hchain_mem] at hx ⊢
        rcases hx with ⟨j, hjlt, hxj⟩; exact ⟨j, lt_trans hjlt hab, hxj⟩
      refine lt_of_le_of_ne hsub ?_
      intro heq
      let ja : Fin k := ⟨(a : ℕ), by
        have hb : (b : ℕ) ≤ k := Fin.is_le b
        have hab' : (a : ℕ) < (b : ℕ) := hab
        omega⟩
      rcases hne ja with ⟨x, hx⟩
      have hxa : x ∈ chain a := heq ▸ (hchain_mem b x).mpr ⟨ja, hab, hx⟩
      rcases (hchain_mem a x).mp hxa with ⟨j, hjlt, hxj⟩
      have hne_j : j ≠ ja := fun h ↦ by subst h; exact lt_irrefl _ hjlt
      exact Set.disjoint_left.mp (hdisj hne_j) hxj hx
    · intro i x hx y hy
      rw [hlayer i] at hx hy
      have hle_eq : (⋃ j ≤ i, level j) = chain i.succ := by
        ext z; rw [hchain_mem]; simp only [Set.mem_iUnion, Fin.val_succ]
        exact ⟨fun ⟨j, hjle, hzj⟩ ↦ ⟨j, Nat.lt_succ_of_le hjle, hzj⟩,
          fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, Nat.lt_succ_iff.mp hjlt, hzj⟩⟩
      have hlt_eq : (⋃ j < i, level j) = chain i.castSucc := by
        ext z; rw [hchain_mem]; simp only [Set.mem_iUnion, Fin.val_castSucc]
        exact ⟨fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, hjlt, hzj⟩,
          fun ⟨j, hjlt, hzj⟩ ↦ ⟨j, hjlt, hzj⟩⟩
      have hi := hpart i x hx y hy
      rw [hle_eq, hlt_eq] at hi
      exact hi

/-- A family `F : Set L` is a `1`-hierarchical lattice if and only if it is a nonempty
sublattice of `L`. -/
theorem isKHierarchicalLattice_one_iff [Lattice L] (F : Set L) :
    IsKHierarchicalLattice 1 F ↔ F.Nonempty ∧ IsSublattice F := by
  constructor
  · rintro ⟨_, chain, h0, hlast, hmono, hstep⟩
    have h0sub : chain 0 ⊂ chain 1 := hmono (by decide)
    have h1eq : chain 1 = F := by simpa [Fin.last] using hlast
    have hFne : F.Nonempty := by
      rw [h0] at h0sub; rw [← h1eq]
      exact Set.nonempty_iff_ne_empty.mpr h0sub.ne.symm
    have hstep_mem : ∀ x ∈ F, ∀ y ∈ F, x ⊔ y ∈ F ∧ x ⊓ y ∈ F := by
      intro x hx y hy
      have hstep0 := hstep 0
      have h0_eq : chain (0 : Fin 1).castSucc = ∅ := h0
      have h1_eq : chain (0 : Fin 1).succ = F := hlast
      have hx' : x ∈ chain (0 : Fin 1).succ \ chain (0 : Fin 1).castSucc := by
        rw [h1_eq, h0_eq]; exact ⟨hx, False.elim⟩
      have hy' : y ∈ chain (0 : Fin 1).succ \ chain (0 : Fin 1).castSucc := by
        rw [h1_eq, h0_eq]; exact ⟨hy, False.elim⟩
      rcases hstep0 x hx' y hy' with ⟨hsup, hinf⟩ | hsup | hinf
      · rw [h1_eq] at hsup hinf; exact ⟨hsup, hinf⟩
      · rw [h0_eq] at hsup; exact False.elim hsup
      · rw [h0_eq] at hinf; exact False.elim hinf
    exact ⟨hFne, ⟨fun x hx y hy ↦ (hstep_mem x hx y hy).1,
      fun x hx y hy ↦ (hstep_mem x hx y hy).2⟩⟩
  · rintro ⟨hFne, hsub⟩
    let chain : Fin 2 → Set L := fun i ↦ if i = 0 then ∅ else F
    have hchain0 : chain 0 = ∅ := rfl
    have hchain1 : chain 1 = F := ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
    refine ⟨le_rfl, chain, hchain0, hchain1, ?_, ?_⟩
    · intro a b hab
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      have hab' : a < b := hab
      have ha0 : a = 0 := by omega
      have hb1 : b = 1 := by omega
      subst ha0 hb1
      change chain 0 ⊂ chain 1
      rw [hchain0, hchain1]
      exact Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset F, hFne.ne_empty.symm⟩
    · intro i x hx y hy
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hx_mem : x ∈ F := by change x ∈ chain 1 \ chain 0 at hx; rw [hchain1] at hx; exact hx.1
      have hy_mem : y ∈ F := by change y ∈ chain 1 \ chain 0 at hy; rw [hchain1] at hy; exact hy.1
      change (x ⊔ y ∈ chain 1 ∧ x ⊓ y ∈ chain 1) ∨ x ⊔ y ∈ chain 0 ∨ x ⊓ y ∈ chain 0
      rw [hchain1]
      exact Or.inl ⟨hsub.supClosed hx_mem hy_mem, hsub.infClosed hx_mem hy_mem⟩

/-- Forward equivalence: for any `(Qh)`-submodular function `f : L → P` on a finite lattice `L`
and `1 ≤ k ≤ numValues f`, the `k`-th sublevel family `sublevelFamily f k` is a `k`-hierarchical
lattice. -/
theorem IsQhSubmodular.isKHierarchicalLattice_sublevelFamily [Lattice L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQhSubmodular f) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ numValues f) :
    IsKHierarchicalLattice k (sublevelFamily f k) := by
  let chain : Fin (k + 1) → Set L := fun i ↦ sublevelFamily f (i : ℕ)
  refine ⟨hk1, chain, sublevelFamily_zero f, by simp [chain], ?_, ?_⟩
  · intro a b hab
    exact sublevelFamily_strictMonoOn f (by change (a : ℕ) ≤ numValues f; omega)
      (by change (b : ℕ) ≤ numValues f; omega) hab
  · intro i x hx y hy
    have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
    have hip : (i : ℕ) + 1 ≤ numValues f := by omega
    have hx' : x ∈ sublevelFamily f ((i : ℕ) + 1) \ sublevelFamily f (((i : ℕ) + 1) - 1) := by
      simpa [chain] using hx
    have hy' : y ∈ sublevelFamily f ((i : ℕ) + 1) \ sublevelFamily f (((i : ℕ) + 1) - 1) := by
      simpa [chain] using hy
    have hfx : f x = sortedValue f ⟨(i : ℕ), by omega⟩ :=
      (mem_sublevelFamily_sdiff_iff f hi1 hip x).mp hx'
    have hfy : f y = sortedValue f ⟨(i : ℕ), by omega⟩ :=
      (mem_sublevelFamily_sdiff_iff f hi1 hip y).mp hy'
    rcases hf.apply (hfx.trans hfy.symm) with ⟨hsup, hinf⟩ | hsup | hinf
    · refine Or.inl ⟨?_, ?_⟩
      · exact (mem_sublevelFamily_iff_le f hi1 hip (x ⊔ y)).mpr (le_of_eq (hsup.trans hfx))
      · exact (mem_sublevelFamily_iff_le f hi1 hip (x ⊓ y)).mpr (le_of_eq (hinf.trans hfx))
    · refine Or.inr (Or.inl ?_)
      have hsup' : f (x ⊔ y) < sortedValue f ⟨(i : ℕ), by omega⟩ := hfx ▸ hsup
      rcases exists_apply_eq_sortedValue f (x ⊔ y) with ⟨j, hj⟩
      rw [hj] at hsup'
      exact ⟨j, (sortedValue_strictMono f).lt_iff_lt.mp hsup', le_of_eq hj⟩
    · refine Or.inr (Or.inr ?_)
      have hinf' : f (x ⊓ y) < sortedValue f ⟨(i : ℕ), by omega⟩ := hfx ▸ hinf
      rcases exists_apply_eq_sortedValue f (x ⊓ y) with ⟨j, hj⟩
      rw [hj] at hinf'
      exact ⟨j, (sortedValue_strictMono f).lt_iff_lt.mp hinf', le_of_eq hj⟩

/-- Specialization of `IsQhSubmodular.isKHierarchicalLattice_sublevelFamily` to set functions on
`Finset E`. -/
theorem IsQhSubmodular.isKHierarchicalLattice_sublevelFamily_finset [Finite E]
    [DecidableEq E] [LinearOrder P] {f : Finset E → P} (hf : IsQhSubmodular f) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ numValues f) :
    IsKHierarchicalLattice k (sublevelFamily f k) :=
  hf.isKHierarchicalLattice_sublevelFamily hk1 hkp

/-- The minimum-value level set `sublevelFamily f 1` of any `(Qh)`-submodular function on a
nonempty finite lattice is a nonempty sublattice. -/
theorem IsQhSubmodular.isSublattice_sublevelFamily_one [Lattice L] [Finite L] [Nonempty L]
    [LinearOrder P] {f : L → P} (hf : IsQhSubmodular f) :
    (sublevelFamily f 1).Nonempty ∧ IsSublattice (sublevelFamily f 1) :=
  (isKHierarchicalLattice_one_iff _).mp
    (hf.isKHierarchicalLattice_sublevelFamily le_rfl (numValues_pos f))

/-- Given a chain `chain : Fin (k + 1) → Set L`, assign to `x : L` the least layer index `i < k`
with `x ∈ chain i.succ`, or `k` if `x ∉ chain (Fin.last k)`. -/
noncomputable def hierarchicalRankFn {L : Type*} {k : ℕ}
    (chain : Fin (k + 1) → Set L) (x : L) : ℕ :=
  let instDec : DecidablePred (fun i : Fin k ↦ x ∈ chain i.succ) :=
    fun _ ↦ Classical.propDecidable _
  if h : ∃ i : Fin k, x ∈ chain i.succ then
    (@Fin.find k (fun i : Fin k ↦ x ∈ chain i.succ) instDec h : ℕ)
  else k

private lemma hierarchicalRankFn_spec {L : Type*} {k : ℕ}
    {chain : Fin (k + 1) → Set L} (h0 : chain 0 = ∅) (hmono : StrictMono chain) (x : L) :
    (hierarchicalRankFn chain x = k ∧ x ∉ chain (Fin.last k)) ∨
      (∃ i : Fin k, hierarchicalRankFn chain x = (i : ℕ) ∧
        x ∈ chain i.succ \ chain i.castSucc) := by
  unfold hierarchicalRankFn
  split_ifs with h
  · let instDec : DecidablePred (fun j : Fin k ↦ x ∈ chain j.succ) :=
      fun _ ↦ Classical.propDecidable _
    let i : Fin k := @Fin.find k (fun j : Fin k ↦ x ∈ chain j.succ) instDec h
    have hmem : x ∈ chain i.succ := @Fin.find_spec k (fun j : Fin k ↦ x ∈ chain j.succ) instDec h
    have hmin : ∀ {j : Fin k}, j < i → x ∉ chain j.succ :=
      fun hj ↦ @Fin.find_min k (fun j : Fin k ↦ x ∈ chain j.succ) instDec h _ hj
    refine Or.inr ⟨i, rfl, hmem, ?_⟩
    intro hprev
    rcases Nat.eq_zero_or_pos (i : ℕ) with hzero | hpos
    · have hcast0 : i.castSucc = 0 := Fin.ext (by simp [hzero])
      have hx0 : x ∈ chain 0 := hcast0 ▸ hprev
      rw [h0] at hx0
      exact hx0
    · let i' : Fin k := ⟨(i : ℕ) - 1, by omega⟩
      have hi'_lt : i' < i := by change (i : ℕ) - 1 < (i : ℕ); omega
      have hsucc : i'.succ = i.castSucc := Fin.ext (by simp [i']; omega)
      exact absurd (hsucc ▸ hprev) (hmin hi'_lt)
  · refine Or.inl ⟨rfl, ?_⟩
    intro hlast
    rw [chain_mem_iff_exists_layer hmono h0 (Fin.last k) x] at hlast
    rcases hlast with ⟨j, _, hxj⟩
    exact h ⟨j, hxj.1⟩

/-- Every `k`-hierarchical lattice `F : Set L` arises as `sublevelFamily f k` for an explicitly
constructed `(Qh)`-submodular function `f : L → ℕ`. -/
theorem exists_isQhSubmodular_of_isKHierarchicalLattice [Lattice L] [Finite L]
    {k : ℕ} {F : Set L} (hF : IsKHierarchicalLattice k F) :
    ∃ f : L → ℕ, IsQhSubmodular f ∧ k ≤ numValues f ∧ sublevelFamily f k = F := by
  rcases hF with ⟨hk1, chain, h0, hlast, hmono, hstep⟩
  let f : L → ℕ := hierarchicalRankFn chain
  have hspec : ∀ x : L,
      (f x = k ∧ x ∉ chain (Fin.last k)) ∨
        (∃ i : Fin k, f x = (i : ℕ) ∧ x ∈ chain i.succ \ chain i.castSucc) :=
    hierarchicalRankFn_spec h0 hmono
  have hle_k : ∀ z : L, f z ≤ k := by
    intro z; rcases hspec z with ⟨hz, _⟩ | ⟨j, hj, _⟩
    · exact le_of_eq hz
    · rw [hj]; exact Nat.le_of_lt j.isLt
  have hcast_le_last : ∀ i : Fin k, i.castSucc ≤ Fin.last k := fun i ↦ Fin.le_last _
  have hsucc_le_last : ∀ i : Fin k, i.succ ≤ Fin.last k := fun i ↦ Fin.le_last _
  have hqh : IsQhSubmodular f := by
    intro x y hxy
    rcases hspec x with ⟨hxk, _⟩ | ⟨ix, hfx, hxmem⟩
    · rcases hspec y with ⟨_, _⟩ | ⟨iy, hfy, _⟩
      · have hsup_le : f (x ⊔ y) ≤ f x := (hle_k (x ⊔ y)).trans_eq hxk.symm
        have hinf_le : f (x ⊓ y) ≤ f x := (hle_k (x ⊓ y)).trans_eq hxk.symm
        rcases eq_or_lt_of_le hsup_le with hsupEq | hsupLt
        · rcases eq_or_lt_of_le hinf_le with hinfEq | hinfLt
          · exact Or.inl ⟨hsupEq, hinfEq⟩
          · exact Or.inr (Or.inr hinfLt)
        · exact Or.inr (Or.inl hsupLt)
      · exfalso
        have hlt : f y < k := by rw [hfy]; exact iy.isLt
        rw [← hxy, hxk] at hlt; exact lt_irrefl k hlt
    · rcases hspec y with ⟨hyk, _⟩ | ⟨iy, hfy, hymem⟩
      · exfalso
        have hlt : f x < k := by rw [hfx]; exact ix.isLt
        rw [hxy, hyk] at hlt; exact lt_irrefl k hlt
      · have hieq : ix = iy := Fin.ext (by rw [← hfx, ← hfy, hxy])
        subst hieq
        rcases hstep ix x hxmem y hymem with ⟨hsup_in, hinf_in⟩ | hsup_prev | hinf_prev
        · have hle_of_mem : ∀ z : L, z ∈ chain ix.succ → f z ≤ (ix : ℕ) := by
            intro z hz
            rcases hspec z with ⟨_, hznot⟩ | ⟨iz, hfz, hzmem⟩
            · exact False.elim (hznot (hmono.monotone (hsucc_le_last ix) hz))
            · have hiz_le : (iz : ℕ) ≤ (ix : ℕ) := by
                by_contra hgt
                have hle : ix.succ ≤ iz.castSucc :=
                  Fin.succ_le_castSucc_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
                exact hzmem.2 (hmono.monotone hle hz)
              rw [hfz]; exact hiz_le
          have hsup_le : f (x ⊔ y) ≤ f x := (hle_of_mem _ hsup_in).trans_eq hfx.symm
          have hinf_le : f (x ⊓ y) ≤ f x := (hle_of_mem _ hinf_in).trans_eq hfx.symm
          rcases eq_or_lt_of_le hsup_le with hsupEq | hsupLt
          · rcases eq_or_lt_of_le hinf_le with hinfEq | hinfLt
            · exact Or.inl ⟨hsupEq, hinfEq⟩
            · exact Or.inr (Or.inr hinfLt)
          · exact Or.inr (Or.inl hsupLt)
        · refine Or.inr (Or.inl ?_)
          rcases hspec (x ⊔ y) with ⟨_, hznot⟩ | ⟨iz, hfz, hzmem⟩
          · exact False.elim (hznot (hmono.monotone (hcast_le_last ix) hsup_prev))
          · have hlt : (iz : ℕ) < (ix : ℕ) := by
              by_contra hge
              exact hzmem.2 (hmono.monotone (Fin.mk_le_mk.mpr (by omega)) hsup_prev)
            rw [hfz, hfx]; exact hlt
        · refine Or.inr (Or.inr ?_)
          rcases hspec (x ⊓ y) with ⟨_, hznot⟩ | ⟨iz, hfz, hzmem⟩
          · exact False.elim (hznot (hmono.monotone (hcast_le_last ix) hinf_prev))
          · have hlt : (iz : ℕ) < (ix : ℕ) := by
              by_contra hge
              exact hzmem.2 (hmono.monotone (Fin.mk_le_mk.mpr (by omega)) hinf_prev)
            rw [hfz, hfx]; exact hlt
  have himage_lt : ∀ i : Fin k, (i : ℕ) ∈ valueFinset f := by
    intro i
    rcases nonempty_sdiff_of_ssubset (hmono Fin.castSucc_lt_succ) with ⟨x, hx⟩
    have hfx : f x = (i : ℕ) := by
      rcases hspec x with ⟨_, hxnot⟩ | ⟨ix, hfx, hxmem⟩
      · exact False.elim (hxnot (hmono.monotone (hsucc_le_last i) hx.1))
      · have hieq : ix = i := by
          rcases lt_trichotomy ix i with hlt | rfl | hgt
          · exact False.elim (hx.2 (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt) hxmem.1))
          · rfl
          · exact False.elim (hxmem.2 (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt) hx.1))
        rw [hfx, hieq]
    exact (mem_valueFinset_iff f (i : ℕ)).mpr ⟨x, hfx⟩
  have hkp : k ≤ numValues f := by
    have hsub : Finset.image (fun i : Fin k ↦ (i : ℕ)) Finset.univ ⊆ valueFinset f := by
      intro n hn; rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩; exact himage_lt i
    have hcard : (Finset.image (fun i : Fin k ↦ (i : ℕ)) Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ Finset.card_le_card hsub
  have hsorted_lt : ∀ i : Fin k,
      sortedValue f ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkp⟩ = (i : ℕ) := by
    intro i
    have hle : (i : ℕ) ≤ sortedValue f ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkp⟩ := by
      have hbound : ∀ m : ℕ, ∀ hm : m < k, m ≤ sortedValue f ⟨m, lt_of_lt_of_le hm hkp⟩ := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m' ih =>
          intro hm
          have ihm := ih (Nat.lt_of_succ_lt hm)
          have hlt := sortedValue_strictMono f
            (a := ⟨m', lt_of_lt_of_le (Nat.lt_of_succ_lt hm) hkp⟩)
            (b := ⟨m' + 1, lt_of_lt_of_le hm hkp⟩) (by simp)
          omega
      exact hbound (i : ℕ) i.isLt
    have hge : sortedValue f ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkp⟩ ≤ (i : ℕ) := by
      by_contra hgt
      have hlt : (i : ℕ) < sortedValue f ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkp⟩ :=
        lt_of_not_ge hgt
      rcases (mem_range_sortedValue_iff f (i : ℕ)).mpr (himage_lt i) with ⟨j, hj⟩
      have hjlt : (j : ℕ) < (i : ℕ) := by
        have hlt' : sortedValue f j < sortedValue f ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkp⟩ := by
          simpa [hj] using hlt
        exact (sortedValue_strictMono f).lt_iff_lt.mp hlt'
      have hsub_inj : Finset.image (fun m : Fin (i : ℕ) ↦ (m : ℕ)) Finset.univ ⊆
          Finset.image (fun m : Fin (j : ℕ) ↦ sortedValue f ⟨m.1, lt_trans m.isLt j.isLt⟩)
            Finset.univ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        rcases (mem_range_sortedValue_iff f (m : ℕ)).mpr
            (himage_lt ⟨m, lt_trans m.isLt i.isLt⟩) with ⟨jm, hjm⟩
        have hjm_lt : (jm : ℕ) < (j : ℕ) := by
          have hlt_m : sortedValue f jm < sortedValue f j := by rw [hjm, hj]; exact m.isLt
          exact (sortedValue_strictMono f).lt_iff_lt.mp hlt_m
        exact Finset.mem_image.mpr ⟨⟨jm, hjm_lt⟩, Finset.mem_univ _, hjm⟩
      have hcard_le := Finset.card_le_card hsub_inj
      have hcardL : (Finset.image (fun m : Fin (i : ℕ) ↦ (m : ℕ)) Finset.univ).card =
          (i : ℕ) := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]
      have hcardR :
          (Finset.image (fun m : Fin (j : ℕ) ↦ sortedValue f ⟨m.1, lt_trans m.isLt j.isLt⟩)
            Finset.univ).card ≤ (j : ℕ) :=
        Finset.card_image_le.trans_eq (by simp)
      omega
    exact le_antisymm hge hle
  have hsublevel : sublevelFamily f k = F := by
    ext x
    rw [mem_sublevelFamily_iff_le f hk1 hkp x]
    have hlast_sorted : sortedValue f ⟨k - 1, by omega⟩ = k - 1 := by
      simpa using hsorted_lt ⟨k - 1, by omega⟩
    rw [hlast_sorted]
    rcases hspec x with ⟨hxk, hxnot⟩ | ⟨ix, hfx, hxmem⟩
    · constructor
      · intro hle; rw [hxk] at hle; omega
      · intro hxF; rw [← hlast] at hxF; exact False.elim (hxnot hxF)
    · constructor
      · intro _; rw [← hlast]; exact hmono.monotone (hsucc_le_last ix) hxmem.1
      · intro _; rw [hfx]; exact Nat.le_pred_of_lt ix.isLt
  exact ⟨f, hqh, hkp, hsublevel⟩

/-- Bidirectional equivalence between `k`-hierarchical lattices and `k`-th sublevel families of
`(Qh)`-submodular functions on any finite lattice `L`. -/
theorem isKHierarchicalLattice_iff_exists_sublevelFamily [Lattice L] [Finite L]
    {k : ℕ} (hk1 : 1 ≤ k) (F : Set L) :
    IsKHierarchicalLattice k F ↔
      ∃ f : L → ℕ, IsQhSubmodular f ∧ k ≤ numValues f ∧ sublevelFamily f k = F :=
  ⟨exists_isQhSubmodular_of_isKHierarchicalLattice,
    fun ⟨_, hqh, hkp, hF⟩ ↦ hF ▸ hqh.isKHierarchicalLattice_sublevelFamily hk1 hkp⟩

end HierarchicalLattices

end Papers.arxiv_2602_16203


