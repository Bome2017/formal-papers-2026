module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima, Jorge Vielma, "The Markov
   Accessibility Topology and its Probabilistic Structure", arXiv:2610.10591 (v1),
   https://arxiv.org/abs/2610.10591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import TauCeti.Probability.Kernel.ClosedClass.Basic

import Mathlib.Data.Fin.Basic

/-!
# Preliminaries on Markov Chains and Alexandroff Spaces

This module formalizes Section 2 of Lourival Lima and Jorge Vielma, *The Markov Accessibility
Topology and its Probabilistic Structure* (`arXiv:2610.10591v1`), bridging the paper's notions to
canonical `Mathlib` and `TauCeti` carriers:

1. **Markov chain reachability and absorbing sets (Section 2.1)**:
   - Preorder `reachesPreorder κ` induced by `ProbabilityTheory.Kernel.Reaches` (Definition 2.1).
   - Equivalence relation `communicatesSetoid κ` induced by `ProbabilityTheory.Kernel.Communicates`
     (Definition 2.2).
   - Absorbing states `IsAbsorbingState κ x` (Definition 2.4) and absorbing subsets
     `IsAbsorbingSet κ C` (Definition 2.5), together with their equivalence to
     `ProbabilityTheory.Kernel.IsClosedSet` for Markov kernels.
2. **Alexandroff spaces and the specialization preorder (Section 2.2)**:
   - Minimal open neighborhoods `minimalAlexandroffOpen τ x` in an `AlexandrovDiscrete` space and
     their basis property (Proposition 2.7).
   - Specialization preorder `specLe τ` and `specPreorder τ` (Definition 2.8).
   - Counterexample `not_closure_singleton_eq_specLe_setOf` on `Fin 2` and sharp characterization
     `closure_singleton_eq_specLe_setOf` (Proposition 2.9).
   - Bijective correspondence `alexandroffPreorderEquiv` between Alexandroff topologies on `X`
     and preorders on `X` via downward-closed subsets (Theorem 2.10).

## Main declarations

* `Papers.arxiv_2610_10591.reachesPreorder`, `Papers.arxiv_2610_10591.communicatesSetoid`.
* `Papers.arxiv_2610_10591.IsAbsorbingState`, `Papers.arxiv_2610_10591.IsAbsorbingSet`,
  `Papers.arxiv_2610_10591.isAbsorbingSet_iff_isClosedSet`.
* `Papers.arxiv_2610_10591.minimalAlexandroffOpen`,
  `Papers.arxiv_2610_10591.isTopologicalBasis_minimalAlexandroffOpen`.
* `Papers.arxiv_2610_10591.specLe`, `Papers.arxiv_2610_10591.specPreorder`,
  `Papers.arxiv_2610_10591.not_closure_singleton_eq_specLe_setOf`,
  `Papers.arxiv_2610_10591.closure_singleton_eq_specLe_setOf`,
  `Papers.arxiv_2610_10591.alexandroffPreorderEquiv`.

## Source correspondence

* `main.tex` (`arXiv:2610.10591v1`, Section 2, lines 84–293).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2610_10591

/-! ### 1. Markov chain accessibility, communication, and absorbing sets -/

section MarkovPrelims

variable {X : Type*} [MeasurableSpace X]

/-- The accessibility preorder on the state space `X` induced by the transition kernel `κ`
(Definition 2.1 of `arXiv:2610.10591v1`): `x ≤ y` iff `κ.Reaches x y`. -/
@[instance_reducible]
def reachesPreorder (κ : Kernel X X) : Preorder X where
  le := κ.Reaches
  le_refl := Kernel.Reaches.refl
  le_trans _ _ _ := Kernel.Reaches.trans

/-- Definitional unfolding of the accessibility preorder `reachesPreorder κ`. -/
theorem reachesPreorder_le_iff (κ : Kernel X X) (x y : X) :
    (reachesPreorder κ).le x y ↔ κ.Reaches x y :=
  Iff.rfl

/-- The communication equivalence relation on `X` induced by the transition kernel `κ`
(Definition 2.2 of `arXiv:2610.10591v1`): `x ≈ y` iff `κ.Communicates x y`. -/
def communicatesSetoid (κ : Kernel X X) : Setoid X where
  r := κ.Communicates
  iseqv := Kernel.communicates_equivalence

/-- Definitional unfolding of `communicatesSetoid κ`. -/
theorem communicatesSetoid_rel_iff (κ : Kernel X X) (x y : X) :
    (communicatesSetoid κ).r x y ↔ κ.Communicates x y :=
  Iff.rfl

/-- A state `x : X` is absorbing for a transition kernel `κ` if `κ x {x} = 1`
(Definition 2.4 of `arXiv:2610.10591v1`). -/
def IsAbsorbingState (κ : Kernel X X) (x : X) : Prop :=
  κ x {x} = 1

/-- Definitional equality for `IsAbsorbingState`. -/
theorem isAbsorbingState_def (κ : Kernel X X) (x : X) :
    IsAbsorbingState κ x = (κ x {x} = 1) :=
  rfl

/-- Unfolding lemma for `IsAbsorbingState`. -/
@[simp, grind =]
theorem isAbsorbingState_iff (κ : Kernel X X) (x : X) :
    IsAbsorbingState κ x ↔ κ x {x} = 1 :=
  Iff.rfl

/-- A subset `C : Set X` is absorbing for a transition kernel `κ` if `κ x C = 1` for every `x ∈ C`
(Definition 2.5 of `arXiv:2610.10591v1`). -/
def IsAbsorbingSet (κ : Kernel X X) (C : Set X) : Prop :=
  ∀ x ∈ C, κ x C = 1

/-- Definitional equality for `IsAbsorbingSet`. -/
theorem isAbsorbingSet_def (κ : Kernel X X) (C : Set X) :
    IsAbsorbingSet κ C = (∀ x ∈ C, κ x C = 1) :=
  rfl

/-- Unfolding lemma for `IsAbsorbingSet`. -/
@[simp, grind =]
theorem isAbsorbingSet_iff (κ : Kernel X X) (C : Set X) :
    IsAbsorbingSet κ C ↔ ∀ x ∈ C, κ x C = 1 :=
  Iff.rfl

/-- A state `x` is absorbing iff the singleton `{x}` is an absorbing subset. -/
theorem isAbsorbingState_iff_isAbsorbingSet_singleton (κ : Kernel X X) (x : X) :
    IsAbsorbingState κ x ↔ IsAbsorbingSet κ {x} := by
  simp [IsAbsorbingState, IsAbsorbingSet]

/-- For a Markov kernel `κ` and a measurable set `C`, being absorbing is equivalent to
`Kernel.IsClosedSet κ C`. -/
theorem isAbsorbingSet_iff_isClosedSet {κ : Kernel X X} [IsMarkovKernel κ]
    {C : Set X} (hC : MeasurableSet C) :
    IsAbsorbingSet κ C ↔ κ.IsClosedSet C :=
  (Kernel.isClosedSet_iff_forall_apply_eq_one hC).symm

end MarkovPrelims

/-! ### 2. Alexandroff spaces, specialization preorder, and preorder correspondence -/

section AlexandroffPrelims

variable {X : Type*}

/-- The smallest open set containing `x` in an Alexandroff space `(X, τ)`, defined as
`⋂₀ {U : Set X | IsOpen[τ] U ∧ x ∈ U}` (Proposition 2.7 of `arXiv:2610.10591v1`). -/
def minimalAlexandroffOpen (τ : TopologicalSpace X) (x : X) : Set X :=
  ⋂₀ {U : Set X | IsOpen[τ] U ∧ x ∈ U}

/-- Membership in `minimalAlexandroffOpen τ x` holds iff every `τ`-open set containing `x` also
contains `y`. -/
theorem mem_minimalAlexandroffOpen_iff (τ : TopologicalSpace X) (x y : X) :
    y ∈ minimalAlexandroffOpen τ x ↔ ∀ U : Set X, IsOpen[τ] U → x ∈ U → y ∈ U := by
  simp [minimalAlexandroffOpen]

/-- In an `AlexandrovDiscrete` space `(X, τ)`, `minimalAlexandroffOpen τ x` is `τ`-open. -/
theorem isOpen_minimalAlexandroffOpen (τ : TopologicalSpace X) [@AlexandrovDiscrete X τ] (x : X) :
    IsOpen[τ] (minimalAlexandroffOpen τ x) :=
  @isOpen_sInter X τ _ _ fun _ hU => hU.1

/-- Every point `x` belongs to `minimalAlexandroffOpen τ x`. -/
theorem mem_minimalAlexandroffOpen_self (τ : TopologicalSpace X) (x : X) :
    x ∈ minimalAlexandroffOpen τ x := by
  simp [minimalAlexandroffOpen]

/-- `minimalAlexandroffOpen τ x` is contained in every `τ`-open set containing `x`. -/
theorem minimalAlexandroffOpen_subset_of_isOpen (τ : TopologicalSpace X)
    {U : Set X} (hU : IsOpen[τ] U) {x : X} (hx : x ∈ U) :
    minimalAlexandroffOpen τ x ⊆ U :=
  sInter_subset_of_mem ⟨hU, hx⟩

/-- In an `AlexandrovDiscrete` space, `minimalAlexandroffOpen τ x` coincides with Mathlib's
neighborhoods kernel `@nhdsKer X τ {x}`. -/
theorem minimalAlexandroffOpen_eq_nhdsKer (τ : TopologicalSpace X) (x : X) :
    minimalAlexandroffOpen τ x = @nhdsKer X τ {x} := by
  ext y
  rw [mem_minimalAlexandroffOpen_iff, @mem_nhdsKer_iff_specializes X τ]
  simp only [mem_singleton_iff, exists_eq_left, @specializes_iff_forall_open X τ]

/-- In an `AlexandrovDiscrete` space `(X, τ)`, the collection `{minimalAlexandroffOpen τ x : x ∈ X}`
forms a topological basis for `τ` (Proposition 2.7 of `arXiv:2610.10591v1`). -/
theorem isTopologicalBasis_minimalAlexandroffOpen (τ : TopologicalSpace X)
    [@AlexandrovDiscrete X τ] :
    @IsTopologicalBasis X τ (Set.range (minimalAlexandroffOpen τ)) := by
  refine @isTopologicalBasis_of_isOpen_of_nhds X τ _ ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact isOpen_minimalAlexandroffOpen τ x
  · intro x U hx hU
    exact ⟨minimalAlexandroffOpen τ x, ⟨x, rfl⟩, mem_minimalAlexandroffOpen_self τ x,
      minimalAlexandroffOpen_subset_of_isOpen τ hU hx⟩

/-- The specialization preorder `x ≤_τ y` on `(X, τ)` in the convention of Definition 2.8 of
`arXiv:2610.10591v1`: every `τ`-open set containing `x` also contains `y`. -/
def specLe (τ : TopologicalSpace X) (x y : X) : Prop :=
  ∀ U : Set X, IsOpen[τ] U → x ∈ U → y ∈ U

/-- `specLe τ x y` holds iff `y` specializes to `x` in Mathlib's `Specializes` convention. -/
theorem specLe_iff_specializes (τ : TopologicalSpace X) (x y : X) :
    specLe τ x y ↔ @Specializes X τ y x :=
  (@specializes_iff_forall_open X τ y x).symm

/-- `specLe τ` defines a preorder on `X` (Definition 2.8 of `arXiv:2610.10591v1`). -/
@[instance_reducible]
def specPreorder (τ : TopologicalSpace X) : Preorder X where
  le := specLe τ
  le_refl _ _ _ hx := hx
  le_trans _ _ _ hxy hyz U hU hx := hyz U hU (hxy U hU hx)

/-- The minimal open set `minimalAlexandroffOpen τ x` equals `{y : X | specLe τ x y}`. -/
theorem minimalAlexandroffOpen_eq_specLe_setOf (τ : TopologicalSpace X) (x : X) :
    minimalAlexandroffOpen τ x = {y : X | specLe τ x y} := by
  ext y
  exact mem_minimalAlexandroffOpen_iff τ x y

/-- Sharp characterization of singleton closures (repairing Proposition 2.9 of
`arXiv:2610.10591v1`): for any topological space `(X, τ)` and `x : X`,
`closure {x} = {y : X | specLe τ y x}`. -/
theorem closure_singleton_eq_specLe_setOf (τ : TopologicalSpace X) (x : X) :
    @closure X τ {x} = {y : X | specLe τ y x} := by
  ext y
  change y ∈ @closure X τ {x} ↔ specLe τ y x
  rw [specLe_iff_specializes, @specializes_iff_mem_closure X τ]

/-- Counterexample to Proposition 2.9 of `arXiv:2610.10591v1` as stated: on `Fin 2` with the
Alexandroff topology `{∅, {0}, univ}`, `closure {0} = univ`, whereas `{y | specLe τ 0 y} = {0}`. -/
theorem not_closure_singleton_eq_specLe_setOf :
    ∃ (τ : TopologicalSpace (Fin 2)) (_ : @AlexandrovDiscrete (Fin 2) τ) (x : Fin 2),
      @closure (Fin 2) τ {x} ≠ {y : Fin 2 | specLe τ x y} := by
  let p : Preorder (Fin 2) := inferInstance
  let τ : TopologicalSpace (Fin 2) := @Topology.lowerSet (Fin 2) p
  have hAlex : @AlexandrovDiscrete (Fin 2) τ :=
    @Topology.IsLowerSet.toAlexandrovDiscrete (Fin 2) p τ ⟨rfl⟩
  refine ⟨τ, hAlex, 0, ?_⟩
  intro hEq
  have h1_mem : (1 : Fin 2) ∈ @closure (Fin 2) τ {(0 : Fin 2)} := by
    rw [closure_singleton_eq_specLe_setOf, mem_ofPred_eq]
    intro U hU h1U
    exact hU (show (0 : Fin 2) ≤ 1 by decide) h1U
  rw [hEq, mem_ofPred_eq] at h1_mem
  have h0_open : IsOpen[τ] {(0 : Fin 2)} := by
    intro a b hab hb
    simp only [mem_singleton_iff] at hb ⊢
    subst hb
    exact le_antisymm hab (Fin.zero_le _)
  have h10 : (1 : Fin 2) = 0 := h1_mem {(0 : Fin 2)} h0_open rfl
  exact absurd h10 (by decide)

/-- The one-to-one correspondence between Alexandroff topologies on `X` and preorders on `X`
(Theorem 2.10 of `arXiv:2610.10591v1`): a preorder `p` corresponds to `@Topology.lowerSet X p`,
whose open sets are the `p`-downward-closed subsets of `X`. -/
def alexandroffPreorderEquiv (X : Type*) :
    {τ : TopologicalSpace X // @AlexandrovDiscrete X τ} ≃ Preorder X where
  toFun := fun τ =>
    { le := fun x y => specLe τ.1 y x
      le_refl := fun _ _ _ hx => hx
      le_trans := fun _ _ _ hxy hyz U hU hz => hxy U hU (hyz U hU hz) }
  invFun := fun p =>
    ⟨@Topology.lowerSet X p,
      @AlexandrovDiscrete.mk X (@Topology.lowerSet X p)
        (fun _ hS => @isLowerSet_sInter X p.toLE _ hS)⟩
  left_inv := by
    rintro ⟨τ, hAlex⟩
    apply Subtype.ext
    ext U
    rw [@isOpen_iff_forall_specializes X τ hAlex]
    constructor
    · intro h x y hxy hyU
      exact h ((specLe_iff_specializes τ y x).mpr hxy) hyU
    · intro h y x hxy hyU
      exact h x y ((specLe_iff_specializes τ y x).mp hxy) hyU
  right_inv := fun p => by
    ext x y
    change specLe (@Topology.lowerSet X p) y x ↔ p.le x y
    constructor
    · intro h
      have hlow : @IsLowerSet X p.toLE {z : X | p.le z y} :=
        fun a b hab hb => p.le_trans b a y hab hb
      exact h {z : X | p.le z y} hlow (p.le_refl y)
    · intro hxy U hU hyU
      exact hU hxy hyU

/-- In the Alexandroff topology `@Topology.lowerSet X p` associated with a preorder `p`, open sets
are precisely the `p`-downward-closed subsets of `X` (Theorem 2.10 of `arXiv:2610.10591v1`). -/
theorem isOpen_lowerSet_iff (p : Preorder X) (U : Set X) :
    @IsOpen X (@Topology.lowerSet X p) U ↔ ∀ ⦃x y : X⦄, p.le x y → y ∈ U → x ∈ U :=
  ⟨fun h _ _ hxy hyU => h hxy hyU, fun h _ _ hxy hyU => h hxy hyU⟩

end AlexandroffPrelims

end Papers.arxiv_2610_10591
