module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima and Jorge Vielma,
   "Goldbach and Alexandroff Shake Hands", arXiv:2610.25573 (v1, 2026-10-18),
   https://arxiv.org/abs/2610.25573v1. Original paper copyright (c) 2026 Lourival Lima and Jorge
   Vielma, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties of any kind (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md. -/

public import PaperLib.Topology.TopologicalSpace.Relational.Basic

/-!
# Relational Alexandroff Topologies, Reachability, and the Global Relational Core

This module formalizes Sections 2 and 3 of Lourival Lima and Jorge Vielma,
*Goldbach and Alexandroff Shake Hands* (`arXiv:2610.25573v1`), under standard Lean axioms on top
of `PaperLib.Topology.Relational`. For an arbitrary binary relation `R : X → X → Prop` on a
carrier `X`, we package the paper's relational predecessor operator $R^*(A)$, the induced
Alexandroff topology $\tau_R$ (both via the `Topology.IsRelationalTopology R` mixin interface and on
the dedicated space synonym `GoldbachAlexandroff.RelSpace R`), finite-chain relational reachability
$x \leadsto_R y$, forward-invariance of closed sets, the singleton-closure reachability identity
$\overline{\{x\}}^{\,\tau_R} = \{y \in X : x \leadsto_R y\}$, the global relational core
$K_R(X) = \bigcap_{x \in X} \overline{\{x\}}$, and its characterization via universal reachability
and Di Maio's $wR_0$ separation axiom (`TopologicalSpace.WR0Space`).

All results hold unconditionally for arbitrary types `X : Type*`, naturally extending the paper's
standing nonemptiness conventions on $X$ and $K_R(X)$ without extra hypotheses.

## Main declarations

- **Relational predecessor operator and induced topology**:
  - `GoldbachAlexandroff.relPredecessor`, `GoldbachAlexandroff.relPredecessor_def`,
    `GoldbachAlexandroff.relPredecessor_eq_relPreimage`,
    `GoldbachAlexandroff.mem_relPredecessor_iff`, `GoldbachAlexandroff.relPredecessor_empty`,
    `GoldbachAlexandroff.relPredecessor_univ_subset`,
    `GoldbachAlexandroff.relPredecessor_singleton`, `GoldbachAlexandroff.relPredecessor_mono`,
    `GoldbachAlexandroff.relPredecessor_union`, `GoldbachAlexandroff.relPredecessor_sUnion`,
    `GoldbachAlexandroff.relPredecessor_iUnion`,
    `GoldbachAlexandroff.relPredecessor_inter_subset`,
    `GoldbachAlexandroff.relPredecessor_sInter_subset`,
    `GoldbachAlexandroff.relPredecessor_iInter_subset`.
  - `GoldbachAlexandroff.relationalTopology`,
    `GoldbachAlexandroff.relationalTopology_eq_relational`,
    `GoldbachAlexandroff.instIsRelationalTopologyRelationalTopology`,
    `GoldbachAlexandroff.isOpen_relationalTopology_iff`,
    `GoldbachAlexandroff.isOpen_iff_relPredecessor_subset`.
  - `GoldbachAlexandroff.RelSpace`, `GoldbachAlexandroff.RelSpace.toRel`,
    `GoldbachAlexandroff.RelSpace.ofRel`, `GoldbachAlexandroff.RelSpace.rel`,
    `GoldbachAlexandroff.instTopologicalSpaceRelSpace`,
    `GoldbachAlexandroff.instIsRelationalTopologyRelSpace`,
    `GoldbachAlexandroff.instIsRelationalTopologyRelSpaceRel`,
    `GoldbachAlexandroff.isOpen_relSpace_iff`.
- **Alexandroff property**:
  - `GoldbachAlexandroff.relPredecessor_sUnion_subset_of_forall`,
    `GoldbachAlexandroff.relPredecessor_iUnion_subset_of_forall`,
    `GoldbachAlexandroff.relPredecessor_sInter_subset_of_forall`,
    `GoldbachAlexandroff.relPredecessor_iInter_subset_of_forall`,
    `GoldbachAlexandroff.alexandrovDiscrete_relationalTopology`,
    `GoldbachAlexandroff.alexandrovDiscrete_of_isRelationalTopology`,
    `GoldbachAlexandroff.instAlexandrovDiscreteRelSpace`.
- **Relational reachability and bounded chains**:
  - `GoldbachAlexandroff.Reachable`, `GoldbachAlexandroff.reachable_def`,
    `GoldbachAlexandroff.reachable_iff_reflTransGen`, `GoldbachAlexandroff.Reachable.refl`,
    `GoldbachAlexandroff.Reachable.rfl`, `GoldbachAlexandroff.Reachable.single`,
    `GoldbachAlexandroff.Reachable.head`, `GoldbachAlexandroff.Reachable.tail`,
    `GoldbachAlexandroff.Reachable.trans`,
    `GoldbachAlexandroff.reachable_iff_eq_or_exists_chain`.
  - `GoldbachAlexandroff.ReachableInAtMost`, `GoldbachAlexandroff.reachableInAtMost_def`,
    `GoldbachAlexandroff.reachableInAtMost_iff`, `GoldbachAlexandroff.ReachableInAtMost.refl`,
    `GoldbachAlexandroff.ReachableInAtMost.single`,
    `GoldbachAlexandroff.ReachableInAtMost.two_steps`,
    `GoldbachAlexandroff.ReachableInAtMost.mono`,
    `GoldbachAlexandroff.ReachableInAtMost.reachable`,
    `GoldbachAlexandroff.reachable_iff_exists_reachableInAtMost`.
- **Closed sets and singleton closures**:
  - `GoldbachAlexandroff.isClosed_iff_forward_invariant`,
    `GoldbachAlexandroff.isClosed_iff_isForwardInvariant`,
    `GoldbachAlexandroff.isClosed_relationalTopology_iff_forward_invariant`,
    `GoldbachAlexandroff.isClosed_relSpace_iff_forward_invariant`,
    `GoldbachAlexandroff.IsClosed.mem_of_reachable`.
  - `GoldbachAlexandroff.closure_eq_reachable`,
    `GoldbachAlexandroff.closure_singleton_eq_reachable`,
    `GoldbachAlexandroff.mem_closure_singleton_iff_reachable`,
    `GoldbachAlexandroff.closure_singleton_relSpace_eq_reachable`,
    `GoldbachAlexandroff.mem_closure_singleton_relSpace_iff_reachable`,
    `GoldbachAlexandroff.closure_singleton_eq_self_iff`,
    `GoldbachAlexandroff.closure_singleton_eq_self_of_forall_not_rel`,
    `GoldbachAlexandroff.closure_singleton_relSpace_eq_self_iff`,
    `GoldbachAlexandroff.closure_singleton_relSpace_eq_self_of_forall_not_rel`.
- **Global relational core and the $wR_0$ separation property**:
  - `GoldbachAlexandroff.globalCore`, `GoldbachAlexandroff.globalCore_def`,
    `GoldbachAlexandroff.globalCore_eq_singletonClosureCore`,
    `GoldbachAlexandroff.mem_globalCore_iff`, `GoldbachAlexandroff.isClosed_globalCore`,
    `GoldbachAlexandroff.wr0Space_iff_iInter_closure_singleton_eq_empty`,
    `GoldbachAlexandroff.wr0Space_iff_globalCore_eq_empty`,
    `GoldbachAlexandroff.not_wr0Space_iff_globalCore_nonempty`,
    `GoldbachAlexandroff.not_wr0Space_iff_globalCore_ne_empty`,
    `GoldbachAlexandroff.connectedSpace_of_globalCore_nonempty`.
  - `GoldbachAlexandroff.globalCore_eq_universally_reachable`,
    `GoldbachAlexandroff.mem_globalCore_iff_forall_reachable`,
    `GoldbachAlexandroff.globalCore_nonempty_tfae`,
    `GoldbachAlexandroff.globalCore_ne_empty_tfae`,
    `GoldbachAlexandroff.globalCore_relSpace_eq_universally_reachable`,
    `GoldbachAlexandroff.mem_globalCore_relSpace_iff_forall_reachable`,
    `GoldbachAlexandroff.globalCore_relSpace_nonempty_tfae`,
    `GoldbachAlexandroff.globalCore_relSpace_ne_empty_tfae`.
  - `GoldbachAlexandroff.mutual_reachable_of_mem_globalCore`,
    `GoldbachAlexandroff.mem_globalCore_of_reachable`,
    `GoldbachAlexandroff.globalCore_mutually_reachable_and_forward_invariant`,
    `GoldbachAlexandroff.mutual_reachable_of_mem_globalCore_relSpace`,
    `GoldbachAlexandroff.mem_globalCore_relSpace_of_reachable`,
    `GoldbachAlexandroff.globalCore_relSpace_mutually_reachable_and_forward_invariant`.

## Source correspondence

Source file: `paper.tex` (`arXiv:2610.25573v1`).

- Section 2, Definition 2.1 (relational predecessor $R^*(A)$ and relational topology $\tau_R$):
  `GoldbachAlexandroff.relPredecessor`, `GoldbachAlexandroff.relPredecessor_def`,
  `GoldbachAlexandroff.mem_relPredecessor_iff`, `GoldbachAlexandroff.relationalTopology`,
  `GoldbachAlexandroff.RelSpace`, `GoldbachAlexandroff.isOpen_iff_relPredecessor_subset`,
  `GoldbachAlexandroff.isOpen_relSpace_iff`.
- Section 2, Proposition 2.2:
  `GoldbachAlexandroff.relPredecessor_empty`, `GoldbachAlexandroff.relPredecessor_univ_subset`,
  `GoldbachAlexandroff.relPredecessor_iUnion`, `GoldbachAlexandroff.relPredecessor_sUnion`,
  `GoldbachAlexandroff.relPredecessor_iInter_subset`,
  `GoldbachAlexandroff.relPredecessor_sInter_subset`,
  `GoldbachAlexandroff.relPredecessor_iUnion_subset_of_forall`,
  `GoldbachAlexandroff.relPredecessor_sUnion_subset_of_forall`,
  `GoldbachAlexandroff.relPredecessor_iInter_subset_of_forall`,
  `GoldbachAlexandroff.relPredecessor_sInter_subset_of_forall`,
  `GoldbachAlexandroff.alexandrovDiscrete_relationalTopology`,
  `GoldbachAlexandroff.alexandrovDiscrete_of_isRelationalTopology`,
  `GoldbachAlexandroff.instAlexandrovDiscreteRelSpace`.
- Section 2, Definition 2.3 ($R$-reachability $x \leadsto_R y$ via finite $R$-chains and reflexive
  transitive closure):
  `GoldbachAlexandroff.Reachable`, `GoldbachAlexandroff.reachable_def`,
  `GoldbachAlexandroff.reachable_iff_reflTransGen`,
  `GoldbachAlexandroff.reachable_iff_eq_or_exists_chain`,
  `GoldbachAlexandroff.ReachableInAtMost`, `GoldbachAlexandroff.ReachableInAtMost.reachable`.
- Section 2, Proposition 2.4:
  `GoldbachAlexandroff.isClosed_iff_forward_invariant`,
  `GoldbachAlexandroff.isClosed_iff_isForwardInvariant`,
  `GoldbachAlexandroff.isClosed_relationalTopology_iff_forward_invariant`,
  `GoldbachAlexandroff.isClosed_relSpace_iff_forward_invariant`,
  `GoldbachAlexandroff.IsClosed.mem_of_reachable`.
- Section 2, Theorem 2.5:
  `GoldbachAlexandroff.closure_singleton_eq_reachable`,
  `GoldbachAlexandroff.mem_closure_singleton_iff_reachable`,
  `GoldbachAlexandroff.closure_singleton_relSpace_eq_reachable`,
  `GoldbachAlexandroff.mem_closure_singleton_relSpace_iff_reachable`.
- Section 3, Definition 3.1 (global relational core $K_R(X) = \bigcap_{x \in X} \overline{\{x\}}$):
  `GoldbachAlexandroff.globalCore`, `GoldbachAlexandroff.globalCore_def`,
  `GoldbachAlexandroff.mem_globalCore_iff`.
- Section 3, Definition 3.2 ($wR_0$ property $\bigcap_{x \in X} \overline{\{x\}} = \emptyset$):
  `TopologicalSpace.WR0Space`,
  `GoldbachAlexandroff.wr0Space_iff_iInter_closure_singleton_eq_empty`,
  `GoldbachAlexandroff.wr0Space_iff_globalCore_eq_empty`,
  `GoldbachAlexandroff.not_wr0Space_iff_globalCore_nonempty`,
  `GoldbachAlexandroff.not_wr0Space_iff_globalCore_ne_empty`.
- Section 3, Theorem 3.3:
  `GoldbachAlexandroff.globalCore_eq_universally_reachable`,
  `GoldbachAlexandroff.mem_globalCore_iff_forall_reachable`,
  `GoldbachAlexandroff.globalCore_nonempty_tfae`,
  `GoldbachAlexandroff.globalCore_ne_empty_tfae`,
  `GoldbachAlexandroff.globalCore_relSpace_eq_universally_reachable`,
  `GoldbachAlexandroff.mem_globalCore_relSpace_iff_forall_reachable`,
  `GoldbachAlexandroff.globalCore_relSpace_nonempty_tfae`,
  `GoldbachAlexandroff.globalCore_relSpace_ne_empty_tfae`.
- Section 3, Proposition 3.4:
  `GoldbachAlexandroff.mutual_reachable_of_mem_globalCore`,
  `GoldbachAlexandroff.mem_globalCore_of_reachable`,
  `GoldbachAlexandroff.globalCore_mutually_reachable_and_forward_invariant`,
  `GoldbachAlexandroff.mutual_reachable_of_mem_globalCore_relSpace`,
  `GoldbachAlexandroff.mem_globalCore_relSpace_of_reachable`,
  `GoldbachAlexandroff.globalCore_relSpace_mutually_reachable_and_forward_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set

namespace GoldbachAlexandroff

/-! ### Relational predecessor operator and relational Alexandroff topology -/

section PredecessorAndTopology

variable {X : Type*}

/-- The relational predecessor operator $R^*(A) = \{x \in X : \exists y \in A,\, R\,x\,y\}$
associated with a binary relation `R : X → X → Prop` and a subset `A ⊆ X`. -/
def relPredecessor (R : X → X → Prop) (A : Set X) : Set X :=
  TopologicalSpace.relPreimage R A

/-- Explicit set-builder unfolding of `GoldbachAlexandroff.relPredecessor`. -/
theorem relPredecessor_def (R : X → X → Prop) (A : Set X) :
    relPredecessor R A = {x : X | ∃ y ∈ A, R x y} :=
  TopologicalSpace.relPreimage_def R A

/-- Identification of `GoldbachAlexandroff.relPredecessor` with `TopologicalSpace.relPreimage`. -/
theorem relPredecessor_eq_relPreimage (R : X → X → Prop) (A : Set X) :
    relPredecessor R A = TopologicalSpace.relPreimage R A :=
  rfl

/-- A point `x` belongs to `relPredecessor R A` if and only if `R x y` holds for some `y ∈ A`. -/
@[simp, grind =]
theorem mem_relPredecessor_iff {R : X → X → Prop} {A : Set X} {x : X} :
    x ∈ relPredecessor R A ↔ ∃ y ∈ A, R x y :=
  TopologicalSpace.mem_relPreimage_iff

/-- The relational predecessor of the empty set is empty: $R^*(\emptyset) = \emptyset$. -/
@[simp]
theorem relPredecessor_empty (R : X → X → Prop) :
    relPredecessor R (∅ : Set X) = ∅ :=
  TopologicalSpace.relPreimage_empty R

/-- The relational predecessor of `Set.univ` is contained in `Set.univ`: $R^*(X) \subseteq X$. -/
theorem relPredecessor_univ_subset (R : X → X → Prop) :
    relPredecessor R (univ : Set X) ⊆ univ :=
  subset_univ _

/-- The relational predecessor of a singleton `{y}` is `{x : X | R x y}`. -/
@[simp]
theorem relPredecessor_singleton (R : X → X → Prop) (y : X) :
    relPredecessor R ({y} : Set X) = {x : X | R x y} :=
  TopologicalSpace.relPreimage_singleton R y

/-- Monotonicity of `GoldbachAlexandroff.relPredecessor` with respect to set inclusion. -/
theorem relPredecessor_mono {R : X → X → Prop} {A B : Set X} (hAB : A ⊆ B) :
    relPredecessor R A ⊆ relPredecessor R B :=
  TopologicalSpace.relPreimage_mono hAB

/-- `GoldbachAlexandroff.relPredecessor R` distributes over binary unions. -/
@[simp]
theorem relPredecessor_union (R : X → X → Prop) (A B : Set X) :
    relPredecessor R (A ∪ B) = relPredecessor R A ∪ relPredecessor R B :=
  TopologicalSpace.relPreimage_union R A B

/-- `GoldbachAlexandroff.relPredecessor R` distributes over unions of set families. -/
@[simp]
theorem relPredecessor_sUnion (R : X → X → Prop) (S : Set (Set X)) :
    relPredecessor R (⋃₀ S) = ⋃ U ∈ S, relPredecessor R U :=
  TopologicalSpace.relPreimage_sUnion R S

/-- `GoldbachAlexandroff.relPredecessor R` distributes over arbitrary indexed unions:
$R^*(\bigcup_{i \in I} U_i) = \bigcup_{i \in I} R^*(U_i)$. -/
@[simp]
theorem relPredecessor_iUnion {ι : Sort*} (R : X → X → Prop) (U : ι → Set X) :
    relPredecessor R (⋃ i, U i) = ⋃ i, relPredecessor R (U i) :=
  TopologicalSpace.relPreimage_iUnion R U

/-- `GoldbachAlexandroff.relPredecessor R` is sub-distributive over binary intersections. -/
theorem relPredecessor_inter_subset (R : X → X → Prop) (A B : Set X) :
    relPredecessor R (A ∩ B) ⊆ relPredecessor R A ∩ relPredecessor R B :=
  TopologicalSpace.relPreimage_inter_subset R A B

/-- `GoldbachAlexandroff.relPredecessor R` is sub-distributive over intersections of set families.
-/
theorem relPredecessor_sInter_subset (R : X → X → Prop) (S : Set (Set X)) :
    relPredecessor R (⋂₀ S) ⊆ ⋂ U ∈ S, relPredecessor R U :=
  TopologicalSpace.relPreimage_sInter_subset R S

/-- `GoldbachAlexandroff.relPredecessor R` is sub-distributive over arbitrary indexed intersections:
$R^*(\bigcap_{i \in I} U_i) \subseteq \bigcap_{i \in I} R^*(U_i)$. -/
theorem relPredecessor_iInter_subset {ι : Sort*} (R : X → X → Prop) (U : ι → Set X) :
    relPredecessor R (⋂ i, U i) ⊆ ⋂ i, relPredecessor R (U i) :=
  TopologicalSpace.relPreimage_iInter_subset R U

/-- Stability of the open-set condition $R^*(U) \subseteq U$ under unions of set families. -/
theorem relPredecessor_sUnion_subset_of_forall {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ U ∈ S, relPredecessor R U ⊆ U) :
    relPredecessor R (⋃₀ S) ⊆ ⋃₀ S := by
  rw [relPredecessor_sUnion]
  exact iUnion₂_subset fun U hUS ↦ (hS U hUS).trans (subset_sUnion_of_mem hUS)

/-- Stability of the open-set condition $R^*(U_i) \subseteq U_i$ under arbitrary indexed unions. -/
theorem relPredecessor_iUnion_subset_of_forall {ι : Sort*} {R : X → X → Prop} {U : ι → Set X}
    (hU : ∀ i, relPredecessor R (U i) ⊆ U i) :
    relPredecessor R (⋃ i, U i) ⊆ ⋃ i, U i := by
  rw [relPredecessor_iUnion]
  exact iUnion_subset fun i ↦ (hU i).trans (subset_iUnion U i)

/-- Stability of the open-set condition $R^*(U) \subseteq U$ under intersections of set families. -/
theorem relPredecessor_sInter_subset_of_forall {R : X → X → Prop} {S : Set (Set X)}
    (hS : ∀ U ∈ S, relPredecessor R U ⊆ U) :
    relPredecessor R (⋂₀ S) ⊆ ⋂₀ S :=
  (relPredecessor_sInter_subset R S).trans
    (subset_sInter fun U hUS ↦ (biInter_subset_of_mem hUS).trans (hS U hUS))

/-- Stability of the open-set condition $R^*(U_i) \subseteq U_i$ under arbitrary indexed
intersections. -/
theorem relPredecessor_iInter_subset_of_forall {ι : Sort*} {R : X → X → Prop} {U : ι → Set X}
    (hU : ∀ i, relPredecessor R (U i) ⊆ U i) :
    relPredecessor R (⋂ i, U i) ⊆ ⋂ i, U i :=
  (relPredecessor_iInter_subset R U).trans
    (subset_iInter fun i ↦ (iInter_subset _ i).trans (hU i))

/-- The relational topology $\tau_R = \{U \subseteq X : R^*(U) \subseteq U\}$ on `X` induced by a
binary relation `R : X → X → Prop`. -/
@[instance_reducible]
def relationalTopology (R : X → X → Prop) : TopologicalSpace X :=
  Topology.relational R

/-- Identification of `GoldbachAlexandroff.relationalTopology` with `Topology.relational`. -/
theorem relationalTopology_eq_relational (R : X → X → Prop) :
    relationalTopology R = Topology.relational R :=
  rfl

/-- `GoldbachAlexandroff.relationalTopology R` satisfies `Topology.IsRelationalTopology R`. -/
instance instIsRelationalTopologyRelationalTopology (R : X → X → Prop) :
    @Topology.IsRelationalTopology X (relationalTopology R) R := by
  let _ := relationalTopology R
  exact ⟨rfl⟩

/-- A subset `U ⊆ X` is open in `relationalTopology R` if and only if `relPredecessor R U ⊆ U`. -/
theorem isOpen_relationalTopology_iff (R : X → X → Prop) {U : Set X} :
    @IsOpen X (relationalTopology R) U ↔ relPredecessor R U ⊆ U :=
  Iff.rfl

/-- In any topological space carrying `Topology.IsRelationalTopology R`, a subset `U ⊆ X` is open
if and only if `relPredecessor R U ⊆ U`. -/
theorem isOpen_iff_relPredecessor_subset (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {U : Set X} :
    IsOpen U ↔ relPredecessor R U ⊆ U :=
  Topology.IsRelationalTopology.isOpen_iff R

/-- For every binary relation `R` on `X`, the induced relational topology `relationalTopology R` is
an Alexandroff topology (`AlexandrovDiscrete`). -/
theorem alexandrovDiscrete_relationalTopology (R : X → X → Prop) :
    @AlexandrovDiscrete X (relationalTopology R) := by
  let _ : TopologicalSpace X := relationalTopology R
  exact Topology.IsRelationalTopology.alexandrovDiscrete R

/-- Every topological space satisfying `Topology.IsRelationalTopology R` is an Alexandroff space
(`AlexandrovDiscrete`). -/
theorem alexandrovDiscrete_of_isRelationalTopology (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] :
    AlexandrovDiscrete X :=
  Topology.IsRelationalTopology.alexandrovDiscrete R

/-- Type synonym equipping `X` with the relational Alexandroff topology induced by
`R : X → X → Prop`. -/
def RelSpace (R : X → X → Prop) : Type _ :=
  Topology.WithRelational R

namespace RelSpace

variable {R : X → X → Prop}

/-- Identity equivalence from `X` to `GoldbachAlexandroff.RelSpace R`. -/
@[match_pattern]
def toRel : X ≃ RelSpace R :=
  Topology.WithRelational.toRelational

/-- Identity equivalence from `GoldbachAlexandroff.RelSpace R` to `X`. -/
@[match_pattern]
def ofRel : RelSpace R ≃ X :=
  Topology.WithRelational.ofRelational

@[simp]
theorem toRel_symm : (@toRel X R).symm = ofRel :=
  rfl

@[simp]
theorem ofRel_symm : (@ofRel X R).symm = toRel :=
  rfl

@[simp]
theorem toRel_ofRel (x : RelSpace R) : toRel (ofRel x) = x :=
  rfl

@[simp]
theorem ofRel_toRel (x : X) : ofRel (toRel (R := R) x) = x :=
  rfl

theorem toRel_inj {x y : X} : toRel (R := R) x = toRel (R := R) y ↔ x = y :=
  Iff.rfl

theorem ofRel_inj {x y : RelSpace R} : ofRel x = ofRel y ↔ x = y :=
  Iff.rfl

/-- Lift of the underlying binary relation `R : X → X → Prop` to `RelSpace R`. -/
abbrev rel (R : X → X → Prop) : RelSpace R → RelSpace R → Prop :=
  Topology.WithRelational.rel R

/-- Transfer `Nonempty` from `X` to `RelSpace R`. -/
instance instNonempty [Nonempty X] : Nonempty (RelSpace R) :=
  inferInstanceAs (Nonempty (Topology.WithRelational R))

/-- Transfer `Inhabited` from `X` to `RelSpace R`. -/
instance instInhabited [Inhabited X] : Inhabited (RelSpace R) :=
  inferInstanceAs (Inhabited (Topology.WithRelational R))

/-- Transfer `Nontrivial` from `X` to `RelSpace R`. -/
instance instNontrivial [Nontrivial X] : Nontrivial (RelSpace R) :=
  inferInstanceAs (Nontrivial (Topology.WithRelational R))

/-- Transfer `Subsingleton` from `X` to `RelSpace R`. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (RelSpace R) :=
  inferInstanceAs (Subsingleton (Topology.WithRelational R))

/-- Transfer `Unique` from `X` to `RelSpace R`. -/
instance instUnique [Unique X] : Unique (RelSpace R) :=
  inferInstanceAs (Unique (Topology.WithRelational R))

/-- Transfer `Finite` from `X` to `RelSpace R`. -/
instance instFinite [Finite X] : Finite (RelSpace R) :=
  inferInstanceAs (Finite (Topology.WithRelational R))

/-- Transfer `Fintype` from `X` to `RelSpace R`. -/
instance instFintype [Fintype X] : Fintype (RelSpace R) :=
  inferInstanceAs (Fintype (Topology.WithRelational R))

/-- Transfer `DecidableEq` from `X` to `RelSpace R`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (RelSpace R) :=
  inferInstanceAs (DecidableEq (Topology.WithRelational R))

end RelSpace

/-- Topological space instance on `RelSpace R` given by `relationalTopology R`. -/
instance instTopologicalSpaceRelSpace (R : X → X → Prop) : TopologicalSpace (RelSpace R) :=
  relationalTopology R

/-- `RelSpace R` carries the relational topology of `R`. -/
instance instIsRelationalTopologyRelSpace (R : X → X → Prop) :
    Topology.IsRelationalTopology (X := RelSpace R) R :=
  ⟨rfl⟩

/-- `RelSpace R` carries the relational topology of `RelSpace.rel R`. -/
instance instIsRelationalTopologyRelSpaceRel (R : X → X → Prop) :
    Topology.IsRelationalTopology (RelSpace.rel R) :=
  ⟨rfl⟩

/-- `RelSpace R` is an Alexandroff space (`AlexandrovDiscrete`) for every binary relation `R`. -/
instance instAlexandrovDiscreteRelSpace (R : X → X → Prop) :
    AlexandrovDiscrete (RelSpace R) :=
  Topology.IsRelationalTopology.alexandrovDiscrete (RelSpace.rel R)

/-- Open sets in `RelSpace R` are precisely the subsets `U` satisfying `relPredecessor R U ⊆ U`. -/
@[simp]
theorem isOpen_relSpace_iff {R : X → X → Prop} {U : Set (RelSpace R)} :
    IsOpen U ↔ relPredecessor R U ⊆ U :=
  Iff.rfl

end PredecessorAndTopology

/-! ### Relational reachability and finite $R$-chains -/

section Reachability

variable {X : Type*}

/-- Relational reachability $x \leadsto_R y$: `y` is `R`-reachable from `x` when `(x, y)` lies in
the reflexive-transitive closure `Relation.ReflTransGen R`. -/
def Reachable (R : X → X → Prop) (x y : X) : Prop :=
  Relation.ReflTransGen R x y

/-- Definitional unfolding of `GoldbachAlexandroff.Reachable`. -/
theorem reachable_def (R : X → X → Prop) (x y : X) :
    Reachable R x y = Relation.ReflTransGen R x y :=
  rfl

/-- `GoldbachAlexandroff.Reachable R x y` holds if and only if `Relation.ReflTransGen R x y`. -/
@[simp, grind =]
theorem reachable_iff_reflTransGen {R : X → X → Prop} {x y : X} :
    Reachable R x y ↔ Relation.ReflTransGen R x y :=
  Iff.rfl

/-- Every point is `R`-reachable from itself. -/
@[refl]
theorem Reachable.refl {R : X → X → Prop} (x : X) : Reachable R x x :=
  Relation.ReflTransGen.refl

/-- Implicit-argument reflexivity of `GoldbachAlexandroff.Reachable`. -/
theorem Reachable.rfl {R : X → X → Prop} {x : X} : Reachable R x x :=
  Relation.ReflTransGen.refl

/-- A single `R`-transition `R x y` yields reachability `Reachable R x y`. -/
theorem Reachable.single {R : X → X → Prop} {x y : X} (hxy : R x y) : Reachable R x y :=
  Relation.ReflTransGen.single hxy

/-- Prepending a single `R`-step `R x y` to `Reachable R y z` yields `Reachable R x z`. -/
theorem Reachable.head {R : X → X → Prop} {x y z : X} (hxy : R x y) (hyz : Reachable R y z) :
    Reachable R x z :=
  Relation.ReflTransGen.head hxy hyz

/-- Appending a single `R`-step `R y z` to `Reachable R x y` yields `Reachable R x z`. -/
theorem Reachable.tail {R : X → X → Prop} {x y z : X} (hxy : Reachable R x y) (hyz : R y z) :
    Reachable R x z :=
  Relation.ReflTransGen.tail hxy hyz

/-- Transitivity of `GoldbachAlexandroff.Reachable`. -/
theorem Reachable.trans {R : X → X → Prop} {x y z : X}
    (hxy : Reachable R x y) (hyz : Reachable R y z) :
    Reachable R x z :=
  Relation.ReflTransGen.trans hxy hyz

private lemma reachable_of_chain {R : X → X → Prop} {n : ℕ} {x y : X} (c : Fin (n + 1) → X)
    (hx : c 0 = x) (hy : c (Fin.last n) = y)
    (hc : ∀ j : Fin n, R (c j.castSucc) (c j.succ)) :
    Reachable R x y := by
  induction n generalizing y with
  | zero =>
    have h0 : c 0 = y := hy
    exact (hx.symm.trans h0) ▸ Reachable.refl x
  | succ m ih =>
    have hprev : Reachable R x (c (Fin.last m).castSucc) :=
      ih (fun i ↦ c i.castSucc) hx rfl fun j ↦ by
        have hstep := hc j.castSucc
        rwa [Fin.succ_castSucc] at hstep
    have hlast : R (c (Fin.last m).castSucc) y := by
      have hstep := hc (Fin.last m)
      rwa [Fin.succ_last, hy] at hstep
    exact hprev.tail hlast

/-- Bounded-length relational reachability: `y` is reachable from `x` in at most `k` steps of `R`
if there exist `n ≤ k` and a chain $x = c_0, c_1, \dots, c_n = y$ with $R(c_j, c_{j+1})$ for all
$0 \le j < n$. -/
def ReachableInAtMost (R : X → X → Prop) (k : ℕ) (x y : X) : Prop :=
  ∃ n ≤ k, ∃ c : Fin (n + 1) → X,
    c 0 = x ∧ c (Fin.last n) = y ∧ ∀ j : Fin n, R (c j.castSucc) (c j.succ)

/-- Definitional unfolding of `GoldbachAlexandroff.ReachableInAtMost`. -/
theorem reachableInAtMost_def (R : X → X → Prop) (k : ℕ) (x y : X) :
    ReachableInAtMost R k x y =
      (∃ n ≤ k, ∃ c : Fin (n + 1) → X,
        c 0 = x ∧ c (Fin.last n) = y ∧ ∀ j : Fin n, R (c j.castSucc) (c j.succ)) :=
  rfl

/-- Unfolding characterization of `GoldbachAlexandroff.ReachableInAtMost`. -/
@[grind =]
theorem reachableInAtMost_iff {R : X → X → Prop} {k : ℕ} {x y : X} :
    ReachableInAtMost R k x y ↔
      ∃ n ≤ k, ∃ c : Fin (n + 1) → X,
        c 0 = x ∧ c (Fin.last n) = y ∧ ∀ j : Fin n, R (c j.castSucc) (c j.succ) :=
  Iff.rfl

/-- Every point is reachable from itself in at most `k` steps (via the 0-step chain). -/
theorem ReachableInAtMost.refl {R : X → X → Prop} (k : ℕ) (x : X) :
    ReachableInAtMost R k x x :=
  ⟨0, Nat.zero_le k, fun _ ↦ x, rfl, rfl, fun j ↦ Fin.elim0 j⟩

/-- A single `R`-step `R x y` witnesses `ReachableInAtMost R k x y` whenever `1 ≤ k`. -/
theorem ReachableInAtMost.single {R : X → X → Prop} {k : ℕ} (hk : 1 ≤ k) {x y : X}
    (hxy : R x y) :
    ReachableInAtMost R k x y := by
  refine ⟨1, hk, Fin.cases x (fun _ ↦ y), rfl, rfl, fun j ↦ ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact hxy

/-- Two consecutive `R`-steps `R x y` and `R y z` witness `ReachableInAtMost R k x z` whenever
`2 ≤ k`. -/
theorem ReachableInAtMost.two_steps {R : X → X → Prop} {k : ℕ} (hk : 2 ≤ k) {x y z : X}
    (hxy : R x y) (hyz : R y z) :
    ReachableInAtMost R k x z := by
  refine ⟨2, hk, Fin.cases x (Fin.cases y (fun _ ↦ z)), rfl, rfl, fun j ↦ ?_⟩
  refine Fin.cases hxy (fun i ↦ ?_) j
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact hyz

/-- Monotonicity of `GoldbachAlexandroff.ReachableInAtMost` in the step bound `k`. -/
theorem ReachableInAtMost.mono {R : X → X → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x y : X}
    (h : ReachableInAtMost R k₁ x y) :
    ReachableInAtMost R k₂ x y := by
  rcases h with ⟨n, hn, c, hx, hy, hc⟩
  exact ⟨n, hn.trans hk, c, hx, hy, hc⟩

/-- Bounded-step reachability `ReachableInAtMost R k x y` implies `Reachable R x y`. -/
theorem ReachableInAtMost.reachable {R : X → X → Prop} {k : ℕ} {x y : X}
    (h : ReachableInAtMost R k x y) :
    Reachable R x y := by
  rcases h with ⟨_, _, c, hx, hy, hc⟩
  exact reachable_of_chain c hx hy hc

/-- Finite-chain characterization of relational reachability: `Reachable R x y` holds if and only if
either `x = y` or there exist `n ≥ 1` and a chain $x = c_0, c_1, \dots, c_n = y$ satisfying
$R(c_j, c_{j+1})$ for all $j \in \{0, \dots, n - 1\}$. -/
theorem reachable_iff_eq_or_exists_chain {R : X → X → Prop} {x y : X} :
    Reachable R x y ↔
      x = y ∨ ∃ (n : ℕ) (_ : 1 ≤ n) (c : Fin (n + 1) → X),
        c 0 = x ∧ c (Fin.last n) = y ∧ ∀ j : Fin n, R (c j.castSucc) (c j.succ) := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b d _ hbd ih =>
      rcases ih with rfl | ⟨n, _, c, hc0, hclast, hstep⟩
      · refine Or.inr ⟨1, le_rfl, Fin.cases x (fun _ ↦ d), rfl, rfl, fun j ↦ ?_⟩
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        exact hbd
      · refine Or.inr ⟨n + 1, Nat.le_add_left 1 n, fun i ↦ Fin.lastCases d c i, ?_, ?_, ?_⟩
        · dsimp only
          rw [← Fin.castSucc_zero, Fin.lastCases_castSucc, hc0]
        · exact Fin.lastCases_last
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · dsimp only
            rw [Fin.lastCases_castSucc, hclast, Fin.succ_last, Fin.lastCases_last]
            exact hbd
          · dsimp only
            rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
            exact hstep i
  · rintro (rfl | ⟨n, _, c, hx, hy, hc⟩)
    · exact Reachable.refl x
    · exact reachable_of_chain c hx hy hc

/-- `Reachable R x y` holds if and only if `ReachableInAtMost R k x y` holds for some bound `k`. -/
theorem reachable_iff_exists_reachableInAtMost {R : X → X → Prop} {x y : X} :
    Reachable R x y ↔ ∃ k : ℕ, ReachableInAtMost R k x y := by
  constructor
  · intro h
    rcases reachable_iff_eq_or_exists_chain.mp h with rfl | ⟨n, _, c, hx, hy, hc⟩
    · exact ⟨0, ReachableInAtMost.refl 0 x⟩
    · exact ⟨n, n, le_rfl, c, hx, hy, hc⟩
  · rintro ⟨_, hk⟩
    exact hk.reachable

end Reachability

/-! ### Closed sets as forward-invariant subsets and singleton closures as reachable cones -/

section ClosureAndForwardInvariance

variable {X : Type*}

/-- In any space carrying `Topology.IsRelationalTopology R`, a subset `C ⊆ X` is closed if and only
if it is forward-invariant under `R` ($x \in C$ and $R\,x\,y$ imply $y \in C$). -/
theorem isClosed_iff_forward_invariant (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {C : Set X} :
    IsClosed C ↔ ∀ ⦃x y : X⦄, x ∈ C → R x y → y ∈ C :=
  (Topology.IsRelationalTopology.isClosed_iff_isForwardInvariant R).trans
    TopologicalSpace.isForwardInvariant_iff

/-- Equivalence between closedness in `Topology.IsRelationalTopology R` and
`TopologicalSpace.IsForwardInvariant R`. -/
theorem isClosed_iff_isForwardInvariant (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {C : Set X} :
    IsClosed C ↔ TopologicalSpace.IsForwardInvariant R C :=
  Topology.IsRelationalTopology.isClosed_iff_isForwardInvariant R

/-- A subset `C ⊆ X` is closed in `relationalTopology R` if and only if it is forward-invariant
under `R`. -/
theorem isClosed_relationalTopology_iff_forward_invariant (R : X → X → Prop) {C : Set X} :
    @IsClosed X (relationalTopology R) C ↔ ∀ ⦃x y : X⦄, x ∈ C → R x y → y ∈ C := by
  let _ : TopologicalSpace X := relationalTopology R
  exact isClosed_iff_forward_invariant R

/-- A subset `C` of `RelSpace R` is closed if and only if it is forward-invariant under `R`. -/
theorem isClosed_relSpace_iff_forward_invariant {R : X → X → Prop} {C : Set (RelSpace R)} :
    IsClosed C ↔ ∀ ⦃x y : RelSpace R⦄, x ∈ C → R x y → y ∈ C :=
  isClosed_iff_forward_invariant (RelSpace.rel R)

/-- Every closed subset in `Topology.IsRelationalTopology R` is invariant under multi-step
reachability `Reachable R`. -/
theorem IsClosed.mem_of_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {C : Set X} (hC : IsClosed C) {x y : X}
    (hx : x ∈ C) (hxy : Reachable R x y) :
    y ∈ C :=
  ((Topology.IsRelationalTopology.isClosed_iff_reflTransGen R).mp hC) hx
    (reachable_iff_reflTransGen.mp hxy)

/-- In `Topology.IsRelationalTopology R`, the closure of a subset `s ⊆ X` consists of all points
`R`-reachable from some point of `s`. -/
theorem closure_eq_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] (s : Set X) :
    closure s = {y : X | ∃ x ∈ s, Reachable R x y} :=
  Topology.IsRelationalTopology.closure_eq R s

/-- In `Topology.IsRelationalTopology R`, the closure of every singleton `{x}` equals the forward
reachable set $\{y \in X : x \leadsto_R y\}$. -/
theorem closure_singleton_eq_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] (x : X) :
    closure ({x} : Set X) = {y : X | Reachable R x y} :=
  Topology.IsRelationalTopology.closure_singleton_eq R x

/-- Membership in `closure {x}` in `Topology.IsRelationalTopology R` coincides with
`Reachable R x y`. -/
theorem mem_closure_singleton_iff_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {x y : X} :
    y ∈ closure ({x} : Set X) ↔ Reachable R x y :=
  Topology.IsRelationalTopology.mem_closure_singleton_iff R

/-- In `RelSpace R`, the closure of `{x}` equals $\{y : \mathrm{RelSpace}\,R \mid
\mathrm{Reachable}\,R\,x\,y\}$. -/
theorem closure_singleton_relSpace_eq_reachable {R : X → X → Prop} (x : RelSpace R) :
    closure ({x} : Set (RelSpace R)) = {y : RelSpace R | Reachable R x y} :=
  Topology.IsRelationalTopology.closure_singleton_eq (RelSpace.rel R) x

/-- In `RelSpace R`, `y ∈ closure {x}` holds if and only if `Reachable R x y`. -/
@[simp]
theorem mem_closure_singleton_relSpace_iff_reachable {R : X → X → Prop} {x y : RelSpace R} :
    y ∈ closure ({x} : Set (RelSpace R)) ↔ Reachable R x y :=
  Topology.IsRelationalTopology.mem_closure_singleton_iff (RelSpace.rel R)

/-- In `Topology.IsRelationalTopology R`, `closure {x} = {x}` holds if and only if every outgoing
`R`-transition from `x` is a self-loop `y = x`. -/
theorem closure_singleton_eq_self_iff (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {x : X} :
    closure ({x} : Set X) = {x} ↔ ∀ y : X, R x y → y = x :=
  Topology.IsRelationalTopology.closure_singleton_eq_self_iff R

/-- If `x` admits no outgoing `R`-transitions, then `closure {x} = {x}` in
`Topology.IsRelationalTopology R`. -/
theorem closure_singleton_eq_self_of_forall_not_rel (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {x : X} (hx : ∀ y : X, ¬ R x y) :
    closure ({x} : Set X) = {x} :=
  Topology.IsRelationalTopology.closure_singleton_eq_self_of_forall_not_rel R hx

/-- In `RelSpace R`, `closure {x} = {x}` holds if and only if every outgoing `R`-transition from `x`
is a self-loop `y = x`. -/
theorem closure_singleton_relSpace_eq_self_iff {R : X → X → Prop} {x : RelSpace R} :
    closure ({x} : Set (RelSpace R)) = {x} ↔ ∀ y : RelSpace R, R x y → y = x :=
  Topology.IsRelationalTopology.closure_singleton_eq_self_iff (RelSpace.rel R)

/-- In `RelSpace R`, if `x` has no outgoing `R`-transitions, then `closure {x} = {x}`. -/
theorem closure_singleton_relSpace_eq_self_of_forall_not_rel {R : X → X → Prop} {x : RelSpace R}
    (hx : ∀ y : RelSpace R, ¬ R x y) :
    closure ({x} : Set (RelSpace R)) = {x} :=
  Topology.IsRelationalTopology.closure_singleton_eq_self_of_forall_not_rel (RelSpace.rel R) hx

end ClosureAndForwardInvariance

/-! ### The global relational core and Di Maio's $wR_0$ separation property -/

section GlobalCoreGeneral

/-- The global relational core $\bigcap_{x \in X} \overline{\{x\}}$ of a topological space `X`,
defined as `TopologicalSpace.singletonClosureCore X`. -/
def globalCore (X : Type*) [TopologicalSpace X] : Set X :=
  TopologicalSpace.singletonClosureCore X

/-- Unfolding of `GoldbachAlexandroff.globalCore` as the intersection of all singleton closures. -/
theorem globalCore_def (X : Type*) [TopologicalSpace X] :
    globalCore X = ⋂ x : X, closure ({x} : Set X) :=
  TopologicalSpace.singletonClosureCore_def X

/-- Identification of `GoldbachAlexandroff.globalCore` with
`TopologicalSpace.singletonClosureCore`. -/
theorem globalCore_eq_singletonClosureCore (X : Type*) [TopologicalSpace X] :
    globalCore X = TopologicalSpace.singletonClosureCore X :=
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- A point `a` lies in `globalCore X` if and only if `a ∈ closure {x}` for every `x : X`. -/
@[simp, grind =]
theorem mem_globalCore_iff {a : X} :
    a ∈ globalCore X ↔ ∀ x : X, a ∈ closure ({x} : Set X) :=
  TopologicalSpace.mem_singletonClosureCore_iff

/-- `GoldbachAlexandroff.globalCore X` is closed in `X`. -/
@[simp]
theorem isClosed_globalCore : IsClosed (globalCore X) :=
  TopologicalSpace.isClosed_singletonClosureCore

/-- Di Maio's $wR_0$ property (`TopologicalSpace.WR0Space X`) holds if and only if
$\bigcap_{x \in X} \overline{\{x\}} = \emptyset$. -/
theorem wr0Space_iff_iInter_closure_singleton_eq_empty :
    TopologicalSpace.WR0Space X ↔ (⋂ x : X, closure ({x} : Set X)) = ∅ :=
  TopologicalSpace.wr0Space_iff

/-- `TopologicalSpace.WR0Space X` holds if and only if `globalCore X = ∅`. -/
theorem wr0Space_iff_globalCore_eq_empty :
    TopologicalSpace.WR0Space X ↔ globalCore X = ∅ :=
  TopologicalSpace.wr0Space_iff

/-- A topological space `X` fails `TopologicalSpace.WR0Space` if and only if `globalCore X` is
nonempty. -/
theorem not_wr0Space_iff_globalCore_nonempty :
    ¬ TopologicalSpace.WR0Space X ↔ (globalCore X).Nonempty :=
  TopologicalSpace.not_wr0Space_iff

/-- A topological space `X` fails `TopologicalSpace.WR0Space` if and only if `globalCore X ≠ ∅`. -/
theorem not_wr0Space_iff_globalCore_ne_empty :
    ¬ TopologicalSpace.WR0Space X ↔ globalCore X ≠ ∅ :=
  TopologicalSpace.not_wr0Space_iff.trans nonempty_iff_ne_empty

/-- Any topological space with nonempty `globalCore X` is connected. -/
theorem connectedSpace_of_globalCore_nonempty (h : (globalCore X).Nonempty) :
    ConnectedSpace X :=
  TopologicalSpace.connectedSpace_of_singletonClosureCore_nonempty h

end GlobalCoreGeneral

section GlobalCoreRelational

variable {X : Type*}

/-- Global core characterization: in `Topology.IsRelationalTopology R`, the global relational core
equals the set of points `R`-reachable from every point of `X`,
$K_R(X) = \{a \in X : \forall x \in X,\, x \leadsto_R a\}$. -/
theorem globalCore_eq_universally_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] :
    globalCore X = {a : X | ∀ x : X, Reachable R x a} :=
  Topology.IsRelationalTopology.singletonClosureCore_eq R

/-- Membership in `globalCore X` in `Topology.IsRelationalTopology R` holds if and only if `a` is
`R`-reachable from every `x : X`. -/
theorem mem_globalCore_iff_forall_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {a : X} :
    a ∈ globalCore X ↔ ∀ x : X, Reachable R x a :=
  Topology.IsRelationalTopology.mem_singletonClosureCore_iff R

/-- Equivalence of (1) `(globalCore X).Nonempty`, (2) existence of a universally `R`-reachable
point, and (3) failure of `TopologicalSpace.WR0Space X` in `Topology.IsRelationalTopology R`. -/
theorem globalCore_nonempty_tfae (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] :
    List.TFAE
      [(globalCore X).Nonempty,
        ∃ a : X, ∀ x : X, Reachable R x a,
        ¬ TopologicalSpace.WR0Space X] :=
  Topology.IsRelationalTopology.singletonClosureCore_nonempty_tfae R

/-- Equivalence of (1) `globalCore X ≠ ∅`, (2) existence of a universally `R`-reachable point, and
(3) failure of `TopologicalSpace.WR0Space X` in `Topology.IsRelationalTopology R`. -/
theorem globalCore_ne_empty_tfae (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] :
    List.TFAE
      [globalCore X ≠ ∅,
        ∃ a : X, ∀ x : X, Reachable R x a,
        ¬ TopologicalSpace.WR0Space X] := by
  tfae_have 1 ↔ 2 := by
    rw [← nonempty_iff_ne_empty]
    simp [Set.Nonempty, mem_globalCore_iff_forall_reachable R]
  tfae_have 1 ↔ 3 := not_wr0Space_iff_globalCore_ne_empty.symm
  tfae_finish

/-- On `RelSpace R`, `globalCore (RelSpace R)` equals the set of universally `R`-reachable points.
-/
theorem globalCore_relSpace_eq_universally_reachable (R : X → X → Prop) :
    globalCore (RelSpace R) = {a : RelSpace R | ∀ x : RelSpace R, Reachable R x a} :=
  globalCore_eq_universally_reachable (RelSpace.rel R)

/-- On `RelSpace R`, `a ∈ globalCore (RelSpace R)` holds if and only if `Reachable R x a` for every
`x : RelSpace R`. -/
theorem mem_globalCore_relSpace_iff_forall_reachable {R : X → X → Prop} {a : RelSpace R} :
    a ∈ globalCore (RelSpace R) ↔ ∀ x : RelSpace R, Reachable R x a :=
  mem_globalCore_iff_forall_reachable (RelSpace.rel R)

/-- Equivalence of `(globalCore (RelSpace R)).Nonempty`, existence of a universally `R`-reachable
point, and `¬ TopologicalSpace.WR0Space (RelSpace R)`. -/
theorem globalCore_relSpace_nonempty_tfae (R : X → X → Prop) :
    List.TFAE
      [(globalCore (RelSpace R)).Nonempty,
        ∃ a : RelSpace R, ∀ x : RelSpace R, Reachable R x a,
        ¬ TopologicalSpace.WR0Space (RelSpace R)] :=
  globalCore_nonempty_tfae (RelSpace.rel R)

/-- Equivalence of `globalCore (RelSpace R) ≠ ∅`, existence of a universally `R`-reachable point,
and `¬ TopologicalSpace.WR0Space (RelSpace R)`. -/
theorem globalCore_relSpace_ne_empty_tfae (R : X → X → Prop) :
    List.TFAE
      [globalCore (RelSpace R) ≠ ∅,
        ∃ a : RelSpace R, ∀ x : RelSpace R, Reachable R x a,
        ¬ TopologicalSpace.WR0Space (RelSpace R)] :=
  globalCore_ne_empty_tfae (RelSpace.rel R)

/-- Any two points belonging to `globalCore X` in `Topology.IsRelationalTopology R` are mutually
`R`-reachable. -/
theorem mutual_reachable_of_mem_globalCore (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {a b : X}
    (ha : a ∈ globalCore X) (hb : b ∈ globalCore X) :
    Reachable R a b ∧ Reachable R b a :=
  Topology.IsRelationalTopology.mutual_reflTransGen_of_mem_singletonClosureCore R ha hb

/-- `globalCore X` is forward-invariant under multi-step reachability `Reachable R` in
`Topology.IsRelationalTopology R`. -/
theorem mem_globalCore_of_reachable (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] {a z : X}
    (ha : a ∈ globalCore X) (haz : Reachable R a z) :
    z ∈ globalCore X :=
  Topology.IsRelationalTopology.mem_singletonClosureCore_of_reflTransGen R ha haz

/-- Combined internal structure of `globalCore X` in `Topology.IsRelationalTopology R`: any two core
points are mutually `R`-reachable, and `globalCore X` is forward-invariant under `Reachable R`
(holding unconditionally without assuming `globalCore X` is nonempty). -/
theorem globalCore_mutually_reachable_and_forward_invariant (R : X → X → Prop) [TopologicalSpace X]
    [Topology.IsRelationalTopology R] :
    (∀ a ∈ globalCore X, ∀ b ∈ globalCore X, Reachable R a b ∧ Reachable R b a) ∧
      (∀ a ∈ globalCore X, ∀ z : X, Reachable R a z → z ∈ globalCore X) :=
  ⟨fun _ ha _ hb ↦ mutual_reachable_of_mem_globalCore R ha hb,
    fun _ ha _ haz ↦ mem_globalCore_of_reachable R ha haz⟩

/-- On `RelSpace R`, any two points in `globalCore (RelSpace R)` are mutually `R`-reachable. -/
theorem mutual_reachable_of_mem_globalCore_relSpace {R : X → X → Prop} {a b : RelSpace R}
    (ha : a ∈ globalCore (RelSpace R)) (hb : b ∈ globalCore (RelSpace R)) :
    Reachable R a b ∧ Reachable R b a :=
  mutual_reachable_of_mem_globalCore (RelSpace.rel R) ha hb

/-- On `RelSpace R`, `globalCore (RelSpace R)` is forward-invariant under `Reachable R`. -/
theorem mem_globalCore_relSpace_of_reachable {R : X → X → Prop} {a z : RelSpace R}
    (ha : a ∈ globalCore (RelSpace R)) (haz : Reachable R a z) :
    z ∈ globalCore (RelSpace R) :=
  mem_globalCore_of_reachable (RelSpace.rel R) ha haz

/-- Combined mutual reachability and forward `Reachable R`-invariance of `globalCore (RelSpace R)`.
-/
theorem globalCore_relSpace_mutually_reachable_and_forward_invariant (R : X → X → Prop) :
    (∀ a ∈ globalCore (RelSpace R), ∀ b ∈ globalCore (RelSpace R),
        Reachable R a b ∧ Reachable R b a) ∧
      (∀ a ∈ globalCore (RelSpace R), ∀ z : RelSpace R,
        Reachable R a z → z ∈ globalCore (RelSpace R)) :=
  globalCore_mutually_reachable_and_forward_invariant (RelSpace.rel R)

end GlobalCoreRelational

end GoldbachAlexandroff
