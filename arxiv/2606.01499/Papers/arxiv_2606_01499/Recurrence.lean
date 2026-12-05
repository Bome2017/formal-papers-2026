module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.Center
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2606_01499.RecurrenceBase

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# System Properties, Limit-Set Chain Transitivity, and One-Step Depth Operators

This module formalizes the system-level recurrence theory from Section 2 and the one-step depth
operators from Section 4 of Ethan Akin, *Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), and
re-exports `Papers.«arxiv-2606.01499».RecurrenceBase`:

1. Global and closed $f$-invariant subset properties: minimality (`IsMinimal`, `IsMinimalSubset`),
   topological transitivity (`IsTopologicallyTransitive`, `IsTopologicallyTransitiveSubset`),
   centrality (`IsCentral`, `IsCentralSubset`), and chain transitivity (`IsChainTransitive`,
   `IsChainTransitiveSubset`) via `restrictHomeo`.
2. $G_\delta$ countable-basis formulas for `transitivePts` and `Dynamics.recurrentSet`,
   density/nonemptiness characterizations, symmetries under $f^{-1}$, non-transitivity of
   `zStarShift`, the periodic-orbit vs. perfect-space dichotomy, periodicity of recurrent points in
   countable systems, existence of recurrent points, chain transitivity of systems with a unique
   fixed recurrent point, and chain transitivity of $\omega$-limit sets.
3. One-step operators `cbStep` ($z_{\mathrm{CB}}$), `nwStep` ($z_{\mathrm{BN}}$), `blStep`
   ($z_{\mathrm{BL}}$), `blPMStep` ($z_{\mathrm{BL}\pm}$), and Birkhoff center `xiCenter` ($\xi$),
   including symmetry of $\xi(X)$, the isolated-periodic characterization, and the inclusion chain
   $\xi(X) \subseteq z_{\mathrm{BL}}(X) \subseteq z_{\mathrm{BL}\pm}(X) \subseteq
   z_{\mathrm{BN}}(X) \subseteq z_{\mathrm{CB}}(X)$.

## Main declarations

- `IsMinimal`, `IsTopologicallyTransitive`, `IsCentral`, `IsChainTransitive`,
  `IsClosedInvariant`, `restrictHomeo`, `IsMinimalSubset`, `IsTopologicallyTransitiveSubset`,
  `IsCentralSubset`, `IsChainTransitiveSubset`: global and restricted dynamical notions.
- `transitivePts_eq_iInter_countableBasis`, `recurrentSet_eq_iInter_countableBasis`,
  `not_isTopologicallyTransitive_zStarShift`, `isPeriodic_or_perfect_of_isTopologicallyTransitive`,
  `isPeriodicPt_of_isRecurrentPt_of_countable`, `exists_isRecurrentPt`: $G_\delta$ formulas and
  recurrence dichotomies.
- `isChainTransitive_of_unique_fixed_recurrent`, `omegaLimitSet_isClosedInvariant`,
  `isChainTransitiveSubset_omegaLimitSet`, `wandersTo_of_mem_omegaLimitSet`,
  `omegaLimitSet_subset_nonwanderingSet`: chain transitivity of unique-recurrent systems and
  $\omega$-limit sets.
- `cbStep`, `nwStep`, `blStep`, `blPMStep`, `xiCenter`, `xiCenter_eq_closure_alpha_recurrent`,
  `mem_nonwanderingSet_iff_isPeriodicPt_of_isolated`,
  `xiCenter_subset_chain_of_no_isolated_periodicPts`: one-step depth operators and inclusion
  hierarchy.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex` (with foundational
definitions in `RecurrenceBase`):

- `def1.01`, `eq1.10`: `IsMinimal`, `IsTopologicallyTransitive`, `IsCentral`, `IsChainTransitive`,
  `IsClosedInvariant`, `restrictHomeo`, `IsMinimalSubset`, `IsTopologicallyTransitiveSubset`,
  `IsCentralSubset`, `IsChainTransitiveSubset`, `transitivePts_eq_iInter_countableBasis`,
  `recurrentSet_eq_iInter_countableBasis`, `not_isTopologicallyTransitive_zStarShift`,
  `isPeriodic_or_perfect_of_isTopologicallyTransitive`,
  `isPeriodicPt_of_isRecurrentPt_of_countable`, `exists_isRecurrentPt`.
- `lem1.01a`: `isChainTransitive_of_unique_fixed_recurrent`.
- `theo1.02`: `omegaLimitSet_isClosedInvariant`, `isChainTransitiveSubset_omegaLimitSet`,
  `wandersTo_of_mem_omegaLimitSet`, `omegaLimitSet_subset_nonwanderingSet`.
- `eq3.01`, `eq3.02`: `cbStep`, `nwStep`, `blStep`, `blPMStep`, `xiCenter`,
  `xiCenter_eq_closure_alpha_recurrent`, `mem_nonwanderingSet_iff_isPeriodicPt_of_isolated`,
  `xiCenter_subset_chain_of_no_isolated_periodicPts`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace
open scoped Topology OnePoint Uniformity SetRel

section SystemProperties

variable {X : Type*}

/-- A dynamical system $(X, f)$ is minimal if every positive-time forward orbit is dense in $X$. -/
def IsMinimal [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ x : X, Dense (orbit f x)

/-- Definitional unfolding of `IsMinimal`. -/
lemma isMinimal_def [TopologicalSpace X] (f : X ≃ₜ X) :
    IsMinimal f = (∀ x : X, Dense (orbit f x)) :=
  rfl

/-- Simp characterization of `IsMinimal`. -/
@[simp, grind =]
lemma isMinimal_iff [TopologicalSpace X] {f : X ≃ₜ X} :
    IsMinimal f ↔ ∀ x : X, Dense (orbit f x) :=
  Iff.rfl

/-- A dynamical system $(X, f)$ is topologically transitive if $y \in \mathcal{N}f(x)$ for every
pair $x, y \in X$. -/
def IsTopologicallyTransitive [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ x y : X, WandersTo f x y

/-- Definitional unfolding of `IsTopologicallyTransitive`. -/
lemma isTopologicallyTransitive_def [TopologicalSpace X] (f : X ≃ₜ X) :
    IsTopologicallyTransitive f = (∀ x y : X, WandersTo f x y) :=
  rfl

/-- Simp characterization of `IsTopologicallyTransitive`. -/
@[simp, grind =]
lemma isTopologicallyTransitive_iff [TopologicalSpace X] {f : X ≃ₜ X} :
    IsTopologicallyTransitive f ↔ ∀ x y : X, WandersTo f x y :=
  Iff.rfl

/-- A dynamical system $(X, f)$ is central if every point $x \in X$ is nonwandering. -/
def IsCentral [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ x : X, Dynamics.IsNonwanderingPt f x

/-- Definitional unfolding of `IsCentral`. -/
lemma isCentral_def [TopologicalSpace X] (f : X ≃ₜ X) :
    IsCentral f = (∀ x : X, Dynamics.IsNonwanderingPt f x) :=
  rfl

/-- Simp characterization of `IsCentral`. -/
@[simp, grind =]
lemma isCentral_iff [TopologicalSpace X] {f : X ≃ₜ X} :
    IsCentral f ↔ ∀ x : X, Dynamics.IsNonwanderingPt f x :=
  Iff.rfl

/-- A dynamical system $(X, f)$ is chain transitive if $y \in \mathcal{C}f(x)$ for every pair
$x, y \in X$. -/
def IsChainTransitive [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ x y : X, ChainReaches f x y

/-- Definitional unfolding of `IsChainTransitive`. -/
lemma isChainTransitive_def [TopologicalSpace X] (f : X ≃ₜ X) :
    IsChainTransitive f = (∀ x y : X, ChainReaches f x y) :=
  rfl

/-- Simp characterization of `IsChainTransitive`. -/
@[simp, grind =]
lemma isChainTransitive_iff [TopologicalSpace X] {f : X ≃ₜ X} :
    IsChainTransitive f ↔ ∀ x y : X, ChainReaches f x y :=
  Iff.rfl

/-- A subset $A \subseteq X$ is closed and $f$-invariant when $A$ is closed and $f(A) = A$. -/
def IsClosedInvariant [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) : Prop :=
  IsClosed A ∧ f '' A = A

/-- Definitional unfolding of `IsClosedInvariant`. -/
lemma isClosedInvariant_def [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) :
    IsClosedInvariant f A = (IsClosed A ∧ f '' A = A) :=
  rfl

/-- Simp characterization of `IsClosedInvariant`. -/
@[simp, grind =]
lemma isClosedInvariant_iff [TopologicalSpace X] {f : X ≃ₜ X} {A : Set X} :
    IsClosedInvariant f A ↔ IsClosed A ∧ f '' A = A :=
  Iff.rfl

/-- Backward invariance of a subset $A$ under a homeomorphism $f$ satisfying $f(A) = A$. -/
lemma mapsTo_symm_of_image_eq {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X}
    (hA : f '' A = A) {x : X} (hx : x ∈ A) : f.symm x ∈ A := by
  rcases hA.symm.subset hx with ⟨y, hy, hyx⟩
  rw [← hyx, f.symm_apply_apply]
  exact hy

/-- Restriction of a homeomorphism $f : X \simeqₜ X$ to an $f$-invariant subset $A$ satisfying
$f(A) = A$. -/
def restrictHomeo [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X} (hA : f '' A = A) : A ≃ₜ A where
  toFun x := ⟨f x.1, hA.subset (mem_image_of_mem f x.2)⟩
  invFun x := ⟨f.symm x.1, mapsTo_symm_of_image_eq f hA x.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv x := Subtype.ext (f.apply_symm_apply x.1)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying value of `restrictHomeo`. -/
@[simp]
lemma coe_restrictHomeo_apply [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X} (hA : f '' A = A)
    (x : A) : (restrictHomeo f hA x : X) = f x.1 :=
  rfl

/-- Underlying value of `(restrictHomeo f hA).symm`. -/
@[simp]
lemma coe_restrictHomeo_symm_apply [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X}
    (hA : f '' A = A) (x : A) : ((restrictHomeo f hA).symm x : X) = f.symm x.1 :=
  rfl

/-- Underlying value of iterates of `restrictHomeo`. -/
@[simp]
lemma coe_restrictHomeo_iterate [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X} (hA : f '' A = A)
    (n : ℕ) (x : A) : ((restrictHomeo f hA)^[n] x : X) = f^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_restrictHomeo_apply, ih]

/-- Underlying value of iterates of `(restrictHomeo f hA).symm`. -/
@[simp]
lemma coe_restrictHomeo_symm_iterate [TopologicalSpace X] (f : X ≃ₜ X) {A : Set X}
    (hA : f '' A = A) (n : ℕ) (x : A) :
    (((restrictHomeo f hA).symm)^[n] x : X) = f.symm^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_restrictHomeo_symm_apply, ih]

/-- A subset $A \subseteq X$ is minimal when it is closed, $f$-invariant, and $(A, f|_A)$ is
minimal. -/
def IsMinimalSubset [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) : Prop :=
  ∃ h : IsClosedInvariant f A, IsMinimal (restrictHomeo f h.2)

/-- Definitional unfolding of `IsMinimalSubset`. -/
lemma isMinimalSubset_def [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) :
    IsMinimalSubset f A = ∃ h : IsClosedInvariant f A, IsMinimal (restrictHomeo f h.2) :=
  rfl

/-- A subset $A \subseteq X$ is topologically transitive when it is closed, $f$-invariant, and
$(A, f|_A)$ is topologically transitive. -/
def IsTopologicallyTransitiveSubset [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) : Prop :=
  ∃ h : IsClosedInvariant f A, IsTopologicallyTransitive (restrictHomeo f h.2)

/-- Definitional unfolding of `IsTopologicallyTransitiveSubset`. -/
lemma isTopologicallyTransitiveSubset_def [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) :
    IsTopologicallyTransitiveSubset f A =
      ∃ h : IsClosedInvariant f A, IsTopologicallyTransitive (restrictHomeo f h.2) :=
  rfl

/-- A subset $A \subseteq X$ is central when it is closed, $f$-invariant, and $(A, f|_A)$ is
central. -/
def IsCentralSubset [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) : Prop :=
  ∃ h : IsClosedInvariant f A, IsCentral (restrictHomeo f h.2)

/-- Definitional unfolding of `IsCentralSubset`. -/
lemma isCentralSubset_def [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) :
    IsCentralSubset f A = ∃ h : IsClosedInvariant f A, IsCentral (restrictHomeo f h.2) :=
  rfl

/-- A subset $A \subseteq X$ is chain transitive when it is closed, $f$-invariant, and $(A, f|_A)$
is chain transitive. -/
def IsChainTransitiveSubset [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) : Prop :=
  ∃ h : IsClosedInvariant f A, IsChainTransitive (restrictHomeo f h.2)

/-- Definitional unfolding of `IsChainTransitiveSubset`. -/
lemma isChainTransitiveSubset_def [TopologicalSpace X] (f : X ≃ₜ X) (A : Set X) :
    IsChainTransitiveSubset f A =
      ∃ h : IsClosedInvariant f A, IsChainTransitive (restrictHomeo f h.2) :=
  rfl

/-- Reduction of `IsMinimalSubset` given `hA : IsClosedInvariant f A`. -/
theorem IsClosedInvariant.isMinimalSubset_iff [TopologicalSpace X] {f : X ≃ₜ X} {A : Set X}
    (hA : IsClosedInvariant f A) :
    IsMinimalSubset f A ↔ IsMinimal (restrictHomeo f hA.2) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- Reduction of `IsTopologicallyTransitiveSubset` given `hA : IsClosedInvariant f A`. -/
theorem IsClosedInvariant.isTopologicallyTransitiveSubset_iff [TopologicalSpace X] {f : X ≃ₜ X}
    {A : Set X} (hA : IsClosedInvariant f A) :
    IsTopologicallyTransitiveSubset f A ↔ IsTopologicallyTransitive (restrictHomeo f hA.2) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- Reduction of `IsCentralSubset` given `hA : IsClosedInvariant f A`. -/
theorem IsClosedInvariant.isCentralSubset_iff [TopologicalSpace X] {f : X ≃ₜ X} {A : Set X}
    (hA : IsClosedInvariant f A) :
    IsCentralSubset f A ↔ IsCentral (restrictHomeo f hA.2) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- Reduction of `IsChainTransitiveSubset` given `hA : IsClosedInvariant f A`. -/
theorem IsClosedInvariant.isChainTransitiveSubset_iff [TopologicalSpace X] {f : X ≃ₜ X}
    {A : Set X} (hA : IsClosedInvariant f A) :
    IsChainTransitiveSubset f A ↔ IsChainTransitive (restrictHomeo f hA.2) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

section Characterizations

variable [TopologicalSpace X]

/-- A system $(X, f)$ is minimal if and only if $\mathrm{Trans}_f = X$. -/
theorem isMinimal_iff_transitivePts_eq_univ (f : X ≃ₜ X) :
    IsMinimal f ↔ transitivePts f = Set.univ := by
  rw [isMinimal_iff, eq_univ_iff_forall]
  constructor
  · intro h x
    rw [mem_transitivePts_iff, eq_univ_iff_forall]
    intro y
    rw [mem_omegaLimitSet_iff_isOpen]
    intro V hVo hyV N
    rcases (h (f^[N] x)).exists_mem_open hVo ⟨y, hyV⟩ with ⟨z, ⟨m, hm, rfl⟩, hzV⟩
    refine ⟨m + N, Nat.le_add_left N m, ?_⟩
    rwa [Function.iterate_add_apply]
  · intro h x
    rw [dense_iff_inter_open]
    intro V hVo ⟨y, hyV⟩
    have hy : y ∈ omegaLimitSet f x := (h x) ▸ mem_univ y
    rcases mem_omegaLimitSet_iff_isOpen.mp hy V hVo hyV 1 with ⟨n, hn, hfn⟩
    exact ⟨f^[n] x, hfn, n, hn, rfl⟩

/-- On a compact space $X$, $(X, f)$ is minimal iff $X$ is the only nonempty closed
$f$-invariant subset. -/
theorem isMinimal_iff_unique_closedInvariant [CompactSpace X] (f : X ≃ₜ X) :
    IsMinimal f ↔ ∀ K : Set X, IsClosed K → f '' K = K → K.Nonempty → K = Set.univ := by
  constructor
  · intro hmin K hKcl hKinv ⟨x, hxK⟩
    have horb : orbit f x ⊆ K := by
      rintro y ⟨n, _, rfl⟩
      have hmaps : MapsTo f K K := fun z hz ↦ hKinv ▸ mem_image_of_mem f hz
      exact hmaps.iterate n hxK
    exact Subset.antisymm (subset_univ K)
      ((hmin x).closure_eq ▸ closure_minimal horb hKcl)
  · intro huniq x
    have hK : omegaLimitSet f x = Set.univ :=
      huniq (omegaLimitSet f x) (isClosed_omegaLimitSet f x)
        (image_omegaLimitSet_eq f x) (nonempty_omegaLimitSet f x)
    have hsub : omegaLimitSet f x ⊆ closure (orbit f x) := by
      rw [omegaLimitSet_eq_iInter_pos]
      refine iInter₂_subset_of_subset 1 le_rfl (closure_mono ?_)
      rintro y ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    rw [dense_iff_closure_eq]
    exact Subset.antisymm (subset_univ _) (hK ▸ hsub)

/-- Open-set characterization of topological transitivity. -/
theorem isTopologicallyTransitive_iff_forall_open (f : X ≃ₜ X) :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ k : ℕ, 1 ≤ k ∧ (U ∩ f^[k] ⁻¹' V).Nonempty := by
  constructor
  · intro h U V hUo ⟨x, hxU⟩ hVo ⟨y, hyV⟩
    rcases h x y U V hUo hxU hVo hyV with ⟨z, hzU, k, hk, hfk⟩
    exact ⟨k, hk, z, hzU, hfk⟩
  · intro h x y U V hUo hxU hVo hyV
    rcases h U V hUo ⟨x, hxU⟩ hVo ⟨y, hyV⟩ with ⟨k, hk, z, hzU, hfk⟩
    exact ⟨z, hzU, k, hk, hfk⟩

/-- Infinite-hitting-time characterization of topological transitivity. -/
theorem isTopologicallyTransitive_iff_forall_open_infinite (f : X ≃ₜ X) :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        Set.Infinite {k : ℕ | 1 ≤ k ∧ (U ∩ f^[k] ⁻¹' V).Nonempty} := by
  refine ⟨fun h U V hUo hUne hVo hVne ↦ ?_, fun h ↦
    (isTopologicallyTransitive_iff_forall_open f).mpr fun U V hUo hUne hVo hVne ↦
      (h U V hUo hUne hVo hVne).nonempty⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  let U' : Set X := f.symm^[N] ⁻¹' U
  have hU'o : IsOpen U' := hUo.preimage (f.symm.continuous.iterate N)
  have hU'ne : U'.Nonempty := by
    rcases hUne with ⟨u, hu⟩
    refine ⟨f^[N] u, ?_⟩
    change f.symm^[N] (f^[N] u) ∈ U
    rwa [homeomorph_symm_iterate_iterate]
  rcases (isTopologicallyTransitive_iff_forall_open f).mp h U' V hU'o hU'ne hVo hVne with
    ⟨m, hm1, w, hwU', hfwV⟩
  refine ⟨m + N, ⟨by omega, f.symm^[N] w, hwU', ?_⟩, by omega⟩
  change f^[m + N] (f.symm^[N] w) ∈ V
  rwa [Function.iterate_add_apply, homeomorph_iterate_symm_iterate]

/-- Basis formula for `transitivePts f`:
$\mathrm{Trans}_f = \bigcap_{U \in \mathcal{B},\,U \neq \emptyset,\,N \in \mathbb{N}}
\bigcup_{k \ge N} f^{-[k]}(U)$. -/
theorem transitivePts_eq_iInter_of_isTopologicalBasis (f : X → X) {B : Set (Set X)}
    (hB : IsTopologicalBasis B) :
    transitivePts f =
      ⋂ U ∈ {b ∈ B | b.Nonempty}, ⋂ N : ℕ, ⋃ k ≥ N, f^[k] ⁻¹' U := by
  ext x
  simp only [mem_transitivePts_iff, eq_univ_iff_forall, mem_iInter, mem_sep_iff,
    mem_iUnion, mem_preimage, exists_prop]
  constructor
  · intro hx U ⟨hUB, y, hyU⟩ N
    exact mem_omegaLimitSet_iff_isOpen.mp (hx y) U (hB.isOpen hUB) hyU N
  · intro hx y
    rw [mem_omegaLimitSet_iff_isOpen]
    intro V hVo hyV N
    rcases hB.mem_nhds_iff.mp (hVo.mem_nhds hyV) with ⟨U, hUB, hyU, hUV⟩
    rcases hx U ⟨hUB, y, hyU⟩ N with ⟨k, hkN, hfk⟩
    exact ⟨k, hkN, hUV hfk⟩

/-- Countable-basis formula for `transitivePts f` in a second-countable space. -/
theorem transitivePts_eq_iInter_countableBasis [SecondCountableTopology X] (f : X → X) :
    transitivePts f =
      ⋂ U ∈ {b ∈ TopologicalSpace.countableBasis X | b.Nonempty},
        ⋂ N : ℕ, ⋃ k ≥ N, f^[k] ⁻¹' U :=
  transitivePts_eq_iInter_of_isTopologicalBasis f (isBasis_countableBasis X)

/-- Positively indexed countable-basis formula for `transitivePts f`. -/
theorem transitivePts_eq_iInter_countableBasis_pos [SecondCountableTopology X] (f : X → X) :
    transitivePts f =
      ⋂ U ∈ {b ∈ TopologicalSpace.countableBasis X | b.Nonempty},
        ⋂ (N : ℕ) (_ : 1 ≤ N), ⋃ k ≥ N, f^[k] ⁻¹' U := by
  rw [transitivePts_eq_iInter_countableBasis]
  ext x
  simp only [mem_iInter, mem_iUnion, mem_preimage, exists_prop]
  refine ⟨fun h U hU N _ ↦ h U hU N, fun h U hU N ↦ ?_⟩
  rcases h U hU (max 1 N) (le_max_left 1 N) with ⟨k, hk, hfk⟩
  exact ⟨k, le_trans (le_max_right 1 N) hk, hfk⟩

/-- In a second-countable space, `transitivePts f` is a $G_\delta$ subset for continuous $f$. -/
theorem isGδ_transitivePts [SecondCountableTopology X] {f : X → X} (hf : Continuous f) :
    IsGδ (transitivePts f) := by
  rw [transitivePts_eq_iInter_countableBasis]
  have hcount : {b ∈ TopologicalSpace.countableBasis X | b.Nonempty}.Countable :=
    (countable_countableBasis X).mono (sep_subset _ _)
  have hsubcount : Countable {b ∈ TopologicalSpace.countableBasis X | b.Nonempty} :=
    hcount.to_subtype
  rw [biInter_eq_iInter]
  refine IsGδ.iInter fun U ↦ IsGδ.iInter fun N ↦ IsOpen.isGδ ?_
  exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    (isOpen_of_mem_countableBasis U.2.1).preimage (hf.iterate k)

/-- If $(X, f)$ is topologically transitive on a second-countable Baire space, then
`transitivePts f` belongs to `residual X`. -/
theorem transitivePts_mem_residual_of_isTopologicallyTransitive [SecondCountableTopology X]
    [BaireSpace X] {f : X ≃ₜ X} (hf : IsTopologicallyTransitive f) :
    transitivePts f ∈ residual X := by
  rw [transitivePts_eq_iInter_countableBasis]
  have hcount : {b ∈ TopologicalSpace.countableBasis X | b.Nonempty}.Countable :=
    (countable_countableBasis X).mono (sep_subset _ _)
  have hsubcount : Countable {b ∈ TopologicalSpace.countableBasis X | b.Nonempty} :=
    hcount.to_subtype
  rw [biInter_eq_iInter]
  have hdense : Dense (⋂ U : {b ∈ TopologicalSpace.countableBasis X | b.Nonempty},
      ⋂ N : ℕ, ⋃ k ≥ N, f^[k] ⁻¹' U.1) := by
    have heq : (⋂ U : {b ∈ TopologicalSpace.countableBasis X | b.Nonempty},
        ⋂ N : ℕ, ⋃ k ≥ N, f^[k] ⁻¹' U.1) =
        ⋂ p : {b ∈ TopologicalSpace.countableBasis X | b.Nonempty} × ℕ,
          ⋃ k ≥ p.2, f^[k] ⁻¹' p.1.1 := by
      ext x; simp [Prod.forall]
    rw [heq]
    refine dense_iInter_of_isOpen (fun p ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
      (isOpen_of_mem_countableBasis p.1.2.1).preimage (f.continuous.iterate k)) (fun p ↦ ?_)
    rw [dense_iff_inter_open]
    intro V hVo hVne
    rcases (isTopologicallyTransitive_iff_forall_open_infinite f).mp hf V p.1.1 hVo hVne
      (isOpen_of_mem_countableBasis p.1.2.1) p.1.2.2 |>.exists_gt p.2 with ⟨k, hk, hgt⟩
    rcases hk.2 with ⟨z, hzV, hfz⟩
    exact ⟨z, hzV, mem_iUnion₂.mpr ⟨k, hgt.le, hfz⟩⟩
  refine residual_of_dense_Gδ ?_ hdense
  refine IsGδ.iInter fun U ↦ IsGδ.iInter fun N ↦ IsOpen.isGδ ?_
  exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    (isOpen_of_mem_countableBasis U.2.1).preimage (f.continuous.iterate k)

/-- On a compact metrizable space, topological transitivity implies density of `transitivePts`. -/
theorem dense_transitivePts_of_isTopologicallyTransitive [CompactSpace X] [MetrizableSpace X]
    {f : X ≃ₜ X} (hf : IsTopologicallyTransitive f) : Dense (transitivePts f) :=
  dense_of_mem_residual (transitivePts_mem_residual_of_isTopologicallyTransitive hf)

/-- On a nonempty compact metrizable space, $(X, f)$ is topologically transitive if and only if
`transitivePts f` is nonempty. -/
theorem isTopologicallyTransitive_iff_nonempty_transitivePts [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (f : X ≃ₜ X) : IsTopologicallyTransitive f ↔ (transitivePts f).Nonempty := by
  constructor
  · intro hf
    exact (dense_transitivePts_of_isTopologicallyTransitive hf).nonempty
  · rintro ⟨x, hx⟩ y z U V hUo hyU hVo hzV
    have hy : y ∈ omegaLimitSet f x := hx ▸ mem_univ y
    have hz : z ∈ omegaLimitSet f x := hx ▸ mem_univ z
    rcases mem_omegaLimitSet_iff_isOpen.mp hy U hUo hyU 1 with ⟨m, _, hfm⟩
    rcases mem_omegaLimitSet_iff_isOpen.mp hz V hVo hzV (m + 1) with ⟨n, hn, hfn⟩
    refine ⟨f^[m] x, hfm, n - m, by omega, ?_⟩
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- A system $(X, f)$ is central if and only if $\Omega(f) = X$. -/
theorem isCentral_iff_nonwanderingSet_eq_univ (f : X ≃ₜ X) :
    IsCentral f ↔ Dynamics.nonwanderingSet f = Set.univ := by
  rw [isCentral_iff, eq_univ_iff_forall]
  rfl

/-- Open-set characterization of centrality. -/
theorem isCentral_iff_forall_open (f : X ≃ₜ X) :
    IsCentral f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ k : ℕ, 1 ≤ k ∧ (U ∩ f^[k] ⁻¹' U).Nonempty := by
  rw [isCentral_iff]
  constructor
  · intro h U hUo ⟨x, hxU⟩
    exact Dynamics.isNonwanderingPt_iff_isOpen.mp (h x) U hUo hxU
  · intro h x
    rw [Dynamics.isNonwanderingPt_iff_isOpen]
    intro U hUo hxU
    exact h U hUo ⟨x, hxU⟩

/-- Infinite-return-time characterization of centrality. -/
theorem isCentral_iff_forall_open_infinite (f : X ≃ₜ X) :
    IsCentral f ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        Set.Infinite {k : ℕ | 1 ≤ k ∧ (U ∩ f^[k] ⁻¹' U).Nonempty} := by
  refine ⟨fun h U hUo hUne ↦ ?_, fun h ↦ (isCentral_iff_forall_open f).mpr fun U hUo hUne ↦
    (h U hUo hUne).nonempty⟩
  have hstep : ∀ m : ℕ, ∃ k ≥ m, 1 ≤ k ∧ (U ∩ f^[k] ⁻¹' U).Nonempty := by
    intro m
    induction m with
    | zero =>
      rcases (isCentral_iff_forall_open f).mp h U hUo hUne with ⟨k, hk1, hne⟩
      exact ⟨k, Nat.zero_le k, hk1, hne⟩
    | succ m ih =>
      rcases ih with ⟨k, hkm, hk1, z, hzU, hfkz⟩
      let W : Set X := U ∩ f^[k] ⁻¹' U
      have hWo : IsOpen W := hUo.inter (hUo.preimage (f.continuous.iterate k))
      rcases (isCentral_iff_forall_open f).mp h W hWo ⟨z, hzU, hfkz⟩ with
        ⟨j, hj1, w, hwW, hfjW⟩
      refine ⟨k + j, by omega, by omega, w, hwW.1, ?_⟩
      change f^[k + j] w ∈ U
      rw [Function.iterate_add_apply]
      exact hfjW.2
  rw [Set.infinite_iff_exists_gt]
  intro N
  rcases hstep (N + 1) with ⟨k, hkN, hk1, hne⟩
  exact ⟨k, ⟨hk1, hne⟩, by omega⟩

/-- Basis $G_\delta$ formula for `Dynamics.recurrentSet f` on a metric space. -/
theorem recurrentSet_eq_iInter_of_isTopologicalBasis {Y : Type*} [MetricSpace Y] (f : Y → Y)
    {B : Set (Set Y)} (hB : IsTopologicalBasis B) :
    Dynamics.recurrentSet f =
      ⋂ (n : ℕ) (_ : 1 ≤ n) (N : ℕ) (_ : 1 ≤ N),
        ⋃ U ∈ {b ∈ B | b.Nonempty ∧ Bornology.IsBounded b ∧ Metric.diam b < 1 / (n : ℝ)},
          ⋃ k ≥ N, U ∩ f^[k] ⁻¹' U := by
  ext x
  simp only [Dynamics.mem_recurrentSet_iff, mem_iInter, mem_iUnion, mem_sep_iff,
    mem_inter_iff, mem_preimage, exists_prop]
  constructor
  · intro hx n hn N _
    have hr : (0 : ℝ) < 1 / (3 * (n : ℝ)) := by positivity
    rcases hB.mem_nhds_iff.mp (Metric.ball_mem_nhds x hr) with ⟨U, hUB, hxU, hUball⟩
    have hUbnd : Bornology.IsBounded U := Metric.isBounded_ball.subset hUball
    have hUdiam : Metric.diam U < 1 / (n : ℝ) := by
      have h1 : Metric.diam U ≤ Metric.diam (Metric.ball x (1 / (3 * (n : ℝ)))) :=
        Metric.diam_mono hUball Metric.isBounded_ball
      have h2 : Metric.diam (Metric.ball x (1 / (3 * (n : ℝ)))) ≤ 2 * (1 / (3 * (n : ℝ))) :=
        Metric.diam_ball hr.le
      have hn_pos : (0 : ℝ) < n := by positivity
      have h3 : 2 * (1 / (3 * (n : ℝ))) < 1 / (n : ℝ) := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) hn_pos]
        linarith
      linarith
    rcases Dynamics.isRecurrentPt_iff_isOpen.mp hx U (hB.isOpen hUB) hxU N with ⟨k, hkN, hfk⟩
    exact ⟨U, ⟨hUB, ⟨x, hxU⟩, hUbnd, hUdiam⟩, k, hkN, hxU, hfk⟩
  · intro hx
    rw [Dynamics.isRecurrentPt_iff_isOpen]
    intro O hOo hxO M
    rcases Metric.isOpen_iff.mp hOo x hxO with ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    rcases hx (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (max M 1) (le_max_right M 1) with
      ⟨U, ⟨_, _, hUbnd, hUdiam⟩, k, hkM, hxU, hfkU⟩
    refine ⟨k, le_trans (le_max_left M 1) hkM, hball ?_⟩
    rw [Metric.mem_ball]
    have hdist : dist (f^[k] x) x ≤ Metric.diam U := Metric.dist_le_diam_of_mem hUbnd hfkU hxU
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by simpa using hn
    exact lt_of_le_of_lt hdist (lt_trans hUdiam (by exact_mod_cast h1))

/-- Compact metric countable-basis formula for `Dynamics.recurrentSet f`. -/
theorem recurrentSet_eq_iInter_countableBasis {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : Y → Y) :
    Dynamics.recurrentSet f =
      ⋂ (n : ℕ) (_ : 1 ≤ n) (N : ℕ) (_ : 1 ≤ N),
        ⋃ U ∈ {b ∈ TopologicalSpace.countableBasis Y |
            b.Nonempty ∧ Metric.diam b < 1 / (n : ℝ)},
          ⋃ k ≥ N, U ∩ f^[k] ⁻¹' U := by
  rw [recurrentSet_eq_iInter_of_isTopologicalBasis f (isBasis_countableBasis Y)]
  simp only [Bornology.IsBounded.all, true_and]

/-- In a second-countable metric space, `Dynamics.recurrentSet f` is $G_\delta$ for continuous $f$.
-/
theorem isGδ_recurrentSet {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y] {f : Y → Y}
    (hf : Continuous f) : IsGδ (Dynamics.recurrentSet f) := by
  rw [recurrentSet_eq_iInter_of_isTopologicalBasis f (isBasis_countableBasis Y)]
  refine IsGδ.iInter fun n ↦ IsGδ.iInter fun _ ↦ IsGδ.iInter fun N ↦ IsGδ.iInter fun _ ↦
    IsOpen.isGδ ?_
  refine isOpen_biUnion fun U hU ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ ?_
  exact (isOpen_of_mem_countableBasis hU.1).inter
    ((isOpen_of_mem_countableBasis hU.1).preimage (hf.iterate k))

/-- On a compact metrizable space, $(X, f)$ is central if and only if `Dynamics.recurrentSet f`
is dense in $X$. -/
theorem isCentral_iff_dense_recurrentSet [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X) :
    IsCentral f ↔ Dense (Dynamics.recurrentSet f) := by
  rw [isCentral_iff_nonwanderingSet_eq_univ,
    Dynamics.nonwanderingSet_eq_univ_iff_closure_recurrentSet_eq_univ f.continuous,
    dense_iff_closure_eq]

/-- Metric $\varepsilon$-chain characterization of `IsChainTransitive` on a compact metric space. -/
theorem isChainTransitive_iff_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y] (f : Y ≃ₜ Y) :
    IsChainTransitive f ↔
      ∀ x y : Y, ∀ ε > 0, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → Y,
        s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < ε := by
  simp_rw [isChainTransitive_iff, chainReaches_iff_metric]

/-- Basepoint sufficiency for chain transitivity. -/
theorem isChainTransitive_of_exists_base {f : X ≃ₜ X}
    (h : ∃ e : X, ∀ x : X, ChainReaches f x e ∧ ChainReaches f e x) :
    IsChainTransitive f := by
  rcases h with ⟨e, he⟩
  exact fun x y ↦ chainReaches_trans (he x).1 (he y).2

private lemma image_symm_eq_iff (f : X ≃ₜ X) (K : Set X) :
    f.symm '' K = K ↔ f '' K = K := by
  constructor <;> intro h
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases h.symm ▸ hx with ⟨z, hz, hzx⟩
      simpa [← hzx] using hz
    · intro hy
      exact ⟨f.symm y, h ▸ mem_image_of_mem f.symm hy, f.apply_symm_apply y⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases h.symm ▸ hx with ⟨z, hz, hzx⟩
      simpa [← hzx] using hz
    · intro hy
      exact ⟨f y, h ▸ mem_image_of_mem f hy, f.symm_apply_apply y⟩

/-- On a compact space $X$, minimality is preserved under inversion. -/
theorem isMinimal_symm_iff [CompactSpace X] (f : X ≃ₜ X) :
    IsMinimal f.symm ↔ IsMinimal f := by
  rw [isMinimal_iff_unique_closedInvariant f.symm, isMinimal_iff_unique_closedInvariant f]
  simp_rw [image_symm_eq_iff]

/-- Topological transitivity is preserved under inversion. -/
theorem isTopologicallyTransitive_symm_iff (f : X ≃ₜ X) :
    IsTopologicallyTransitive f.symm ↔ IsTopologicallyTransitive f := by
  simp_rw [isTopologicallyTransitive_iff, ← wandersTo_symm_iff f]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Centrality is preserved under inversion. -/
theorem isCentral_symm_iff (f : X ≃ₜ X) : IsCentral f.symm ↔ IsCentral f := by
  simp_rw [isCentral_iff, isNonwanderingPt_symm_iff]

/-- Chain transitivity is preserved under inversion. -/
theorem isChainTransitive_symm_iff (f : X ≃ₜ X) :
    IsChainTransitive f.symm ↔ IsChainTransitive f := by
  simp_rw [isChainTransitive_iff, ← chainReaches_symm_iff f]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

end Characterizations

section DichotomyAndLemmas

/-- The shift homeomorphism `zStarShift` on $\mathbb{Z}^*$ is not topologically transitive. -/
theorem not_isTopologicallyTransitive_zStarShift : ¬ IsTopologicallyTransitive zStarShift := by
  intro h
  have h1o : IsOpen ({((1 : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
    rw [← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _
  have h0o : IsOpen ({((0 : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
    rw [← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _
  rcases h ((1 : ℤ) : OnePoint ℤ) ((0 : ℤ) : OnePoint ℤ) {((1 : ℤ) : OnePoint ℤ)}
    {((0 : ℤ) : OnePoint ℤ)} h1o (mem_singleton _) h0o (mem_singleton _) with
    ⟨z, hz, k, hk, hfk⟩
  rw [mem_singleton_iff] at hz hfk
  rw [hz, zStarShift_iterate_coe, OnePoint.coe_eq_coe] at hfk
  omega

/-- Every nonempty perfect compact metrizable space is uncountable. -/
theorem uncountable_of_perfectSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Nonempty X] [PerfectSpace X] : Uncountable X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  rcases (PerfectSpace.univ_perfect X).exists_nat_bool_injection (Set.univ_nonempty :
    (Set.univ : Set X).Nonempty) with ⟨g, _, _, hg_inj⟩
  rw [← not_countable_iff]
  intro hc
  have hcb : Countable (ℕ → Bool) := hg_inj.countable
  rcases exists_surjective_nat (ℕ → Bool) with ⟨s, hs⟩
  let d : ℕ → Bool := fun n ↦ !(s n n)
  rcases hs d with ⟨k, hk⟩
  have hk' : s k k = !(s k k) := congr_fun hk k
  cases h : s k k <;> simp_all

private lemma isOpen_singleton_of_not_accPt {X : Type*} [TopologicalSpace X] {x : X}
    (hx : ¬ AccPt x (𝓟 Set.univ)) : IsOpen ({x} : Set X) := by
  rw [AccPt, principal_univ, inf_top_eq, Filter.not_neBot] at hx
  have hmem : ({x} : Set X) ∈ 𝓝 x := by
    have hbot : (∅ : Set X) ∈ 𝓝[≠] x := hx ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hbot
    rcases hbot with ⟨U, hU, hsub⟩
    refine Filter.mem_of_superset hU fun y hy ↦ ?_
    by_contra hyx
    exact hsub ⟨hy, hyx⟩
  exact isOpen_iff_mem_nhds.mpr fun y hy ↦ by rwa [mem_singleton_iff.mp hy]

/-- Every topologically transitive system on a nonempty compact metrizable space either consists of
a single periodic orbit or acts on a perfect (hence uncountable) space. -/
theorem isPeriodic_or_perfect_of_isTopologicallyTransitive {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] {f : X ≃ₜ X}
    (hf : IsTopologicallyTransitive f) :
    (∃ x₀ : X, x₀ ∈ Function.periodicPts f ∧ orbit f x₀ = Set.univ) ∨
      (PerfectSpace X ∧ Uncountable X) := by
  by_cases hperf : PerfectSpace X
  · exact Or.inr ⟨hperf, uncountable_of_perfectSpace⟩
  · left
    have hnot : ∃ x₀ : X, ¬ AccPt x₀ (𝓟 Set.univ) := by
      by_contra hall
      push Not at hall
      exact hperf ⟨fun x _ ↦ hall x⟩
    rcases hnot with ⟨x₀, hx₀⟩
    have hx₀o : IsOpen ({x₀} : Set X) := isOpen_singleton_of_not_accPt hx₀
    rcases hf x₀ x₀ {x₀} {x₀} hx₀o (mem_singleton x₀) hx₀o (mem_singleton x₀) with
      ⟨z, hz, p, hp1, hfp⟩
    rw [mem_singleton_iff] at hz hfp
    rw [hz] at hfp
    have hx₀_per : x₀ ∈ Function.periodicPts f := ⟨p, hp1, hfp⟩
    have hfin : (orbit f x₀).Finite := by
      refine (Set.finite_range (fun i : Fin p ↦ f^[i.1] x₀)).subset ?_
      rintro y ⟨n, _, rfl⟩
      refine ⟨⟨n % p, Nat.mod_lt n hp1⟩, ?_⟩
      change f^[n % p] x₀ = f^[n] x₀
      have hdiv : f^[p * (n / p)] x₀ = x₀ := by
        have hper : Function.IsPeriodicPt f p x₀ := hfp
        exact (hper.trans_dvd (dvd_mul_right p (n / p))).eq
      conv_rhs => rw [← Nat.div_add_mod n p, add_comm, Function.iterate_add_apply, hdiv]
    have hcl : IsClosed (orbit f x₀) := hfin.isClosed
    have hdense : Dense (orbit f x₀) := by
      rw [dense_iff_inter_open]
      intro V hVo ⟨y, hyV⟩
      rcases hf x₀ y {x₀} V hx₀o (mem_singleton x₀) hVo hyV with ⟨w, hw, k, hk1, hfk⟩
      rw [mem_singleton_iff] at hw
      rw [hw] at hfk
      exact ⟨f^[k] x₀, hfk, k, hk1, rfl⟩
    exact ⟨x₀, hx₀_per, hcl.closure_eq.symm.trans hdense.closure_eq⟩

private lemma isRecurrentPt_restrictHomeo_omegaLimitSet {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) {x : X} (hx : x ∈ Dynamics.recurrentSet f) :
    (⟨x, hx⟩ : omegaLimitSet f x) ∈
      transitivePts (restrictHomeo f (image_omegaLimitSet_eq f x)) := by
  rw [mem_transitivePts_iff, eq_univ_iff_forall]
  rintro ⟨y, hy⟩
  rw [mem_omegaLimitSet_iff_frequently]
  intro W hW
  rw [nhds_induced, Filter.mem_comap] at hW
  rcases hW with ⟨U, hU, hUW⟩
  refine (mem_omegaLimitSet_iff_frequently.mp hy U hU).mono fun n hn ↦ hUW ?_
  simpa only [mem_preimage, coe_restrictHomeo_iterate] using hn

/-- On a countable compact metrizable space, every recurrent point of a homeomorphism is
periodic. -/
theorem isPeriodicPt_of_isRecurrentPt_of_countable {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Countable X] {f : X ≃ₜ X} {x : X}
    (hx : Dynamics.IsRecurrentPt f x) : x ∈ Function.periodicPts f := by
  let A := omegaLimitSet f x
  have hAinv : f '' A = A := image_omegaLimitSet_eq f x
  let g := restrictHomeo f hAinv
  have hxA : x ∈ A := hx
  let _ : Nonempty A := ⟨⟨x, hxA⟩⟩
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp (isClosed_omegaLimitSet f x).isCompact
  have hg_trans : IsTopologicallyTransitive g :=
    (isTopologicallyTransitive_iff_nonempty_transitivePts g).mpr
      ⟨⟨x, hxA⟩, isRecurrentPt_restrictHomeo_omegaLimitSet f hxA⟩
  rcases isPeriodic_or_perfect_of_isTopologicallyTransitive hg_trans with
    ⟨y₀, ⟨p, hp1, hpy₀⟩, horb⟩ | ⟨_, hunc⟩
  · have hx_orb : (⟨x, hxA⟩ : A) ∈ orbit g y₀ := horb ▸ mem_univ _
    rcases hx_orb with ⟨k, _, hky₀⟩
    have hpx : g^[p] (⟨x, hxA⟩ : A) = ⟨x, hxA⟩ := by
      calc
        g^[p] (⟨x, hxA⟩ : A) = g^[p] (g^[k] y₀) := by rw [hky₀]
        _ = g^[k] (g^[p] y₀) := by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          add_comm]
        _ = g^[k] y₀ := by rw [hpy₀]
        _ = ⟨x, hxA⟩ := hky₀
    refine ⟨p, hp1, ?_⟩
    have hval := congrArg Subtype.val hpx
    dsimp only [g] at hval
    rw [coe_restrictHomeo_iterate] at hval
    exact hval
  · exact False.elim ((not_countable_iff.mpr hunc) inferInstance)

/-- Every nonempty compact space admits at least one recurrent point under any continuous
self-map. -/
theorem exists_isRecurrentPt {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → X} (hf : Continuous f) : ∃ x : X, Dynamics.IsRecurrentPt f x :=
  Dynamics.nonempty_recurrentSet hf

/-- If $\{e\}$ is the entire recurrent set of a continuous map $f$ on a compact space, then $e$
is automatically a fixed point of $f$. -/
theorem isFixedPt_of_recurrentSet_eq_singleton {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {e : X}
    (hrec : Dynamics.recurrentSet f = {e}) : f e = e := by
  have he : e ∈ Dynamics.recurrentSet f := hrec ▸ mem_singleton e
  have hfe : f e ∈ Dynamics.recurrentSet f := Dynamics.mapsTo_recurrentSet hf he
  rwa [hrec, mem_singleton_iff] at hfe

/-- If a dynamical system $(X, f)$ on a compact Hausdorff space has a singleton recurrent set
$\{e\}$ (so $e$ is automatically fixed), then $(X, f)$ is chain transitive. -/
theorem isChainTransitive_of_unique_fixed_recurrent {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {f : X ≃ₜ X} {e : X}
    (hrec : Dynamics.recurrentSet f = {e}) : IsChainTransitive f := by
  have he_omega : ∀ x : X, e ∈ omegaLimitSet f x := by
    intro x
    rcases Dynamics.exists_isUniformlyRecurrentPt_of_isCompact f.continuous
      (isClosed_omegaLimitSet f x).isCompact (nonempty_omegaLimitSet f x)
      (mapsTo_omegaLimitSet f.continuous x) with ⟨z, hzK, hzUR⟩
    have hz_rec : z ∈ Dynamics.recurrentSet f := hzUR.isRecurrentPt
    rw [hrec, mem_singleton_iff] at hz_rec
    rwa [← hz_rec]
  have he_alpha : ∀ y : X, e ∈ alphaLimitSet f y := by
    intro y
    have hinv : MapsTo f (alphaLimitSet f y) (alphaLimitSet f y) :=
      image_subset_iff.mp (image_alphaLimitSet_eq f y).subset
    rcases Dynamics.exists_isUniformlyRecurrentPt_of_isCompact f.continuous
      (isClosed_alphaLimitSet f y).isCompact (nonempty_alphaLimitSet f y) hinv with
      ⟨z, hzK, hzUR⟩
    have hz_rec : z ∈ Dynamics.recurrentSet f := hzUR.isRecurrentPt
    rw [hrec, mem_singleton_iff] at hz_rec
    rwa [← hz_rec]
  refine isChainTransitive_of_exists_base ⟨e, fun x ↦ ⟨?_, ?_⟩⟩
  · exact wandersTo_subset_chainReaches f.continuous x (omegaLimitSet_subset_wandersTo f x
      (he_omega x))
  · exact (chainReaches_symm_iff f e x).mpr
      (wandersTo_subset_chainReaches f.symm.continuous x
        (omegaLimitSet_subset_wandersTo f.symm x (he_alpha x)))

/-- For any homeomorphism $f : X \simeqₜ X$ and $x \in X$, $\omega_f(x)$ is closed and
$f$-invariant. -/
theorem omegaLimitSet_isClosedInvariant {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X) :
    IsClosedInvariant f (omegaLimitSet f x) :=
  ⟨isClosed_omegaLimitSet f x, image_omegaLimitSet_eq f x⟩

/-- Any two points $y_1, y_2 \in \omega_f(x)$ satisfy $y_2 \in \mathcal{N}f(y_1)$. -/
theorem wandersTo_of_mem_omegaLimitSet {X : Type*} [TopologicalSpace X] {f : X → X} {x y₁ y₂ : X}
    (hy₁ : y₁ ∈ omegaLimitSet f x) (hy₂ : y₂ ∈ omegaLimitSet f x) :
    WandersTo f y₁ y₂ := by
  intro U V hUo hy₁U hVo hy₂V
  rcases mem_omegaLimitSet_iff_isOpen.mp hy₁ U hUo hy₁U 1 with ⟨k₁, _, hk₁⟩
  rcases mem_omegaLimitSet_iff_isOpen.mp hy₂ V hVo hy₂V (k₁ + 1) with ⟨k₂, hk₂, hk₂V⟩
  refine ⟨f^[k₁] x, hk₁, k₂ - k₁, by omega, ?_⟩
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- Every point of $\omega_f(x)$ is nonwandering: $\omega_f(x) \subseteq \Omega(f)$. -/
theorem omegaLimitSet_subset_nonwanderingSet {X : Type*} [TopologicalSpace X] (f : X → X)
    (x : X) : omegaLimitSet f x ⊆ Dynamics.nonwanderingSet f :=
  fun _ hy ↦ wandersTo_self_iff_mem_nonwanderingSet.mp (wandersTo_of_mem_omegaLimitSet hy hy)

/-- The recurrent set of `zStarShift` on $\mathbb{Z}^*$ is the singleton $\{\infty\}$. -/
theorem recurrentSet_zStarShift : Dynamics.recurrentSet zStarShift = {∞} := by
  ext a
  induction a using OnePoint.rec with
  | infty =>
    simp only [Dynamics.mem_recurrentSet_iff, mem_singleton_iff, iff_true]
    exact Dynamics.uniformlyRecurrentSet_subset_recurrentSet zStarShift
      (Dynamics.periodicPts_subset_uniformlyRecurrentSet zStarShift ⟨1, Nat.one_pos, rfl⟩)
  | coe n =>
    simp only [Dynamics.mem_recurrentSet_iff, mem_singleton_iff, OnePoint.coe_ne_infty,
      iff_false]
    intro hrec
    have hopen : IsOpen ({((n : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    rcases Dynamics.isRecurrentPt_iff_isOpen.mp hrec _ hopen (mem_singleton _) 1 with ⟨k, hk, hfk⟩
    rw [zStarShift_iterate_coe, mem_singleton_iff, OnePoint.coe_eq_coe] at hfk
    omega

/-- The shift homeomorphism `zStarShift` on $\mathbb{Z}^*$ is chain transitive. -/
theorem isChainTransitive_zStarShift : IsChainTransitive zStarShift :=
  isChainTransitive_of_unique_fixed_recurrent recurrentSet_zStarShift

/-- On a compact Hausdorff space, $\omega_f(x)$ is a chain-transitive subset for any
homeomorphism $f : X \simeqₜ X$. -/
theorem isChainTransitiveSubset_omegaLimitSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (f : X ≃ₜ X) (x : X) :
    IsChainTransitiveSubset f (omegaLimitSet f x) := by
  let A := omegaLimitSet f x
  have hAinv : IsClosedInvariant f A := omegaLimitSet_isClosedInvariant f x
  refine ⟨hAinv, ?_⟩
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  have hcompA : CompactSpace A := isCompact_iff_compactSpace.mp hAinv.1.isCompact
  intro y₁ y₂ E hE
  have hE_sub : E ∈ 𝓤 A := by rwa [← nhdsSet_diagonal_eq_uniformity]
  rw [uniformity_setCoe, Filter.mem_comap] at hE_sub
  rcases hE_sub with ⟨E_X, hEX, hEX_sub⟩
  rcases comp_mem_uniformity_sets hEX with ⟨V, hV, hVE⟩
  rcases comp_symm_of_uniformity hV with ⟨W, hW, _, hWV⟩
  have hW_sub_V : W ⊆ V := fun p hp ↦ hWV ⟨p.1, refl_mem_uniformity hW, hp⟩
  have hf_unif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rcases uniformity_hasBasis_open.mem_iff.mp (inter_mem hW (hf_unif hW)) with
    ⟨D, ⟨hDW, hDo⟩, hDsub⟩
  let D₀ : Set (X × X) := D ∩ Prod.swap ⁻¹' D
  have hD₀U : D₀ ∈ 𝓤 X := inter_mem hDW (symm_le_uniformity hDW)
  have hD₀o : IsOpen D₀ := hDo.inter (hDo.preimage continuous_swap)
  have hD₀_symm : ∀ a b : X, (a, b) ∈ D₀ → (b, a) ∈ D₀ := fun _ _ hab ↦ ⟨hab.2, hab.1⟩
  let v : Set X := ⋃ z ∈ A, {u : X | (u, z) ∈ D₀}
  have hvo : IsOpen v := isOpen_biUnion fun _ _ ↦
    hD₀o.preimage (continuous_id.prodMk continuous_const)
  have hAv : A ⊆ v := fun z hz ↦ mem_biUnion hz (refl_mem_uniformity hD₀U)
  have hev : ∀ᶠ k in Filter.atTop, MapsTo (fun y ↦ f^[k] y) {x} v :=
    eventually_mapsTo_of_isOpen_of_omegaLimit_subset Filter.atTop (fun n y ↦ f^[n] y) {x} hvo hAv
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hz_exists : ∀ k : ℕ, ∃ z : A, (N ≤ k → (f^[k] x, z.1) ∈ D₀) := by
    intro k
    by_cases hk : N ≤ k
    · rcases mem_iUnion₂.mp (hN k hk (mem_singleton x)) with ⟨z, hzA, hzk⟩
      exact ⟨⟨z, hzA⟩, fun _ ↦ hzk⟩
    · exact ⟨y₁, fun h ↦ False.elim (hk h)⟩
  have hBall_y₁o : IsOpen {u : X | (u, y₁.1) ∈ D₀} :=
    hD₀o.preimage (continuous_id.prodMk continuous_const)
  have hBall_y₂o : IsOpen {u : X | (u, y₂.1) ∈ D₀} :=
    hD₀o.preimage (continuous_id.prodMk continuous_const)
  rcases mem_omegaLimitSet_iff_isOpen.mp y₁.2 _ hBall_y₁o (refl_mem_uniformity hD₀U) N with
    ⟨k₁, hk₁N, hfk₁⟩
  rcases mem_omegaLimitSet_iff_isOpen.mp y₂.2 _ hBall_y₂o (refl_mem_uniformity hD₀U) (k₁ + 1) with
    ⟨k₂, hk₂k₁, hfk₂⟩
  let zseq : ℕ → A := fun k ↦
    if k = k₁ then y₁ else if k = k₂ then y₂ else Classical.choose (hz_exists k)
  have hz_close : ∀ k : ℕ, k₁ ≤ k → k ≤ k₂ → (f^[k] x, (zseq k).1) ∈ D₀ := by
    intro k hlk huk
    by_cases hk1 : k = k₁
    · subst hk1; simpa [zseq] using hfk₁
    · by_cases hk2 : k = k₂
      · subst hk2; simp only [zseq, ite_eq_right hk1, ↓reduceIte]; exact hfk₂
      · simp only [zseq, ite_eq_right hk1, ite_eq_right hk2]
        exact Classical.choose_spec (hz_exists k) (le_trans hk₁N hlk)
  let n := k₂ - k₁
  let s : Fin (n + 1) → A := fun i ↦ zseq (k₁ + i.1)
  refine ⟨n, by omega, s, by simp [s, zseq], ?_, fun i ↦ ?_⟩
  · have hk12 : k₁ + n = k₂ := Nat.add_sub_cancel' (by omega)
    have hne : k₂ ≠ k₁ := by omega
    simp only [s, Fin.val_last, hk12, zseq, ite_eq_right hne, ↓reduceIte]
  · apply hEX_sub
    change (f (s i.castSucc).1, (s i.succ).1) ∈ E_X
    have hstep1 : (f (s i.castSucc).1, f (f^[k₁ + i.1] x)) ∈ W := by
      have h1 : ((s i.castSucc).1, f^[k₁ + i.1] x) ∈ D₀ :=
        hD₀_symm _ _ (hz_close (k₁ + i.1) (Nat.le_add_right k₁ i.1) (by omega))
      exact (hDsub h1.1).2
    have hstep2 : (f (f^[k₁ + i.1] x), (s i.succ).1) ∈ W := by
      have h2 : (f^[k₁ + i.1 + 1] x, (s i.succ).1) ∈ D₀ :=
        hz_close (k₁ + i.1 + 1) (by omega) (by omega)
      rw [Function.iterate_succ_apply' f (k₁ + i.1) x] at h2
      exact (hDsub h2.1).1
    exact hVE ⟨f (f^[k₁ + i.1] x), hWV ⟨f (f^[k₁ + i.1] x), hstep1, refl_mem_uniformity hW⟩,
      hW_sub_V hstep2⟩

end DichotomyAndLemmas

end SystemProperties

section OneStepDepthOperators

variable {X : Type*}

/-- One-step Cantor--Bendixson derived-set operator $z_{\mathrm{CB}}(S)$ via `relDerivedSet`. -/
def cbStep [TopologicalSpace X] (S : Set X) : Set X :=
  relDerivedSet S

/-- Definitional unfolding of `cbStep`. -/
lemma cbStep_def [TopologicalSpace X] (S : Set X) : cbStep S = relDerivedSet S :=
  rfl

/-- Membership characterization of `cbStep`. -/
@[simp, grind =]
lemma mem_cbStep_iff_accPt [TopologicalSpace X] {S : Set X} {x : X} :
    x ∈ cbStep S ↔ AccPt x (𝓟 S) ∧ x ∈ S :=
  Iff.rfl

/-- On `Set.univ`, `cbStep` reduces to `derivedSet Set.univ`. -/
@[simp]
lemma cbStep_univ [TopologicalSpace X] :
    cbStep (Set.univ : Set X) = derivedSet (Set.univ : Set X) := by
  simp [cbStep_def, relDerivedSet_apply]

/-- A point belongs to `cbStep Set.univ` iff $\mathcal{N}_{\neq}(x)$ is nontrivial. -/
theorem mem_cbStep_univ_iff_neBot [TopologicalSpace X] {x : X} :
    x ∈ cbStep (Set.univ : Set X) ↔ (𝓝[≠] x).NeBot := by
  simp [cbStep_def, AccPt]

/-- A point belongs to `cbStep Set.univ` iff it is not isolated in $X$. -/
theorem mem_cbStep_univ_iff_not_isolated [TopologicalSpace X] {x : X} :
    x ∈ cbStep (Set.univ : Set X) ↔ ¬ IsOpen ({x} : Set X) := by
  rw [mem_cbStep_univ_iff_neBot, neBot_iff, not_iff_not]
  constructor
  · intro hbot
    have hmem : ({x} : Set X) ∈ 𝓝 x := by
      have h0 : (∅ : Set X) ∈ 𝓝[≠] x := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h0
      rcases h0 with ⟨U, hU, hsub⟩
      refine Filter.mem_of_superset hU fun y hy ↦ ?_
      by_contra hyx
      exact hsub ⟨hy, hyx⟩
    exact isOpen_iff_mem_nhds.mpr fun y hy ↦ by rwa [mem_singleton_iff.mp hy]
  · intro hopen
    rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨{x}, hopen.mem_nhds (mem_singleton x), fun y ⟨hy1, hy2⟩ ↦ hy2 hy1⟩

/-- In a $T_1$ space, `cbStep S` is closed whenever $S$ is closed. -/
theorem isClosed_cbStep [TopologicalSpace X] [T1Space X] {S : Set X} (hS : IsClosed S) :
    IsClosed (cbStep S) := by
  rw [cbStep_def, relDerivedSet_apply]
  exact (isClosed_derivedSet S).inter hS

/-- One-step Birkhoff nonwandering operator $z_{\mathrm{BN}}(S) = \Omega(f|_S)$. -/
def nwStep [TopologicalSpace X] (f : X → X) (S : Set X) : Set X :=
  Dynamics.restrictedNonwanderingSet f S

/-- Definitional unfolding of `nwStep`. -/
lemma nwStep_def [TopologicalSpace X] (f : X → X) (S : Set X) :
    nwStep f S = Dynamics.restrictedNonwanderingSet f S :=
  rfl

/-- On `Set.univ`, `nwStep` equals `Dynamics.nonwanderingSet`. -/
@[simp]
lemma nwStep_univ [TopologicalSpace X] (f : X → X) :
    nwStep f Set.univ = Dynamics.nonwanderingSet f :=
  Dynamics.restrictedNonwanderingSet_univ f

/-- `nwStep f S` is contained in $S$. -/
lemma nwStep_subset [TopologicalSpace X] (f : X → X) (S : Set X) :
    nwStep f S ⊆ S :=
  Dynamics.restrictedNonwanderingSet_subset f S

/-- Monotonicity of `nwStep`. -/
lemma nwStep_mono [TopologicalSpace X] (f : X → X) {S T : Set X} (hST : S ⊆ T) :
    nwStep f S ⊆ nwStep f T :=
  Dynamics.restrictedNonwanderingSet_mono hST

/-- `nwStep f S` is closed whenever $S$ is closed. -/
theorem isClosed_nwStep [TopologicalSpace X] (f : X → X) {S : Set X} (hS : IsClosed S) :
    IsClosed (nwStep f S) :=
  hS.restrictedNonwanderingSet

/-- One-step Birkhoff $\omega$-limit operator
$z_{\mathrm{BL}}(S) = S \cap \overline{\bigcup_{x \in S} \omega_f(x)}$. -/
def blStep [TopologicalSpace X] (f : X → X) (S : Set X) : Set X :=
  S ∩ closure (⋃ x ∈ S, omegaLimitSet f x)

/-- Definitional unfolding of `blStep`. -/
lemma blStep_def [TopologicalSpace X] (f : X → X) (S : Set X) :
    blStep f S = S ∩ closure (⋃ x ∈ S, omegaLimitSet f x) :=
  rfl

/-- On `Set.univ`, `blStep` equals $\overline{\bigcup_{x \in X} \omega_f(x)}$. -/
@[simp]
lemma blStep_univ [TopologicalSpace X] (f : X → X) :
    blStep f Set.univ = closure (⋃ x : X, omegaLimitSet f x) := by
  simp [blStep_def]

/-- `blStep f S` is contained in $S$. -/
lemma blStep_subset [TopologicalSpace X] (f : X → X) (S : Set X) :
    blStep f S ⊆ S :=
  inter_subset_left

/-- Monotonicity of `blStep`. -/
lemma blStep_mono [TopologicalSpace X] (f : X → X) {S T : Set X} (hST : S ⊆ T) :
    blStep f S ⊆ blStep f T :=
  inter_subset_inter hST (closure_mono (iUnion₂_mono' fun x hx ↦ ⟨x, hST hx, Subset.rfl⟩))

/-- `blStep f S` is closed whenever $S$ is closed. -/
theorem isClosed_blStep [TopologicalSpace X] (f : X → X) {S : Set X} (hS : IsClosed S) :
    IsClosed (blStep f S) :=
  hS.inter isClosed_closure

/-- One-step symmetric Birkhoff limit operator
$z_{\mathrm{BL}\pm}(S) = S \cap \overline{\bigcup_{x \in S} (\alpha_f(x) \cup \omega_f(x))}$. -/
def blPMStep [TopologicalSpace X] (f : X ≃ₜ X) (S : Set X) : Set X :=
  S ∩ closure (⋃ x ∈ S, alphaLimitSet f x ∪ omegaLimitSet f x)

/-- Definitional unfolding of `blPMStep`. -/
lemma blPMStep_def [TopologicalSpace X] (f : X ≃ₜ X) (S : Set X) :
    blPMStep f S = S ∩ closure (⋃ x ∈ S, alphaLimitSet f x ∪ omegaLimitSet f x) :=
  rfl

/-- On `Set.univ`, `blPMStep` equals
$\overline{\bigcup_{x \in X} (\alpha_f(x) \cup \omega_f(x))}$. -/
@[simp]
lemma blPMStep_univ [TopologicalSpace X] (f : X ≃ₜ X) :
    blPMStep f Set.univ = closure (⋃ x : X, alphaLimitSet f x ∪ omegaLimitSet f x) := by
  simp [blPMStep_def]

/-- `blPMStep f S` is contained in $S$. -/
lemma blPMStep_subset [TopologicalSpace X] (f : X ≃ₜ X) (S : Set X) :
    blPMStep f S ⊆ S :=
  inter_subset_left

/-- Monotonicity of `blPMStep`. -/
lemma blPMStep_mono [TopologicalSpace X] (f : X ≃ₜ X) {S T : Set X} (hST : S ⊆ T) :
    blPMStep f S ⊆ blPMStep f T :=
  inter_subset_inter hST (closure_mono (iUnion₂_mono' fun x hx ↦ ⟨x, hST hx, Subset.rfl⟩))

/-- `blPMStep f S` is closed whenever $S$ is closed. -/
theorem isClosed_blPMStep [TopologicalSpace X] (f : X ≃ₜ X) {S : Set X} (hS : IsClosed S) :
    IsClosed (blPMStep f S) :=
  hS.inter isClosed_closure

/-- `blPMStep` is symmetric under inversion: `blPMStep f.symm S = blPMStep f S`. -/
@[simp]
theorem blPMStep_symm [TopologicalSpace X] (f : X ≃ₜ X) (S : Set X) :
    blPMStep f.symm S = blPMStep f S := by
  simp only [blPMStep_def, alphaLimitSet_symm]
  congr 2
  refine iUnion₂_congr fun _ _ ↦ ?_
  exact union_comm _ _

/-- `blStep f S` is contained in `blPMStep f S`. -/
theorem blStep_subset_blPMStep [TopologicalSpace X] (f : X ≃ₜ X) (S : Set X) :
    blStep f S ⊆ blPMStep f S :=
  inter_subset_inter_right S (closure_mono (iUnion₂_mono fun _ _ ↦ subset_union_right))

/-- Birkhoff's center $\xi(X) = \overline{\mathrm{Rec}(f)}$ via `Dynamics.birkhoffCenter`. -/
def xiCenter [TopologicalSpace X] (f : X → X) : Set X :=
  Dynamics.birkhoffCenter f

/-- Definitional unfolding of `xiCenter`. -/
lemma xiCenter_def [TopologicalSpace X] (f : X → X) :
    xiCenter f = Dynamics.birkhoffCenter f :=
  rfl

/-- `xiCenter f` is closed in $X$. -/
theorem isClosed_xiCenter [TopologicalSpace X] (f : X → X) : IsClosed (xiCenter f) :=
  Dynamics.isClosed_birkhoffCenter f

private lemma image_val_recurrentSet_restrictHomeo_subset [TopologicalSpace X] {f : X ≃ₜ X}
    {S : Set X} (hS : f '' S = S) :
    (Subtype.val : S → X) '' Dynamics.recurrentSet (restrictHomeo f hS) ⊆
      Dynamics.recurrentSet f := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_frequently] at hx ⊢
  intro U hU
  have hUS : Subtype.val ⁻¹' U ∈ 𝓝 x := by
    rw [nhds_induced]; exact Filter.preimage_mem_comap hU
  refine (hx (Subtype.val ⁻¹' U) hUS).mono fun n hn ↦ ?_
  simpa only [mem_preimage, coe_restrictHomeo_iterate] using hn

/-- Symmetry of Birkhoff's center on a compact metrizable space:
`xiCenter f.symm = xiCenter f`. -/
theorem xiCenter_symm [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X) :
    xiCenter f.symm = xiCenter f := by
  suffices hsub : ∀ g : X ≃ₜ X, xiCenter g ⊆ xiCenter g.symm from
    Subset.antisymm (hsub f.symm) (hsub f)
  intro g
  rw [xiCenter_def, xiCenter_def, Dynamics.birkhoffCenter_def, Dynamics.birkhoffCenter_def]
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  let A := omegaLimitSet g x
  have hAinv : g '' A = A := image_omegaLimitSet_eq g x
  let gA := restrictHomeo g hAinv
  have hxA : x ∈ A := hx
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp (isClosed_omegaLimitSet g x).isCompact
  let _ : Nonempty A := ⟨⟨x, hxA⟩⟩
  have hgA_trans : IsTopologicallyTransitive gA :=
    (isTopologicallyTransitive_iff_nonempty_transitivePts gA).mpr
      ⟨⟨x, hxA⟩, isRecurrentPt_restrictHomeo_omegaLimitSet g hxA⟩
  have hgA_symm_trans : IsTopologicallyTransitive gA.symm :=
    (isTopologicallyTransitive_symm_iff gA).mpr hgA_trans
  have hgA_symm_central : IsCentral gA.symm := fun y ↦
    wandersTo_self_iff_mem_nonwanderingSet.mp (hgA_symm_trans y y)
  have hdense : Dense (Dynamics.recurrentSet gA.symm) :=
    (isCentral_iff_dense_recurrentSet gA.symm).mp hgA_symm_central
  have hx_cl : (⟨x, hxA⟩ : A) ∈ closure (Dynamics.recurrentSet gA.symm) :=
    hdense.closure_eq ▸ mem_univ _
  have himg_cl : x ∈ closure ((Subtype.val : A → X) '' Dynamics.recurrentSet gA.symm) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hxA⟩, hx_cl, rfl⟩
  have hval_sub : (Subtype.val : A → X) '' Dynamics.recurrentSet gA.symm ⊆
      Dynamics.recurrentSet g.symm := by
    have hinv_symm : g.symm '' A = A := (image_symm_eq_iff g A).mpr hAinv
    have hsub := image_val_recurrentSet_restrictHomeo_subset hinv_symm
    have hrec_eq : Dynamics.recurrentSet gA.symm =
        Dynamics.recurrentSet (restrictHomeo g.symm hinv_symm) := by
      ext y
      simp only [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_frequently]
      refine forall₂_congr fun U _ ↦ ?_
      have heq : ∀ n : ℕ, gA.symm^[n] y = (restrictHomeo g.symm hinv_symm)^[n] y := by
        intro n; ext; rw [coe_restrictHomeo_symm_iterate, coe_restrictHomeo_iterate]
      simp_rw [heq]
    rwa [hrec_eq]
  exact closure_mono hval_sub himg_cl

/-- Characterization of Birkhoff's center as the closure of the $\alpha$-recurrent points:
$\xi(X) = \overline{\{x \in X \mid x \in \alpha_f(x)\}}$. -/
theorem xiCenter_eq_closure_alpha_recurrent [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) :
    xiCenter f = closure {x : X | x ∈ alphaLimitSet f x} := by
  rw [← xiCenter_symm f, xiCenter_def, Dynamics.birkhoffCenter_def]
  rfl

/-- An isolated point is nonwandering if and only if it is periodic. -/
theorem mem_nonwanderingSet_iff_isPeriodicPt_of_isolated [TopologicalSpace X] {f : X → X} {x : X}
    (hx : IsOpen ({x} : Set X)) :
    x ∈ Dynamics.nonwanderingSet f ↔ x ∈ Function.periodicPts f := by
  refine ⟨fun hnw ↦ ?_, fun hper ↦
    Dynamics.recurrentSet_subset_nonwanderingSet f
      (Dynamics.uniformlyRecurrentSet_subset_recurrentSet f
        (Dynamics.periodicPts_subset_uniformlyRecurrentSet f hper))⟩
  rcases Dynamics.isNonwanderingPt_iff_isOpen.mp hnw {x} hx (mem_singleton x) with
    ⟨n, hn, y, hy, hfy⟩
  simp only [mem_singleton_iff, mem_preimage] at hy hfy
  subst hy
  exact ⟨n, hn, hfy⟩

/-- Inclusion chain for the one-step operators when $(X, f)$ has no isolated periodic points:
$\xi(X) \subseteq z_{\mathrm{BL}}(X) \subseteq z_{\mathrm{BL}\pm}(X) \subseteq
z_{\mathrm{BN}}(X) \subseteq z_{\mathrm{CB}}(X)$. -/
theorem xiCenter_subset_chain_of_no_isolated_periodicPts [TopologicalSpace X] {f : X ≃ₜ X}
    (hnoiso : ∀ x : X, IsOpen ({x} : Set X) → x ∉ Function.periodicPts f) :
    xiCenter f ⊆ blStep f Set.univ ∧
      blStep f Set.univ ⊆ blPMStep f Set.univ ∧
      blPMStep f Set.univ ⊆ Dynamics.nonwanderingSet f ∧
      Dynamics.nonwanderingSet f ⊆ cbStep Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiCenter_def, Dynamics.birkhoffCenter_def, blStep_univ]
    exact closure_mono fun x hx ↦ mem_iUnion.mpr ⟨x, hx⟩
  · exact blStep_subset_blPMStep f Set.univ
  · rw [blPMStep_univ]
    refine closure_minimal ?_ (Dynamics.isClosed_nonwanderingSet f)
    refine iUnion_subset fun x ↦ union_subset ?_ (omegaLimitSet_subset_nonwanderingSet f x)
    intro y hy
    have hnw : y ∈ Dynamics.nonwanderingSet f.symm :=
      omegaLimitSet_subset_nonwanderingSet f.symm x hy
    exact (isNonwanderingPt_symm_iff f y).mp hnw
  · intro x hnw
    rw [mem_cbStep_univ_iff_not_isolated]
    intro hopen
    exact hnoiso x hopen ((mem_nonwanderingSet_iff_isPeriodicPt_of_isolated hopen).mp hnw)

end OneStepDepthOperators

end Papers.arxiv_2606_01499
