module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.ConleyHomology
public import Papers.arxiv_2603_00677.MultivectorField

/-!
# Combinatorial Poset Dynamics and the Morse Decomposition Bridge

This module formalizes combinatorial multivector dynamics on finite posets and the
Lipiński--Mrozek bridge from strongly connected components of the $M$-graph to dynamical Morse
decompositions:

1. Regular and critical multivectors (`Papers.arxiv_2603_00677.IsRegularMultivector`,
   `Papers.arxiv_2603_00677.IsCriticalMultivector`) characterized via vanishing or nonvanishing
   of the integral homological Conley index, together with motif criteria for minimal singletons,
   collapsible vertex-edge pairs, and isolated height-$1$ edges.
2. Partial multivector solutions `Papers.arxiv_2603_00677.MultivectorSolution`, finite paths
   `Papers.arxiv_2603_00677.MultivectorSolution.IsPath`, full solutions
   `Papers.arxiv_2603_00677.IsFullSolution` / `Papers.arxiv_2603_00677.FullSolution`, and
   essential solutions `Papers.arxiv_2603_00677.IsEssentialSolution` /
   `Papers.arxiv_2603_00677.essentialSolutions`.
3. Invariant parts `Papers.arxiv_2603_00677.invPart`, invariant sets
   `Papers.arxiv_2603_00677.IsInvariantSet`, isolating and isolated invariant sets
   `Papers.arxiv_2603_00677.IsIsolatingSet` /
   `Papers.arxiv_2603_00677.IsIsolatedInvariantSet`, $\mathcal{V}$-compatibility
   `Papers.arxiv_2603_00677.IsMultivectorCompatible`, $\mathcal{V}$-hulls
   `Papers.arxiv_2603_00677.multivectorHull`, and combinatorial limit sets
   `Papers.arxiv_2603_00677.alphaLimit` and `Papers.arxiv_2603_00677.omegaLimit`.
4. Finite-poset dynamical Morse decompositions
   `Papers.arxiv_2603_00677.IsDynamicalMorseDecomposition` and the bridge theorem
   `Papers.arxiv_2603_00677.isDynamicalMorseDecomposition_sccDual` indexing the invariant parts
   $M_C = \mathrm{Inv}(K_C)$ by the dual reachability poset `((mGraph 𝒱).SCC)ᵒᵈ`.

## Main declarations

- `Papers.arxiv_2603_00677.IsRegularMultivector`,
  `Papers.arxiv_2603_00677.isRegularMultivector_iff`,
  `Papers.arxiv_2603_00677.IsCriticalMultivector`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_iff`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_iff_not_isRegularMultivector`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_singleton`,
  `Papers.arxiv_2603_00677.isRegularMultivector_collapsiblePair`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_isolatedEdge`: regularity, criticality, and
  elementary poset motif criteria.
- `Papers.arxiv_2603_00677.MultivectorSolution`,
  `Papers.arxiv_2603_00677.MultivectorSolution.IsPath`,
  `Papers.arxiv_2603_00677.IsFullSolution`, `Papers.arxiv_2603_00677.FullSolution`,
  `Papers.arxiv_2603_00677.FullSolution.toMultivectorSolution`,
  `Papers.arxiv_2603_00677.IsLeftEssential`, `Papers.arxiv_2603_00677.IsRightEssential`,
  `Papers.arxiv_2603_00677.IsEssentialSolution`,
  `Papers.arxiv_2603_00677.essentialSolutions`: partial, full, and essential solutions.
- `Papers.arxiv_2603_00677.invPart`, `Papers.arxiv_2603_00677.IsInvariantSet`,
  `Papers.arxiv_2603_00677.isInvariantSet_invPart`,
  `Papers.arxiv_2603_00677.IsIsolatingSet`,
  `Papers.arxiv_2603_00677.IsIsolatedInvariantSet`,
  `Papers.arxiv_2603_00677.IsMultivectorCompatible`,
  `Papers.arxiv_2603_00677.isMultivectorCompatible_invPart`,
  `Papers.arxiv_2603_00677.multivectorHull`, `Papers.arxiv_2603_00677.alphaLimit`,
  `Papers.arxiv_2603_00677.omegaLimit`: invariant parts, isolated invariant sets, compatibility,
  $\mathcal{V}$-hulls, and limit sets.
- `Papers.arxiv_2603_00677.IsDynamicalMorseDecomposition`,
  `Papers.arxiv_2603_00677.isDynamicalMorseDecomposition_iff`,
  `Papers.arxiv_2603_00677.isIsolatedInvariantSet_invPart_scc`,
  `Papers.arxiv_2603_00677.isDynamicalMorseDecomposition_sccDual`: dynamical Morse
  decompositions and the SCC dual bridge theorem.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- Regular/critical multivectors and motif Conley indices (lines 466--468, 562--570, 1666--1688):
  `Papers.arxiv_2603_00677.IsRegularMultivector`,
  `Papers.arxiv_2603_00677.IsCriticalMultivector`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_iff_not_isRegularMultivector`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_singleton`,
  `Papers.arxiv_2603_00677.isRegularMultivector_collapsiblePair`,
  `Papers.arxiv_2603_00677.isCriticalMultivector_isolatedEdge`.
- Combinatorial dynamics notions (solutions, essential solutions, invariant part, isolating sets,
  $\mathcal{V}$-hull, $\alpha$- and $\omega$-limit sets, lines 462--496):
  `Papers.arxiv_2603_00677.MultivectorSolution`,
  `Papers.arxiv_2603_00677.MultivectorSolution.IsPath`,
  `Papers.arxiv_2603_00677.IsFullSolution`, `Papers.arxiv_2603_00677.FullSolution`,
  `Papers.arxiv_2603_00677.IsLeftEssential`, `Papers.arxiv_2603_00677.IsRightEssential`,
  `Papers.arxiv_2603_00677.IsEssentialSolution`,
  `Papers.arxiv_2603_00677.essentialSolutions`, `Papers.arxiv_2603_00677.invPart`,
  `Papers.arxiv_2603_00677.IsInvariantSet`, `Papers.arxiv_2603_00677.IsIsolatingSet`,
  `Papers.arxiv_2603_00677.IsIsolatedInvariantSet`,
  `Papers.arxiv_2603_00677.IsMultivectorCompatible`,
  `Papers.arxiv_2603_00677.multivectorHull`, `Papers.arxiv_2603_00677.alphaLimit`,
  `Papers.arxiv_2603_00677.omegaLimit`.
- Definition (Morse decomposition, lines 523--532) and $M$-graph SCC decomposition (lines
  537--555): `Papers.arxiv_2603_00677.IsDynamicalMorseDecomposition`,
  `Papers.arxiv_2603_00677.isIsolatedInvariantSet_invPart_scc`,
  `Papers.arxiv_2603_00677.isDynamicalMorseDecomposition_sccDual`.
-/

public section

namespace Papers.arxiv_2603_00677

open OrderDual Relation Set
open scoped Finset

/-! ### Combinatorial dynamics and the dynamical Morse decomposition bridge -/

section CombinatorialDynamicsAndBridge

variable {X : Type*}

section RegularAndCritical

variable [PartialOrder X]

/-- A subset $V \subseteq X$ is *regular* if $CH_k(V; \mathbb{Z}) = 0$ for all $k$. -/
def IsRegularMultivector (V : Set X) : Prop := ∀ k : ℕ, Subsingleton (conleyIndex ℤ V k)

/-- Characterization of `IsRegularMultivector`. -/
@[simp, grind =] theorem isRegularMultivector_iff {V : Set X} :
    IsRegularMultivector V ↔ ∀ k : ℕ, Subsingleton (conleyIndex ℤ V k) := .rfl

/-- A subset $V \subseteq X$ is *critical* if $CH_k(V; \mathbb{Z}) \neq 0$ for some $k$. -/
def IsCriticalMultivector (V : Set X) : Prop := ∃ k : ℕ, Nontrivial (conleyIndex ℤ V k)

/-- Characterization of `IsCriticalMultivector`. -/
@[simp, grind =] theorem isCriticalMultivector_iff {V : Set X} :
    IsCriticalMultivector V ↔ ∃ k : ℕ, Nontrivial (conleyIndex ℤ V k) := .rfl

/-- A subset $V \subseteq X$ is critical if and only if it is not regular. -/
theorem isCriticalMultivector_iff_not_isRegularMultivector {V : Set X} :
    IsCriticalMultivector V ↔ ¬ IsRegularMultivector V := by
  simp [not_subsingleton_iff_nontrivial]

/-- Every minimal singleton `{v}` is critical. -/
theorem isCriticalMultivector_singleton {v : X} (hv : ∀ x, x ≤ v → x = v) :
    IsCriticalMultivector ({v} : Set X) :=
  ⟨0, nontrivial_conleyIndex_singleton_zero hv⟩

/-- Every elementary collapsible vertex-edge pair `{v, e}` is regular. -/
theorem isRegularMultivector_collapsiblePair {v w e : X}
    (hve : v < e) (hwe : w < e) (hwv : w ≠ v)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x ≤ e → x = v ∨ x = w ∨ x = e) : IsRegularMultivector ({v, e} : Set X) :=
  subsingleton_conleyIndex_collapsiblePair ℤ hve hwe hwv hv hw he

/-- Every isolated height-$1$ edge `{e}` is critical. -/
theorem isCriticalMultivector_isolatedEdge {v w e : X}
    (hve : v < e) (hwe : w < e) (hvw : v ≠ w)
    (hv : ∀ x, x ≤ v → x = v) (hw : ∀ x, x ≤ w → x = w)
    (he : ∀ x, x < e → x = v ∨ x = w) : IsCriticalMultivector ({e} : Set X) :=
  ⟨1, nontrivial_conleyIndex_isolatedEdge_one hve hwe hvw hv hw he⟩

end RegularAndCritical

section FinitePosetDynamics

variable [PartialOrder X] [Fintype X] [DecidableEq X]

/-- Bundled partial solution $\varphi : \mathrm{dom}\,\varphi \to X$ of $\Pi_{\mathcal{V}}$ in
$A$ on a nonempty $\mathbb{Z}$-interval. -/
@[ext]
structure MultivectorSolution (𝒱 : MultivectorField X) (A : Set X) where
  /-- Nonempty $\mathbb{Z}$-interval domain $\mathrm{dom}\,\varphi$. -/
  dom : Set ℤ
  /-- Nonemptiness of `dom`. -/
  dom_nonempty : dom.Nonempty
  /-- Order-convexity of `dom` in $\mathbb{Z}$. -/
  ordConnected_dom : OrdConnected dom
  /-- Trajectory evaluation on `dom`. -/
  toFun : dom → X
  /-- Image of `toFun` lies in `A`. -/
  mem_set : ∀ t : dom, toFun t ∈ A
  /-- Transition rule $\varphi(i + 1) \in \Pi_{\mathcal{V}}(\varphi(i))$. -/
  step_mem : ∀ (i : ℤ) (hi : i ∈ dom) (hi1 : i + 1 ∈ dom),
    toFun ⟨i + 1, hi1⟩ ∈ multivectorImage 𝒱 (toFun ⟨i, hi⟩)

/-- A partial solution $\varphi$ is a *path* if its domain is bounded below and above. -/
def MultivectorSolution.IsPath {𝒱 : MultivectorField X} {A : Set X}
    (φ : MultivectorSolution 𝒱 A) : Prop :=
  BddBelow φ.dom ∧ BddAbove φ.dom

/-- Characterization of `MultivectorSolution.IsPath`. -/
@[simp, grind =] theorem MultivectorSolution.isPath_iff {𝒱 : MultivectorField X} {A : Set X}
    {φ : MultivectorSolution 𝒱 A} : φ.IsPath ↔ BddBelow φ.dom ∧ BddAbove φ.dom := .rfl

/-- Predicate that $\varphi : \mathbb{Z} \to X$ is a full solution of $\Pi_{\mathcal{V}}$ in
$A$. -/
def IsFullSolution (𝒱 : MultivectorField X) (A : Set X) (φ : ℤ → X) : Prop :=
  (∀ t : ℤ, φ t ∈ A) ∧ ∀ t : ℤ, φ (t + 1) ∈ multivectorImage 𝒱 (φ t)

/-- Characterization of `IsFullSolution`. -/
@[simp, grind =] theorem isFullSolution_iff {𝒱 : MultivectorField X} {A : Set X} {φ : ℤ → X} :
    IsFullSolution 𝒱 A φ ↔
      (∀ t : ℤ, φ t ∈ A) ∧ ∀ t : ℤ, φ (t + 1) ∈ multivectorImage 𝒱 (φ t) := .rfl

/-- Bundled full solution $\varphi : \mathbb{Z} \to X$ of $\Pi_{\mathcal{V}}$ in $A$. -/
abbrev FullSolution (𝒱 : MultivectorField X) (A : Set X) : Type _ :=
  {φ : ℤ → X // IsFullSolution 𝒱 A φ}

/-- Coercion of a `FullSolution` to a `MultivectorSolution` with domain `Set.univ`. -/
def FullSolution.toMultivectorSolution {𝒱 : MultivectorField X} {A : Set X}
    (φ : FullSolution 𝒱 A) : MultivectorSolution 𝒱 A :=
  ⟨univ, ⟨0, trivial⟩, ordConnected_univ, fun t ↦ φ.1 t.1,
    fun t ↦ (isFullSolution_iff.mp φ.2).1 t.1,
    fun i _ _ ↦ (isFullSolution_iff.mp φ.2).2 i⟩

/-- Definitional equation for `FullSolution.toMultivectorSolution`. -/
theorem FullSolution.toMultivectorSolution_def {𝒱 : MultivectorField X} {A : Set X}
    (φ : FullSolution 𝒱 A) :
    φ.toMultivectorSolution =
      ⟨univ, ⟨0, trivial⟩, ordConnected_univ, fun t ↦ φ.1 t.1,
        fun t ↦ (isFullSolution_iff.mp φ.2).1 t.1,
        fun i _ _ ↦ (isFullSolution_iff.mp φ.2).2 i⟩ := by rfl

/-- Domain of `φ.toMultivectorSolution` is `Set.univ`. -/
@[simp] theorem FullSolution.toMultivectorSolution_dom {𝒱 : MultivectorField X} {A : Set X}
    (φ : FullSolution 𝒱 A) : φ.toMultivectorSolution.dom = univ := by rfl

/-- Evaluation of `φ.toMultivectorSolution` agrees with `φ.1`. -/
@[simp] theorem FullSolution.toMultivectorSolution_toFun {𝒱 : MultivectorField X} {A : Set X}
    (φ : FullSolution 𝒱 A) (t : φ.toMultivectorSolution.dom) :
    φ.toMultivectorSolution.toFun t = φ.1 t.1 := by rfl

/-- Left-essentiality of $\varphi : \mathbb{Z} \to X$: escape times from every visited regular
multivector are unbounded below. -/
def IsLeftEssential (𝒱 : MultivectorField X) (φ : ℤ → X) : Prop :=
  ∀ x ∈ range φ, IsRegularMultivector (multivectorOf 𝒱 x : Set X) →
    ¬ BddBelow {t : ℤ | φ t ∉ multivectorOf 𝒱 x}

/-- Characterization of `IsLeftEssential`. -/
theorem isLeftEssential_iff {𝒱 : MultivectorField X} {φ : ℤ → X} :
    IsLeftEssential 𝒱 φ ↔ ∀ x ∈ range φ, IsRegularMultivector (multivectorOf 𝒱 x : Set X) →
      ¬ BddBelow {t : ℤ | φ t ∉ multivectorOf 𝒱 x} := .rfl

/-- Right-essentiality of $\varphi : \mathbb{Z} \to X$: escape times from every visited regular
multivector are unbounded above. -/
def IsRightEssential (𝒱 : MultivectorField X) (φ : ℤ → X) : Prop :=
  ∀ x ∈ range φ, IsRegularMultivector (multivectorOf 𝒱 x : Set X) →
    ¬ BddAbove {t : ℤ | φ t ∉ multivectorOf 𝒱 x}

/-- Characterization of `IsRightEssential`. -/
theorem isRightEssential_iff {𝒱 : MultivectorField X} {φ : ℤ → X} :
    IsRightEssential 𝒱 φ ↔ ∀ x ∈ range φ, IsRegularMultivector (multivectorOf 𝒱 x : Set X) →
      ¬ BddAbove {t : ℤ | φ t ∉ multivectorOf 𝒱 x} := .rfl

/-- An *essential solution* is a full solution in $X$ that is both left- and right-essential. -/
def IsEssentialSolution (𝒱 : MultivectorField X) (φ : ℤ → X) : Prop :=
  IsFullSolution 𝒱 univ φ ∧ IsLeftEssential 𝒱 φ ∧ IsRightEssential 𝒱 φ

/-- Characterization of `IsEssentialSolution`. -/
@[simp, grind =] theorem isEssentialSolution_iff {𝒱 : MultivectorField X} {φ : ℤ → X} :
    IsEssentialSolution 𝒱 φ ↔
      IsFullSolution 𝒱 univ φ ∧ IsLeftEssential 𝒱 φ ∧ IsRightEssential 𝒱 φ := .rfl

/-- The collection $\mathrm{eSol}(A)$ of essential solutions with image contained in $A$. -/
def essentialSolutions (𝒱 : MultivectorField X) (A : Set X) : Set (ℤ → X) :=
  {φ : ℤ → X | IsEssentialSolution 𝒱 φ ∧ range φ ⊆ A}

/-- Definitional unfolding of `essentialSolutions`. -/
theorem essentialSolutions_def (𝒱 : MultivectorField X) (A : Set X) :
    essentialSolutions 𝒱 A = {φ : ℤ → X | IsEssentialSolution 𝒱 φ ∧ range φ ⊆ A} := by rfl

/-- Membership characterization for `essentialSolutions`. -/
@[simp, grind =] theorem mem_essentialSolutions_iff {𝒱 : MultivectorField X} {A : Set X}
    {φ : ℤ → X} :
    φ ∈ essentialSolutions 𝒱 A ↔ IsEssentialSolution 𝒱 φ ∧ range φ ⊆ A := .rfl

/-- Invariant part $\mathrm{Inv}(A)$: union of images of essential solutions in $A$. -/
def invPart (𝒱 : MultivectorField X) (A : Set X) : Set X :=
  ⋃ φ ∈ essentialSolutions 𝒱 A, range φ

/-- Definitional unfolding of `invPart`. -/
theorem invPart_def (𝒱 : MultivectorField X) (A : Set X) :
    invPart 𝒱 A = ⋃ φ ∈ essentialSolutions 𝒱 A, range φ := by rfl

/-- Membership characterization for `invPart`. -/
@[simp, grind =] theorem mem_invPart_iff {𝒱 : MultivectorField X} {A : Set X} {x : X} :
    x ∈ invPart 𝒱 A ↔ ∃ φ ∈ essentialSolutions 𝒱 A, x ∈ range φ := by
  simp [invPart_def]

/-- The invariant part of $A$ is contained in $A$. -/
theorem invPart_subset (𝒱 : MultivectorField X) (A : Set X) : invPart 𝒱 A ⊆ A :=
  iUnion₂_subset fun _ hφ ↦ hφ.2

/-- Taking invariant parts is monotone under set inclusion. -/
@[gcongr, mono] theorem invPart_mono (𝒱 : MultivectorField X) : Monotone (invPart 𝒱) :=
  fun _ _ hAB _ h ↦ let ⟨φ, ⟨hes, hr⟩, hx⟩ := mem_invPart_iff.mp h
    mem_invPart_iff.mpr ⟨φ, ⟨hes, hr.trans hAB⟩, hx⟩

/-- The invariant part of the empty set is empty. -/
@[simp] theorem invPart_empty (𝒱 : MultivectorField X) : invPart 𝒱 ∅ = ∅ :=
  subset_empty_iff.mp (invPart_subset 𝒱 ∅)

/-- A subset $A \subseteq X$ is *invariant* if $\mathrm{Inv}(A) = A$. -/
def IsInvariantSet (𝒱 : MultivectorField X) (A : Set X) : Prop := invPart 𝒱 A = A

/-- Characterization of `IsInvariantSet`. -/
@[simp, grind =] theorem isInvariantSet_iff {𝒱 : MultivectorField X} {A : Set X} :
    IsInvariantSet 𝒱 A ↔ invPart 𝒱 A = A := .rfl

/-- For every $A \subseteq X$, $\mathrm{Inv}(A)$ is an invariant set. -/
theorem isInvariantSet_invPart (𝒱 : MultivectorField X) (A : Set X) :
    IsInvariantSet 𝒱 (invPart 𝒱 A) :=
  Subset.antisymm (invPart_subset 𝒱 _) fun _ hx ↦ let ⟨φ, hφ, hxφ⟩ := mem_invPart_iff.mp hx
    mem_invPart_iff.mpr ⟨φ, ⟨hφ.1, fun _ hy ↦ mem_invPart_iff.mpr ⟨φ, hφ, hy⟩⟩, hxφ⟩

/-- The empty set is invariant under every multivector field. -/
theorem isInvariantSet_empty (𝒱 : MultivectorField X) : IsInvariantSet 𝒱 ∅ :=
  invPart_empty 𝒱

/-- A closed set $N \subseteq X$ *isolates* $S \subseteq N$ if every path in $N$ with endpoints
in $S$ remains in $S$ and $\Pi_{\mathcal{V}}(S) \subseteq N$. -/
def IsIsolatingSet (𝒱 : MultivectorField X) (S N : Set X) : Prop :=
  @IsClosed X (Topology.upperSet X) N ∧ S ⊆ N ∧
    (∀ (φ : MultivectorSolution 𝒱 N), φ.IsPath →
      ∀ (a b : ℤ) (ha : IsLeast φ.dom a) (hb : IsGreatest φ.dom b),
        φ.toFun ⟨a, ha.1⟩ ∈ S → φ.toFun ⟨b, hb.1⟩ ∈ S → ∀ t : φ.dom, φ.toFun t ∈ S) ∧
    multivectorSetImage 𝒱 S ⊆ N

/-- Characterization of `IsIsolatingSet`. -/
theorem isIsolatingSet_iff {𝒱 : MultivectorField X} {S N : Set X} :
    IsIsolatingSet 𝒱 S N ↔ @IsClosed X (Topology.upperSet X) N ∧ S ⊆ N ∧
      (∀ (φ : MultivectorSolution 𝒱 N), φ.IsPath →
        ∀ (a b : ℤ) (ha : IsLeast φ.dom a) (hb : IsGreatest φ.dom b),
          φ.toFun ⟨a, ha.1⟩ ∈ S → φ.toFun ⟨b, hb.1⟩ ∈ S → ∀ t : φ.dom, φ.toFun t ∈ S) ∧
      multivectorSetImage 𝒱 S ⊆ N := .rfl

/-- An *isolated invariant set* is an invariant set admitting an isolating set. -/
def IsIsolatedInvariantSet (𝒱 : MultivectorField X) (S : Set X) : Prop :=
  IsInvariantSet 𝒱 S ∧ ∃ N : Set X, IsIsolatingSet 𝒱 S N

/-- Characterization of `IsIsolatedInvariantSet`. -/
theorem isIsolatedInvariantSet_iff {𝒱 : MultivectorField X} {S : Set X} :
    IsIsolatedInvariantSet 𝒱 S ↔ IsInvariantSet 𝒱 S ∧ ∃ N : Set X, IsIsolatingSet 𝒱 S N := .rfl

/-- The empty set is an isolated invariant set under every multivector field. -/
theorem isIsolatedInvariantSet_empty (𝒱 : MultivectorField X) : IsIsolatedInvariantSet 𝒱 ∅ :=
  ⟨isInvariantSet_empty 𝒱, ∅, isClosed_upperSet_iff.mpr isLowerSet_empty, Subset.rfl,
    fun φ _ _ _ _ _ _ _ t ↦ φ.mem_set t, by simp [multivectorSetImage_def]⟩

/-- A subset $A \subseteq X$ is $\mathcal{V}$-compatible if $[x]_{\mathcal{V}} \subseteq A$ for
every $x \in A$. -/
def IsMultivectorCompatible (𝒱 : MultivectorField X) (A : Set X) : Prop :=
  ∀ x ∈ A, (multivectorOf 𝒱 x : Set X) ⊆ A

/-- Characterization of `IsMultivectorCompatible`. -/
@[simp, grind =] theorem isMultivectorCompatible_iff {𝒱 : MultivectorField X} {A : Set X} :
    IsMultivectorCompatible 𝒱 A ↔ ∀ x ∈ A, (multivectorOf 𝒱 x : Set X) ⊆ A := .rfl

/-- The whole space `Set.univ` is $\mathcal{V}$-compatible. -/
theorem isMultivectorCompatible_univ (𝒱 : MultivectorField X) :
    IsMultivectorCompatible 𝒱 univ :=
  fun _ _ _ _ ↦ trivial

/-- If $A$ is $\mathcal{V}$-compatible, then $\mathrm{Inv}(A)$ is also
$\mathcal{V}$-compatible. -/
theorem isMultivectorCompatible_invPart (𝒱 : MultivectorField X) {A : Set X}
    (hA : IsMultivectorCompatible 𝒱 A) : IsMultivectorCompatible 𝒱 (invPart 𝒱 A) := by
  intro x hx y hy
  obtain ⟨φ, ⟨⟨⟨_, hφstep⟩, hleft, hright⟩, hφA⟩, t₀, rfl⟩ := mem_invPart_iff.mp hx
  let ψ : ℤ → X := fun t ↦ if t ≤ t₀ then φ t else if t = t₀ + 1 then y else φ (t - 1)
  have hψ_le : ∀ s ≤ t₀, ψ s = φ s := fun s hs ↦ by simp [ψ, hs]
  have hψ_eq : ψ (t₀ + 1) = y := by simp [ψ, show ¬ t₀ + 1 ≤ t₀ by omega]
  have hψ_gt : ∀ s, t₀ + 2 ≤ s → ψ s = φ (s - 1) := fun s hs ↦ by
    simp [ψ, show ¬ s ≤ t₀ by omega, show s ≠ t₀ + 1 by omega]
  have hxy_mv : multivectorOf 𝒱 y = multivectorOf 𝒱 (φ t₀) :=
    ((multivectorOf_eq_iff 𝒱).mpr hy).symm
  have hψ_mv : ∀ s, ∃ u, multivectorOf 𝒱 (φ u) = multivectorOf 𝒱 (ψ s) := fun s ↦ by
    dsimp only [ψ]; split_ifs; exacts [⟨s, rfl⟩, ⟨t₀, hxy_mv.symm⟩, ⟨s - 1, rfl⟩]
  have hψ_full : IsFullSolution 𝒱 univ ψ := ⟨fun _ ↦ trivial, fun t ↦ by
    by_cases ht1 : t + 1 ≤ t₀
    · rw [hψ_le _ ht1, hψ_le _ (by omega)]; exact hφstep t
    · by_cases ht0 : t = t₀
      · subst ht0; rw [hψ_eq, hψ_le _ le_rfl]; exact subset_multivectorImage 𝒱 _ hy
      · by_cases ht_eq : t = t₀ + 1
        · subst ht_eq
          rw [hψ_gt (t₀ + 1 + 1) (by omega), hψ_eq, multivectorImage_eq_posetClosure, hxy_mv,
            show t₀ + 1 + 1 - 1 = t₀ + 1 by omega, ← multivectorImage_eq_posetClosure]
          exact hφstep t₀
        · rw [hψ_gt (t + 1) (by omega), hψ_gt t (by omega),
            show t + 1 - 1 = t - 1 + 1 by omega]
          exact hφstep (t - 1)⟩
  have hψ_left : IsLeftEssential 𝒱 ψ := by
    rintro _ ⟨s, rfl⟩ hreg ⟨B, hB⟩; obtain ⟨u, hu⟩ := hψ_mv s
    refine hleft (φ u) ⟨u, rfl⟩ (hu ▸ hreg) ⟨min B t₀, fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have htψ : ψ t ∉ multivectorOf 𝒱 (ψ s) := by
      rw [hψ_le t (hlt.le.trans (min_le_right _ _)), ← hu]; exact ht
    exact absurd (hB htψ) (not_le.mpr (lt_of_lt_of_le hlt (min_le_left _ _)))
  have hψ_right : IsRightEssential 𝒱 ψ := by
    rintro _ ⟨s, rfl⟩ hreg ⟨B, hB⟩; obtain ⟨u, hu⟩ := hψ_mv s
    refine hright (φ u) ⟨u, rfl⟩ (hu ▸ hreg) ⟨max B (t₀ + 2), fun t ht ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have htψ : ψ (t + 1) ∉ multivectorOf 𝒱 (ψ s) := by
      rw [hψ_gt (t + 1) (by omega), show t + 1 - 1 = t by omega, ← hu]; exact ht
    have := hB htψ; have := lt_of_le_of_lt (le_max_left _ _) hgt; omega
  refine mem_invPart_iff.mpr ⟨ψ, ⟨⟨hψ_full, hψ_left, hψ_right⟩, ?_⟩, t₀ + 1, hψ_eq⟩
  rintro _ ⟨s, rfl⟩; dsimp only [ψ]; split_ifs
  exacts [hφA ⟨s, rfl⟩, hA (φ t₀) (hφA ⟨t₀, rfl⟩) hy, hφA ⟨s - 1, rfl⟩]

/-- The $\mathcal{V}$-hull $\langle A \rangle_{\mathcal{V}}$: intersection of all locally closed
and $\mathcal{V}$-compatible subsets containing $A$. -/
def multivectorHull (𝒱 : MultivectorField X) (A : Set X) : Set X :=
  ⋂₀ {B : Set X |
    A ⊆ B ∧ @IsLocallyClosed X (Topology.upperSet X) B ∧ IsMultivectorCompatible 𝒱 B}

/-- Definitional unfolding of `multivectorHull`. -/
theorem multivectorHull_def (𝒱 : MultivectorField X) (A : Set X) :
    multivectorHull 𝒱 A = ⋂₀ {B : Set X |
      A ⊆ B ∧ @IsLocallyClosed X (Topology.upperSet X) B ∧ IsMultivectorCompatible 𝒱 B} := by
  rfl

/-- Every set $A \subseteq X$ is contained in its $\mathcal{V}$-hull
$\langle A \rangle_{\mathcal{V}}$. -/
theorem subset_multivectorHull (𝒱 : MultivectorField X) (A : Set X) :
    A ⊆ multivectorHull 𝒱 A :=
  subset_sInter fun _ hB ↦ hB.1

/-- The $\mathcal{V}$-hull of $A$ is contained in every locally closed $\mathcal{V}$-compatible
superset $B \supseteq A$. -/
theorem multivectorHull_minimal (𝒱 : MultivectorField X) {A B : Set X} (hAB : A ⊆ B)
    (hLC : @IsLocallyClosed X (Topology.upperSet X) B) (hC : IsMultivectorCompatible 𝒱 B) :
    multivectorHull 𝒱 A ⊆ B :=
  sInter_subset_of_mem ⟨hAB, hLC, hC⟩

/-- The $\mathcal{V}$-hull $\langle A \rangle_{\mathcal{V}}$ is locally closed in
`Topology.upperSet X`. -/
theorem isLocallyClosed_multivectorHull (𝒱 : MultivectorField X) (A : Set X) :
    @IsLocallyClosed X (Topology.upperSet X) (multivectorHull 𝒱 A) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr
    ⟨fun _ hx _ hz _ hy B hB ↦
      (isLocallyClosed_upperSet_iff_ordConnected.mp hB.2.1).out (hx B hB) (hz B hB) hy⟩

/-- The $\mathcal{V}$-hull $\langle A \rangle_{\mathcal{V}}$ is $\mathcal{V}$-compatible. -/
theorem isMultivectorCompatible_multivectorHull (𝒱 : MultivectorField X) (A : Set X) :
    IsMultivectorCompatible 𝒱 (multivectorHull 𝒱 A) :=
  fun x hx ↦ subset_sInter fun _ hB ↦ hB.2.2 x (sInter_subset_of_mem hB hx)

/-- Combinatorial $\alpha$-limit set $\alpha(\varphi) :=
\langle \bigcap_{t < 0} \varphi((-\infty, t]) \rangle_{\mathcal{V}}$. -/
def alphaLimit (𝒱 : MultivectorField X) (φ : ℤ → X) : Set X :=
  multivectorHull 𝒱 (⋂ (t : ℤ) (_ : t < 0), φ '' Iic t)

/-- Definitional unfolding of `alphaLimit`. -/
theorem alphaLimit_def (𝒱 : MultivectorField X) (φ : ℤ → X) :
    alphaLimit 𝒱 φ = multivectorHull 𝒱 (⋂ (t : ℤ) (_ : t < 0), φ '' Iic t) := by rfl

/-- Combinatorial $\omega$-limit set $\omega(\varphi) :=
\langle \bigcap_{t > 0} \varphi([t, \infty)) \rangle_{\mathcal{V}}$. -/
def omegaLimit (𝒱 : MultivectorField X) (φ : ℤ → X) : Set X :=
  multivectorHull 𝒱 (⋂ (t : ℤ) (_ : 0 < t), φ '' Ici t)

/-- Definitional unfolding of `omegaLimit`. -/
theorem omegaLimit_def (𝒱 : MultivectorField X) (φ : ℤ → X) :
    omegaLimit 𝒱 φ = multivectorHull 𝒱 (⋂ (t : ℤ) (_ : 0 < t), φ '' Ici t) := by rfl

/-- Dynamical Morse decomposition of a $\mathcal{V}$-compatible invariant set $S \subseteq X$
indexed by a finite poset $(P, \le)$. -/
def IsDynamicalMorseDecomposition (𝒱 : MultivectorField X) (S : Set X)
    {P : Type*} [PartialOrder P] (M : P → Set X) : Prop :=
  Finite P ∧ IsMultivectorCompatible 𝒱 S ∧ IsInvariantSet 𝒱 S ∧
    (∀ p : P, M p ⊆ S ∧ IsIsolatedInvariantSet 𝒱 (M p)) ∧
    Pairwise (fun p q : P ↦ Disjoint (M p) (M q)) ∧
    ∀ φ ∈ essentialSolutions 𝒱 S,
      (∃ r : P, range φ ⊆ M r) ∨
        ∃ p q : P, p < q ∧ alphaLimit 𝒱 φ ⊆ M q ∧ omegaLimit 𝒱 φ ⊆ M p

/-- Characterization of `IsDynamicalMorseDecomposition`. -/
theorem isDynamicalMorseDecomposition_iff {𝒱 : MultivectorField X} {S : Set X}
    {P : Type*} [PartialOrder P] {M : P → Set X} :
    IsDynamicalMorseDecomposition 𝒱 S M ↔
      Finite P ∧ IsMultivectorCompatible 𝒱 S ∧ IsInvariantSet 𝒱 S ∧
        (∀ p : P, M p ⊆ S ∧ IsIsolatedInvariantSet 𝒱 (M p)) ∧
        Pairwise (fun p q : P ↦ Disjoint (M p) (M q)) ∧
        ∀ φ ∈ essentialSolutions 𝒱 S,
          (∃ r : P, range φ ⊆ M r) ∨
            ∃ p q : P, p < q ∧ alphaLimit 𝒱 φ ⊆ M q ∧ omegaLimit 𝒱 φ ⊆ M p := .rfl

private theorem isMultivectorCompatible_scc (𝒱 : MultivectorField X) (C : (mGraph 𝒱).SCC) :
    IsMultivectorCompatible 𝒱 ((sccEquivMorseSets 𝒱 C).1 : Set X) := fun x hx y hy ↦ by
  rw [Finset.mem_coe, mem_sccEquivMorseSets_iff] at hx ⊢
  rwa [show multivectorSubtype 𝒱 y = multivectorSubtype 𝒱 x from
    ((multivectorSubtype_eq_iff 𝒱).mpr hy).symm]

private theorem toSCC_mono_of_step {𝒱 : MultivectorField X} {x y : X}
    (h : y ∈ multivectorImage 𝒱 x) :
    (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) ≤
      (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 y) := by
  refine Digraph.toSCC_le_of_adj ?_
  rw [mGraph_adj_iff, coe_multivectorSubtype, coe_multivectorSubtype]
  exact ⟨y, mem_multivectorOf_self 𝒱 y, multivectorImage_eq_posetClosure 𝒱 x ▸ h⟩

private theorem toSCC_mono_of_solution {𝒱 : MultivectorField X} {A : Set X}
    (φ : MultivectorSolution 𝒱 A) {i j : ℤ} (hij : i ≤ j) (hi : i ∈ φ.dom) (hj : j ∈ φ.dom) :
    (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ.toFun ⟨i, hi⟩)) ≤
      (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ.toFun ⟨j, hj⟩)) := by
  induction j, hij using Int.leInduction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hk : k ∈ φ.dom := φ.ordConnected_dom.out hi hj ⟨hik, by omega⟩
    exact (ih hk).trans (toSCC_mono_of_step (φ.step_mem k hk hj))

private theorem mem_sccSet_of_mem_part {𝒱 : MultivectorField X} {C : (mGraph 𝒱).SCC}
    {B : {V : Finset X // V ∈ 𝒱.parts}} (hBC : B ∈ C.carrier) {b : X} (hb : b ∈ B.1) :
    b ∈ ((sccEquivMorseSets 𝒱 C).1 : Set X) := by
  rw [Finset.mem_coe, mem_sccEquivMorseSets_iff, multivectorSubtype_eq_of_mem 𝒱 hb]
  exact hBC

private theorem exists_chain_in_scc (𝒱 : MultivectorField X) {C : (mGraph 𝒱).SCC}
    {U W : {V : Finset X // V ∈ 𝒱.parts}} (hU : U ∈ C.carrier) (hW : W ∈ C.carrier)
    {u w : X} (hu : u ∈ U.1) (hw : w ∈ W.1) :
    ∃ (m : ℕ) (f : ℕ → X), f 0 = u ∧ f (m + 1) = w ∧
      (∀ i ≤ m + 1, f i ∈ ((sccEquivMorseSets 𝒱 C).1 : Set X)) ∧
      ∀ i ≤ m, f (i + 1) ∈ multivectorImage 𝒱 (f i) := by
  have haux {B : {V : Finset X // V ∈ 𝒱.parts}} (hUB : ReflTransGen (mGraph 𝒱).Adj U B)
      (hBC : B ∈ C.carrier) (b : X) (hb : b ∈ B.1) :
      ∃ (m : ℕ) (f : ℕ → X), f 0 = u ∧ f (m + 1) = b ∧
        (∀ i ≤ m + 1, f i ∈ ((sccEquivMorseSets 𝒱 C).1 : Set X)) ∧
        ∀ i ≤ m, f (i + 1) ∈ multivectorImage 𝒱 (f i) := by
    induction hUB generalizing b with
    | refl =>
      refine ⟨0, fun i ↦ if i = 0 then u else b, rfl, by simp, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only; split_ifs
        exacts [mem_sccSet_of_mem_part hU hu, mem_sccSet_of_mem_part hU hb]
      · obtain rfl : i = 0 := by omega
        simp only [↓reduceIte, Nat.reduceAdd, one_ne_zero, multivectorImage_eq_posetClosure]
        rw [multivectorOf_eq_of_mem 𝒱 U.2 hu]; exact subset_posetClosure _ hb
    | @tail D B' hUD hDB ih =>
      obtain ⟨y, hyB, hycl⟩ := mGraph_adj_iff.mp hDB
      obtain ⟨d, hdD, -⟩ := mem_posetClosure_iff.mp hycl
      obtain ⟨m, f, hf0, hfm, hfC, hfstep⟩ := ih
        (Digraph.SCC.mem_carrier_of_reflTransGen_between hU hBC hUD (.single hDB)) d hdD
      let g : ℕ → X := fun i ↦ if i ≤ m + 1 then f i else if i = m + 2 then y else b
      refine ⟨m + 2, g, by simp [g, hf0], by simp [g], fun i _ ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [g]; split_ifs with h1
        exacts [hfC i h1, mem_sccSet_of_mem_part hBC hyB, mem_sccSet_of_mem_part hBC hb]
      · by_cases him : i ≤ m
        · rw [show g i = f i by simp [g, show i ≤ m + 1 by omega],
            show g (i + 1) = f (i + 1) by simp [g, show i + 1 ≤ m + 1 by omega]]
          exact hfstep i him
        · by_cases hi1 : i = m + 1
          · subst hi1; rw [show g (m + 1) = d by simp [g, hfm],
              show g (m + 1 + 1) = y by simp [g, show ¬ m + 1 + 1 ≤ m + 1 by omega],
              multivectorImage_eq_posetClosure, multivectorOf_eq_of_mem 𝒱 D.2 hdD]
            exact hycl
          · obtain rfl : i = m + 2 := by omega
            rw [show g (m + 2) = y by simp [g, show ¬ m + 2 ≤ m + 1 by omega],
              show g (m + 2 + 1) = b by simp [g, show ¬ m + 2 + 1 ≤ m + 1 by omega],
              multivectorImage_eq_posetClosure, multivectorOf_eq_of_mem 𝒱 B'.2 hyB]
            exact subset_posetClosure _ hb
  exact haux (Digraph.SCC.reflTransGen_of_mem_carrier hU hW) hW w hw

private theorem singleton_scc_mv_eq (𝒱 : MultivectorField X) {C : (mGraph 𝒱).SCC}
    (hcard1 : #C.finset = 1) {x : X}
    (hx : (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) = C) :
    (multivectorOf 𝒱 x : Set X) = ((sccEquivMorseSets 𝒱 C).1 : Set X) := by
  obtain ⟨V, hVfin⟩ := Finset.card_eq_one.mp hcard1
  have hKV : ((sccEquivMorseSets 𝒱 C).1 : Set X) = (V.1 : Set X) := by
    ext z; rw [Finset.mem_coe, mem_sccEquivMorseSets_iff, ← C.mem_finset, hVfin,
      Finset.mem_singleton]
    exact ⟨fun h ↦ by
        rw [← h, coe_multivectorSubtype]; exact mem_multivectorOf_self 𝒱 z,
      fun hz ↦ multivectorSubtype_eq_of_mem 𝒱 hz⟩
  have hxV : x ∈ V.1 :=
    Finset.mem_coe.mp (hKV ▸ (mem_sccEquivMorseSets_iff (C := C)).mpr hx)
  rw [hKV, multivectorOf_eq_of_mem 𝒱 V.2 hxV]

private theorem invPart_scc_dichotomy (𝒱 : MultivectorField X) (C : (mGraph 𝒱).SCC) :
    (#C.finset = 1 ∧ IsRegularMultivector ((sccEquivMorseSets 𝒱 C).1 : Set X) ∧
        invPart 𝒱 ((sccEquivMorseSets 𝒱 C).1 : Set X) = ∅) ∨
      invPart 𝒱 ((sccEquivMorseSets 𝒱 C).1 : Set X) =
        ((sccEquivMorseSets 𝒱 C).1 : Set X) := by
  let K : Set X := ((sccEquivMorseSets 𝒱 C).1 : Set X)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt C.card_finset_pos) with hcard1 | hcard2
  · by_cases hreg : IsRegularMultivector K
    · refine Or.inl ⟨hcard1.symm, hreg, eq_empty_iff_forall_notMem.mpr fun _ hx ↦ ?_⟩
      obtain ⟨φ, ⟨⟨_, hleft, _⟩, hφK⟩, -⟩ := mem_invPart_iff.mp hx
      have hmv := singleton_scc_mv_eq 𝒱 hcard1.symm
        ((mem_sccEquivMorseSets_iff (C := C)).mp (hφK ⟨0, rfl⟩))
      refine hleft (φ 0) ⟨0, rfl⟩ (hmv.symm ▸ hreg) ⟨0, fun t ht ↦ ?_⟩
      exact absurd (Finset.mem_coe.mp (hmv.symm ▸ hφK ⟨t, rfl⟩)) ht
    · right; refine Subset.antisymm (invPart_subset 𝒱 K) fun x hx ↦ ?_
      have hmv : (multivectorOf 𝒱 x : Set X) = K :=
        singleton_scc_mv_eq 𝒱 hcard1.symm ((mem_sccEquivMorseSets_iff (C := C)).mp hx)
      refine mem_invPart_iff.mpr ⟨fun _ ↦ x, ⟨⟨⟨fun _ ↦ trivial,
        fun _ ↦ mem_multivectorImage_self 𝒱 x⟩, ?_, ?_⟩, ?_⟩, 0, rfl⟩
      · rintro z ⟨_, hzx⟩ hz; dsimp only at hzx; subst hzx; exact (hreg (hmv ▸ hz)).elim
      · rintro z ⟨_, hzx⟩ hz; dsimp only at hzx; subst hzx; exact (hreg (hmv ▸ hz)).elim
      · rintro z ⟨_, hzx⟩; dsimp only at hzx; subst hzx; exact hx
  · right; refine Subset.antisymm (invPart_subset 𝒱 K) fun x hx ↦ ?_
    let U := multivectorSubtype 𝒱 x
    have hUfin : U ∈ C.finset := C.mem_finset.mpr ((mem_sccEquivMorseSets_iff (C := C)).mp hx)
    obtain ⟨W, hWfin, hWU⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard2).exists_ne U
    obtain ⟨w, hwW⟩ := 𝒱.nonempty_of_mem_parts W.2
    have hxU : x ∈ U.1 := by rw [coe_multivectorSubtype]; exact mem_multivectorOf_self 𝒱 x
    obtain ⟨m₁, f₁, hf₁0, hf₁w, hf₁K, hf₁step⟩ := exists_chain_in_scc 𝒱
      (C.mem_finset.mp hUfin) (C.mem_finset.mp hWfin) hxU hwW
    obtain ⟨m₂, f₂, hf₂0, hf₂x, hf₂K, hf₂step⟩ := exists_chain_in_scc 𝒱
      (C.mem_finset.mp hWfin) (C.mem_finset.mp hUfin) hwW hxU
    let L₁ := m₁ + 1; let L₂ := m₂ + 1; let L := L₁ + L₂
    let cyc : ℕ → X := fun i ↦ if i ≤ L₁ then f₁ i else f₂ (i - L₁)
    have hcyc0 : cyc 0 = x := by simp [cyc, hf₁0]
    have hcycL1 : cyc L₁ = w := by simp [cyc, L₁, hf₁w]
    have hcycL : cyc L = x := by simp [cyc, show ¬ L ≤ L₁ by omega, L, L₂, hf₂x]
    have hcycK : ∀ i < L, cyc i ∈ K := fun i _ ↦ by
      dsimp only [cyc]; split_ifs with h1; exacts [hf₁K i h1, hf₂K _ (by omega)]
    have hcyc_step : ∀ i < L, cyc (i + 1) ∈ multivectorImage 𝒱 (cyc i) := fun i _ ↦ by
      dsimp only [cyc]; split_ifs with h1 h2
      · exact hf₁step i (by omega)
      · obtain rfl : i = L₁ := by omega
        simpa only [L₁, hf₁w, add_tsub_cancel_left, ← hf₂0] using hf₂step 0 (Nat.zero_le _)
      · omega
      · simpa only [show i + 1 - L₁ = i - L₁ + 1 by omega] using hf₂step (i - L₁) (by omega)
    let φ : ℤ → X := fun t ↦ cyc (t % (L : ℤ)).toNat
    have hLpos : (0 : ℤ) < (L : ℤ) := by omega
    have hmod_lt : ∀ t : ℤ, (t % (L : ℤ)).toNat < L := fun t ↦ by
      have := Int.emod_nonneg t hLpos.ne'; have := Int.emod_lt_of_pos t hLpos; omega
    have hφ_full : IsFullSolution 𝒱 univ φ := ⟨fun _ ↦ trivial, fun t ↦ by
      let r := (t % (L : ℤ)).toNat; have hr_lt : r < L := hmod_lt t
      have hr_eq : (r : ℤ) = t % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hLpos.ne')
      have hstep := hcyc_step r hr_lt
      by_cases hr1 : r + 1 < L
      · have hmod1 : (t + 1) % (L : ℤ) = ((r + 1 : ℕ) : ℤ) := by
          rw [← Int.emod_add_emod t (L : ℤ) 1, ← hr_eq,
            show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
            Int.emod_eq_of_lt (by omega) (by omega)]
        simpa only [φ, hmod1, Int.toNat_natCast] using hstep
      · have hreq : r + 1 = L := by omega
        have hmod1 : (t + 1) % (L : ℤ) = 0 := by
          rw [← Int.emod_add_emod t (L : ℤ) 1, ← hr_eq,
            show (r : ℤ) + 1 = L by exact_mod_cast hreq, Int.emod_self]
        rw [hreq, hcycL] at hstep; simpa only [φ, hmod1, Int.toNat_zero, hcyc0] using hstep⟩
    have hxw_disj : ∀ z : X, x ∉ multivectorOf 𝒱 z ∨ w ∉ multivectorOf 𝒱 z := fun z ↦ by
      by_contra hboth; push Not at hboth
      exact hWU (((multivectorSubtype_eq_iff 𝒱).mpr hboth.1).symm.trans
        (((multivectorSubtype_eq_iff 𝒱).mpr hboth.2).trans
          (multivectorSubtype_eq_of_mem 𝒱 hwW))).symm
    have hφ_mul (k : ℤ) : φ (k * L) = x ∧ φ (k * L + L₁) = w :=
      ⟨by simp [φ, hcyc0], by
        have hm : (k * (L : ℤ) + L₁) % L = L₁ := by
          rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        simp [φ, hm, hcycL1]⟩
    have hL1 : (0 : ℤ) ≤ L₁ := by omega
    have hL2 : (1 : ℤ) ≤ L₂ := by omega
    have hLL : (L : ℤ) = L₁ + L₂ := by exact_mod_cast rfl
    have hesc (z : X) (B : ℤ) :
        (∃ t < B, φ t ∉ multivectorOf 𝒱 z) ∧ (∃ t > B, φ t ∉ multivectorOf 𝒱 z) := by
      let k₁ := min B 0 - 1; let k₂ := max B 0 + 1
      have : k₁ ≤ -1 := by omega
      have : k₁ ≤ B - 1 := by omega
      have : 1 ≤ k₂ := by omega
      have : B + 1 ≤ k₂ := by omega
      rcases hxw_disj z with hnx | hnw
      · exact ⟨⟨k₁ * L, by nlinarith, (hφ_mul k₁).1 ▸ hnx⟩,
          ⟨k₂ * L, by nlinarith, (hφ_mul k₂).1 ▸ hnx⟩⟩
      · exact ⟨⟨k₁ * L + L₁, by nlinarith, (hφ_mul k₁).2 ▸ hnw⟩,
          ⟨k₂ * L + L₁, by nlinarith, (hφ_mul k₂).2 ▸ hnw⟩⟩
    have hφ_left : IsLeftEssential 𝒱 φ := by
      rintro z _ _ ⟨B, hB⟩; obtain ⟨_, ht, hn⟩ := (hesc z B).1
      exact absurd (hB hn) (not_le.mpr ht)
    have hφ_right : IsRightEssential 𝒱 φ := by
      rintro z _ _ ⟨B, hB⟩; obtain ⟨_, ht, hn⟩ := (hesc z B).2
      exact absurd (hB hn) (not_le.mpr ht)
    exact mem_invPart_iff.mpr ⟨φ, ⟨⟨hφ_full, hφ_left, hφ_right⟩,
      fun _ ⟨t, ht⟩ ↦ ht ▸ hcycK _ (hmod_lt t)⟩, 0, by simpa using (hφ_mul 0).1⟩

/-- Every component invariant part $M_C = \mathrm{Inv}(K_C)$ is an isolated invariant set in
$X$. -/
theorem isIsolatedInvariantSet_invPart_scc (𝒱 : MultivectorField X) (C : (mGraph 𝒱).SCC) :
    IsIsolatedInvariantSet 𝒱 (invPart 𝒱 ((sccEquivMorseSets 𝒱 C).1 : Set X)) := by
  rcases invPart_scc_dichotomy 𝒱 C with ⟨-, -, hemp⟩ | heqK
  · rw [hemp]; exact isIsolatedInvariantSet_empty 𝒱
  · let K : Set X := ((sccEquivMorseSets 𝒱 C).1 : Set X)
    refine ⟨isInvariantSet_invPart 𝒱 K, posetClosure K, ?_⟩; rw [heqK]
    refine ⟨isClosed_upperSet_iff.mpr (isLowerSet_posetClosure K), subset_posetClosure K,
      fun γ _ a b ha hb hγa hγb t ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Finset.mem_coe, mem_sccEquivMorseSets_iff]
      exact le_antisymm
        ((mem_sccEquivMorseSets_iff (C := C)).mp hγb ▸
          toSCC_mono_of_solution γ (hb.2 t.2) t.2 hb.1)
        ((mem_sccEquivMorseSets_iff (C := C)).mp hγa ▸
          toSCC_mono_of_solution γ (ha.2 t.2) ha.1 t.2)
    · obtain ⟨x, hx, hy⟩ := mem_multivectorSetImage_iff.mp hy
      exact posetClosure_mono (isMultivectorCompatible_scc 𝒱 C x hx) hy

private theorem invPart_scc_eq_of_bdd (𝒱 : MultivectorField X) (φ : ℤ → X)
    (hleft : IsLeftEssential 𝒱 φ) (hright : IsRightEssential 𝒱 φ)
    {C : (mGraph 𝒱).SCC} {T : ℤ}
    (h1 : (∀ t ≤ T, (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ t)) = C) ∨
      (∀ t ≥ T, (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ t)) = C)) :
    invPart 𝒱 ((sccEquivMorseSets 𝒱 C).1 : Set X) = ((sccEquivMorseSets 𝒱 C).1 : Set X) := by
  rcases invPart_scc_dichotomy 𝒱 C with ⟨hcard1, hreg, -⟩ | heq
  · have hT : (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ T)) = C := by
      rcases h1 with h | h; · exact h T le_rfl
      · exact h T le_rfl
    have hmv := singleton_scc_mv_eq 𝒱 hcard1 hT
    rcases h1 with h | h
    · refine (hleft (φ T) ⟨T, rfl⟩ (hmv.symm ▸ hreg) ⟨T, fun t ht ↦ ?_⟩).elim
      by_contra hlt; push Not at hlt
      exact ht (Finset.mem_coe.mp
        (hmv.symm ▸ (mem_sccEquivMorseSets_iff (C := C)).mpr (h t hlt.le)))
    · refine (hright (φ T) ⟨T, rfl⟩ (hmv.symm ▸ hreg) ⟨T, fun t ht ↦ ?_⟩).elim
      by_contra hgt; push Not at hgt
      exact ht (Finset.mem_coe.mp
        (hmv.symm ▸ (mem_sccEquivMorseSets_iff (C := C)).mpr (h t hgt.le)))
  · exact heq

/-- **Lipiński--Mrozek bridge theorem**: indexing the invariant parts $M_C := \mathrm{Inv}(K_C)$
of the strongly connected components of `mGraph 𝒱` by the dual reachability poset
`((mGraph 𝒱).SCC)ᵒᵈ` yields a dynamical Morse decomposition of $\mathrm{Inv}(X)$. -/
theorem isDynamicalMorseDecomposition_sccDual (𝒱 : MultivectorField X) :
    IsDynamicalMorseDecomposition 𝒱 (invPart 𝒱 univ)
      (fun C : ((mGraph 𝒱).SCC)ᵒᵈ ↦
        invPart 𝒱 ((sccEquivMorseSets 𝒱 (ofDual C)).1 : Set X)) := by
  refine ⟨inferInstance, isMultivectorCompatible_invPart 𝒱 (isMultivectorCompatible_univ 𝒱),
    isInvariantSet_invPart 𝒱 univ,
    fun C ↦ ⟨invPart_mono 𝒱 (subset_univ _), isIsolatedInvariantSet_invPart_scc 𝒱 (ofDual C)⟩,
    fun C₁ C₂ hne ↦ Set.disjoint_of_subset (invPart_subset 𝒱 _) (invPart_subset 𝒱 _)
      (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| ofDual.injective <|
        ((mem_sccEquivMorseSets_iff (C := ofDual C₁)).mp hx₁).symm.trans
          ((mem_sccEquivMorseSets_iff (C := ofDual C₂)).mp hx₂)),
    fun φ hφ ↦ ?_⟩
  obtain ⟨⟨⟨_, hφstep⟩, hleft, hright⟩, -⟩ := hφ
  let c : ℤ → (mGraph 𝒱).SCC := fun t ↦ (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 (φ t))
  have hc_mono : Monotone c := fun i j hij ↦ by
    induction j, hij using Int.leInduction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (toSCC_mono_of_step (hφstep k))
  obtain ⟨_, ⟨Tminus, rfl⟩, hmin⟩ := (toFinite (range c)).exists_minimal ⟨c 0, 0, rfl⟩
  obtain ⟨_, ⟨Tplus, rfl⟩, hmax⟩ := (toFinite (range c)).exists_maximal ⟨c 0, 0, rfl⟩
  have hc_le : ∀ t ≤ Tminus, c t = c Tminus := fun t ht ↦
    le_antisymm (hc_mono ht) (hmin ⟨t, rfl⟩ (hc_mono ht))
  have hc_ge : ∀ t ≥ Tplus, c t = c Tplus := fun t ht ↦
    le_antisymm (hmax ⟨t, rfl⟩ (hc_mono ht)) (hc_mono ht)
  have hMα := invPart_scc_eq_of_bdd 𝒱 φ hleft hright (Or.inl hc_le)
  have hMω := invPart_scc_eq_of_bdd 𝒱 φ hleft hright (Or.inr hc_ge)
  rcases ((hc_le _ (min_le_left _ Tplus)).symm.trans_le ((hc_mono min_le_max).trans_eq
      (hc_ge _ (le_max_right Tminus _)))).eq_or_lt with heq | hlt
  · refine Or.inl ⟨toDual (c Tminus), ?_⟩
    dsimp only [ofDual_toDual]; rw [hMα]; rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, mem_sccEquivMorseSets_iff]
    exact le_antisymm
      ((hc_mono (le_max_left t Tplus)).trans_eq
        ((hc_ge _ (le_max_right _ _)).trans heq.symm))
      ((hc_le _ (min_le_right t Tminus)).symm.trans_le (hc_mono (min_le_left _ _)))
  · refine Or.inr ⟨toDual (c Tplus), toDual (c Tminus), hlt, ?_, ?_⟩
    · dsimp only [ofDual_toDual]; rw [hMα, alphaLimit_def]
      refine multivectorHull_minimal 𝒱 (fun x hx ↦ ?_)
        (isLocallyClosed_of_mem_morsePartition 𝒱 (sccEquivMorseSets 𝒱 (c Tminus)).2)
        (isMultivectorCompatible_scc 𝒱 (c Tminus))
      obtain ⟨s, hs, rfl⟩ := Set.mem_iInter₂.mp hx (min Tminus (-1))
        (lt_of_le_of_lt (min_le_right _ _) (by omega))
      exact (mem_sccEquivMorseSets_iff (C := c Tminus)).mpr
        (hc_le s (hs.trans (min_le_left _ _)))
    · dsimp only [ofDual_toDual]; rw [hMω, omegaLimit_def]
      refine multivectorHull_minimal 𝒱 (fun x hx ↦ ?_)
        (isLocallyClosed_of_mem_morsePartition 𝒱 (sccEquivMorseSets 𝒱 (c Tplus)).2)
        (isMultivectorCompatible_scc 𝒱 (c Tplus))
      obtain ⟨s, hs, rfl⟩ := Set.mem_iInter₂.mp hx (max Tplus 1)
        (lt_of_lt_of_le (by omega) (le_max_right _ _))
      exact (mem_sccEquivMorseSets_iff (C := c Tplus)).mpr
        (hc_ge s ((le_max_left _ _).trans hs))

end FinitePosetDynamics

end CombinatorialDynamicsAndBridge

end Papers.arxiv_2603_00677
