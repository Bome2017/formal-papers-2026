module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import PaperLib.Dynamics.LinearDynamics.Cyclicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Super Convex-Cyclic Operators and the Super Convex-Cyclicity Criterion

This module formalizes Section 1 and Section 2 of Cui Wang and Ze-Hua Zhou,
*Convex-cyclic and super convex-cyclic weighted shifts* (`arXiv:2610.26978`).

We establish the foundational theory of convex-transitive operators, the Convex-Cyclicity
Criterion, super convex-cyclic operators, the implication hierarchy connecting hypercyclicity,
supercyclicity, convex-cyclicity, super convex-cyclicity, and cyclicity, invariant dense subsets of
super convex-cyclic vectors under empty dual point spectrum, the Baire-category transitivity
characterization of super convex-cyclicity, and the Super Convex-Cyclicity Criterion.

## Main declarations

* `Papers.arxiv_2610_26978.ConvexCyclicityCriterion`: Rezaei's Convex-Cyclicity Criterion for a
  continuous linear operator `T : X →L[𝕜] X`.
* `Papers.arxiv_2610_26978.isConvexCyclic_of_convexCyclicityCriterion`: every operator on a
  second-countable Baire topological module satisfying the Convex-Cyclicity Criterion is
  convex-cyclic.
* `Papers.arxiv_2610_26978.scaledConvexOrbit`: the scaled convex orbit
  `{c • evalRealPoly P T x | c : 𝕜, IsConvexPolynomial P}` of `x` under `T`.
* `Papers.arxiv_2610_26978.IsSuperConvexCyclicVector`: a vector whose scaled convex orbit is
  dense in `X`.
* `Papers.arxiv_2610_26978.IsSuperConvexCyclic`: an operator admitting a super convex-cyclic
  vector.
* `Papers.arxiv_2610_26978.IsInvariantSubset`: invariance `T '' Y ⊆ Y` of a subset `Y ⊆ X`.
* `Papers.arxiv_2610_26978.HasEmptyDualPointSpectrum`: emptiness of the dual point spectrum
  `σ_p(T*) = ∅`, formulated as injectivity of `μ I - T*` on `StrongDual 𝕜 X` for all `μ : 𝕜`.
* `Papers.arxiv_2610_26978.isSuperConvexCyclicVector_smul_evalRealPoly` and
  `Papers.arxiv_2610_26978.exists_invariant_dense_submodule_superConvexCyclicVectors`: if
  `T : X →L[ℂ] X` is super convex-cyclic and `σ_p(T*) = ∅`, then `T` admits a `T`-invariant dense
  `ℂ`-linear subspace whose every nonzero vector is super convex-cyclic.
* `Papers.arxiv_2610_26978.IsSuperConvexTransitive`: topologically transitive action of scaled
  convex polynomials `c • evalRealPoly P T` on pairs of nonempty open sets.
* `Papers.arxiv_2610_26978.isSuperConvexCyclic_of_isSuperConvexTransitive` and
  `Papers.arxiv_2610_26978.isSuperConvexTransitive_of_isSuperConvexCyclic`: the transitivity
  characterization of super convex-cyclicity.
* `Papers.arxiv_2610_26978.SuperConvexCyclicityCriterion` and
  `Papers.arxiv_2610_26978.isSuperConvexCyclic_of_superConvexCyclicityCriterion`: the Super
  Convex-Cyclicity Criterion and proof that it implies super convex-cyclicity.

## Source correspondence

* `superconvex-cyclic_WZ_.tex`, lines 71–74 (Convex-Transitive).
* `superconvex-cyclic_WZ_.tex`, lines 75–86 (Convex-Cyclicity
  Criterion).
* `superconvex-cyclic_WZ_.tex`, lines 98–108 (Super convex-cyclic
  operators and cyclicity hierarchy).
* `superconvex-cyclic_WZ_.tex`, lines 149–159 ($T$-invariance and
  invariant dense set of super convex-cyclic vectors).
* `superconvex-cyclic_WZ_.tex`, lines 160–176 (Baire-category open
  transitivity characterization of super convex-cyclicity).
* `superconvex-cyclic_WZ_.tex`, lines 178–199 (Super
  Convex-Cyclicity Criterion).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26978

open Filter Topology Dynamics ContinuousLinearMap
open scoped Polynomial

section ConvexTransitivityAndCriterion

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- **Rezaei's Convex-Cyclicity Criterion**: a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ satisfies the Convex-Cyclicity Criterion if there exist dense subsets
$Y, Z \subseteq X$, a sequence of convex polynomials $(P_k)_{k \in \mathbb{N}}$, and a sequence of
maps $S_k : X \to X$ such that $P_k(T) y \to 0$ for all $y \in Y$, $S_k z \to 0$ for all
$z \in Z$, and $P_k(T)(S_k z) \to z$ for all $z \in Z$ as $k \to \infty$. -/
def ConvexCyclicityCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
    ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
      ∃ S : ℕ → X → X,
        (∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0)) ∧
        (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0)) ∧
        (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z))

/-- Definitional equality for `ConvexCyclicityCriterion`. -/
lemma convexCyclicityCriterion_def (T : X →L[𝕜] X) :
    ConvexCyclicityCriterion T =
      (∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
        ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
          ∃ S : ℕ → X → X,
            (∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z))) := by
  rfl

/-- Equivalence characterizing `ConvexCyclicityCriterion`. -/
@[simp, grind =]
lemma convexCyclicityCriterion_iff {T : X →L[𝕜] X} :
    ConvexCyclicityCriterion T ↔
      ∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
        ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
          ∃ S : ℕ → X → X,
            (∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z)) := by
  rfl

/-- Every operator satisfying `ConvexCyclicityCriterion` is convex-transitive. -/
theorem isConvexTransitive_of_convexCyclicityCriterion {T : X →L[𝕜] X}
    (hT : ConvexCyclicityCriterion T) :
    IsConvexTransitive T := by
  rcases hT with ⟨Y, Z, hY, hZ, P, hP, S, hTy, hSz, hTS⟩
  exact isConvexTransitive_of_dense_tendsto_zero hY hZ hP hTy hSz hTS

/-- **Rezaei's Convex-Cyclicity Criterion**: on a second-countable Baire topological
$\mathbb{K}$-module $X$, every continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying
`ConvexCyclicityCriterion` is convex-cyclic. -/
theorem isConvexCyclic_of_convexCyclicityCriterion [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : ConvexCyclicityCriterion T) :
    IsConvexCyclic T :=
  (isConvexTransitive_of_convexCyclicityCriterion hT).isConvexCyclic

end ConvexTransitivityAndCriterion

section SuperConvexCyclicityDefs

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- The scaled convex orbit $\{\lambda P(T) x : P \in \mathbb{R}[X]\text{ is a convex polynomial},
\lambda \in \mathbb{K}\}$ of a vector $x \in X$ under a continuous linear operator
$T : X \to_L[\mathbb{K}] X$. -/
def scaledConvexOrbit (T : X →L[𝕜] X) (x : X) : Set X :=
  {y : X | ∃ (c : 𝕜) (P : ℝ[X]), IsConvexPolynomial P ∧ y = c • evalRealPoly P T x}

/-- Definitional equality for `scaledConvexOrbit`. -/
lemma scaledConvexOrbit_def (T : X →L[𝕜] X) (x : X) :
    scaledConvexOrbit T x =
      {y : X | ∃ (c : 𝕜) (P : ℝ[X]), IsConvexPolynomial P ∧ y = c • evalRealPoly P T x} := by
  rfl

/-- Membership characterization for `scaledConvexOrbit`. -/
@[simp, grind =]
lemma mem_scaledConvexOrbit_iff {T : X →L[𝕜] X} {x y : X} :
    y ∈ scaledConvexOrbit T x ↔
      ∃ (c : 𝕜) (P : ℝ[X]), IsConvexPolynomial P ∧ y = c • evalRealPoly P T x := by
  rfl

/-- The zero vector belongs to `scaledConvexOrbit T x`. -/
lemma zero_mem_scaledConvexOrbit (T : X →L[𝕜] X) (x : X) :
    (0 : X) ∈ scaledConvexOrbit T x :=
  ⟨0, 1, isConvexPolynomial_one, by simp⟩

/-- The vector $x$ itself belongs to `scaledConvexOrbit T x`. -/
lemma self_mem_scaledConvexOrbit (T : X →L[𝕜] X) (x : X) :
    x ∈ scaledConvexOrbit T x :=
  ⟨1, 1, isConvexPolynomial_one, by simp⟩

/-- Every scalar multiple of an orbit point $c \cdot T^n x$ belongs to `scaledConvexOrbit T x`. -/
lemma smul_pow_mem_scaledConvexOrbit (T : X →L[𝕜] X) (x : X) (c : 𝕜) (n : ℕ) :
    c • (T ^ n) x ∈ scaledConvexOrbit T x :=
  ⟨c, Polynomial.X ^ n, isConvexPolynomial_X_pow n, by simp⟩

/-- The convex orbit `convexOrbit T x` is contained in `scaledConvexOrbit T x`. -/
lemma convexOrbit_subset_scaledConvexOrbit (T : X →L[𝕜] X) (x : X) :
    convexOrbit T x ⊆ scaledConvexOrbit T x := by
  rintro y ⟨P, hP, rfl⟩
  exact ⟨1, P, hP, (one_smul 𝕜 _).symm⟩

/-- `scaledConvexOrbit T x` is closed under scalar multiplication by $\mathbb{K}$. -/
lemma smul_mem_scaledConvexOrbit {T : X →L[𝕜] X} {x y : X} (c : 𝕜)
    (hy : y ∈ scaledConvexOrbit T x) :
    c • y ∈ scaledConvexOrbit T x := by
  rcases hy with ⟨d, P, hP, rfl⟩
  exact ⟨c * d, P, hP, by rw [mul_smul]⟩

/-- A vector $x \in X$ is a super convex-cyclic vector for $T : X \to_L[\mathbb{K}] X$ if its
scaled convex orbit `scaledConvexOrbit T x` is dense in $X$. -/
def IsSuperConvexCyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  Dense (scaledConvexOrbit T x)

/-- Definitional equality for `IsSuperConvexCyclicVector`. -/
lemma isSuperConvexCyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsSuperConvexCyclicVector T x = Dense (scaledConvexOrbit T x) := by
  rfl

/-- Equivalence characterizing `IsSuperConvexCyclicVector`. -/
@[simp, grind =]
lemma isSuperConvexCyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsSuperConvexCyclicVector T x ↔ Dense (scaledConvexOrbit T x) := by
  rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is super convex-cyclic if it admits at
least one super convex-cyclic vector in $X$. -/
def IsSuperConvexCyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsSuperConvexCyclicVector T x

/-- Definitional equality for `IsSuperConvexCyclic`. -/
lemma isSuperConvexCyclic_def (T : X →L[𝕜] X) :
    IsSuperConvexCyclic T = (∃ x : X, IsSuperConvexCyclicVector T x) := by
  rfl

/-- Equivalence characterizing `IsSuperConvexCyclic`. -/
@[simp, grind =]
lemma isSuperConvexCyclic_iff {T : X →L[𝕜] X} :
    IsSuperConvexCyclic T ↔ ∃ x : X, IsSuperConvexCyclicVector T x := by
  rfl

/-- Every supercyclic vector for $T$ is a super convex-cyclic vector for $T$. -/
theorem isSuperConvexCyclicVector_of_isSupercyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsSupercyclicVector T x) :
    IsSuperConvexCyclicVector T x := by
  rw [isSuperConvexCyclicVector_iff]
  refine (isSupercyclicVector_iff.mp hx).mono ?_
  rintro y ⟨c, n, rfl⟩
  exact smul_pow_mem_scaledConvexOrbit T x c n

/-- **Hierarchy implication ($\text{supercyclic} \Rightarrow \text{super convex-cyclic}$)**: every
supercyclic continuous linear operator is super convex-cyclic. -/
theorem isSuperConvexCyclic_of_isSupercyclic {T : X →L[𝕜] X} (hT : IsSupercyclic T) :
    IsSuperConvexCyclic T :=
  let ⟨x, hx⟩ := isSupercyclic_iff.mp hT
  ⟨x, isSuperConvexCyclicVector_of_isSupercyclicVector hx⟩

/-- Every convex-cyclic vector for $T$ is a super convex-cyclic vector for $T$. -/
theorem isSuperConvexCyclicVector_of_isConvexCyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsConvexCyclicVector T x) :
    IsSuperConvexCyclicVector T x :=
  (isConvexCyclicVector_iff.mp hx).mono (convexOrbit_subset_scaledConvexOrbit T x)

/-- **Hierarchy implication ($\text{convex-cyclic} \Rightarrow \text{super convex-cyclic}$)**: every
convex-cyclic continuous linear operator is super convex-cyclic. -/
theorem isSuperConvexCyclic_of_isConvexCyclic {T : X →L[𝕜] X} (hT : IsConvexCyclic T) :
    IsSuperConvexCyclic T :=
  let ⟨x, hx⟩ := isConvexCyclic_iff.mp hT
  ⟨x, isSuperConvexCyclicVector_of_isConvexCyclicVector hx⟩

/-- Every hypercyclic vector for $T$ is a super convex-cyclic vector for $T$. -/
theorem isSuperConvexCyclicVector_of_isHypercyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) :
    IsSuperConvexCyclicVector T x :=
  isSuperConvexCyclicVector_of_isConvexCyclicVector hx.isConvexCyclicVector

/-- **Hierarchy implication ($\text{hypercyclic} \Rightarrow \text{super convex-cyclic}$)**: every
hypercyclic continuous linear operator is super convex-cyclic. -/
theorem isSuperConvexCyclic_of_isHypercyclic {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsSuperConvexCyclic T :=
  isSuperConvexCyclic_of_isConvexCyclic hT.isConvexCyclic

/-- Every super convex-cyclic vector for $T$ is a cyclic vector for $T$. -/
theorem isCyclicVector_of_isSuperConvexCyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsSuperConvexCyclicVector T x) :
    IsCyclicVector T x := by
  rw [isCyclicVector_iff]
  refine (isSuperConvexCyclicVector_iff.mp hx).mono ?_
  rintro y ⟨c, P, _, rfl⟩
  rw [evalRealPoly_apply_eq_sum]
  refine Submodule.smul_mem _ c (Submodule.sum_mem _ fun i _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every super convex-cyclic continuous linear operator is cyclic. -/
theorem isCyclic_of_isSuperConvexCyclic {T : X →L[𝕜] X} (hT : IsSuperConvexCyclic T) :
    IsCyclic T :=
  let ⟨x, hx⟩ := isSuperConvexCyclic_iff.mp hT
  ⟨x, isCyclicVector_of_isSuperConvexCyclicVector hx⟩

end SuperConvexCyclicityDefs

section InvarianceAndDualPointSpectrum

/-- A subset $Y \subseteq X$ is $T$-invariant (invariant under $T : X \to X$) if
$T(Y) \subseteq Y$. -/
def IsInvariantSubset {X : Type*} (T : X → X) (Y : Set X) : Prop :=
  T '' Y ⊆ Y

/-- Definitional equality for `IsInvariantSubset`. -/
lemma isInvariantSubset_def {X : Type*} (T : X → X) (Y : Set X) :
    IsInvariantSubset T Y = (T '' Y ⊆ Y) := by
  rfl

/-- Equivalence characterizing `IsInvariantSubset`. -/
@[simp, grind =]
lemma isInvariantSubset_iff {X : Type*} {T : X → X} {Y : Set X} :
    IsInvariantSubset T Y ↔ T '' Y ⊆ Y := by
  rfl

/-- Elementwise characterization of `IsInvariantSubset`. -/
lemma isInvariantSubset_iff_forall {X : Type*} {T : X → X} {Y : Set X} :
    IsInvariantSubset T Y ↔ ∀ y ∈ Y, T y ∈ Y :=
  Set.image_subset_iff

/-- For any continuous linear operator $T : X \to_L[\mathbb{K}] X$ and vector $x \in X$, the scaled
convex orbit `scaledConvexOrbit T x` is $T$-invariant. -/
theorem isInvariantSubset_scaledConvexOrbit {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    IsInvariantSubset (⇑T) (scaledConvexOrbit T x) := by
  rw [isInvariantSubset_iff_forall]
  rintro _ ⟨c, P, hP, rfl⟩
  refine ⟨c, Polynomial.X * P, isConvexPolynomial_X.mul hP, ?_⟩
  rw [map_smul, evalRealPoly_mul, evalRealPoly_X, mul_apply_eq_comp]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a seminormed space has empty dual
point spectrum ($\sigma_p(T^*) = \emptyset$) if $\mu I - T^*$ is injective on `StrongDual 𝕜 X` for
every scalar $\mu \in \mathbb{K}$. -/
def HasEmptyDualPointSpectrum {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) : Prop :=
  ∀ μ : 𝕜, Function.Injective
    (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X))

/-- Definitional equality for `HasEmptyDualPointSpectrum`. -/
lemma hasEmptyDualPointSpectrum_def {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) :
    HasEmptyDualPointSpectrum T =
      (∀ μ : 𝕜, Function.Injective
        (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X))) := by
  rfl

/-- Equivalence characterizing `HasEmptyDualPointSpectrum`. -/
@[simp, grind =]
lemma hasEmptyDualPointSpectrum_iff {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} :
    HasEmptyDualPointSpectrum T ↔
      ∀ μ : 𝕜, Function.Injective
        (μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) -
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)) := by
  rfl

/-- **Converse of convex-transitivity under empty dual point spectrum**: if
$T : X \to_L[\mathbb{C}] X$ is convex-cyclic and $\sigma_p(T^*) = \emptyset$, then $T$ is
convex-transitive. -/
theorem isConvexTransitive_of_isConvexCyclic_of_hasEmptyDualPointSpectrum {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsConvexCyclic T) (hspec : HasEmptyDualPointSpectrum T) :
    IsConvexTransitive T := by
  rw [isConvexTransitive_iff]
  intro U V hU hUne hV hVne
  have hdense := hT.dense_convexCyclicVectors_of_empty_dual_pointSpectrum hspec
  obtain ⟨x, hxU, hx⟩ := hdense.inter_open_nonempty U hU hUne
  obtain ⟨_, hyV, P, hP, rfl⟩ := (isConvexCyclicVector_iff.mp hx).inter_open_nonempty V hV hVne
  exact ⟨P, hP, evalRealPoly P T x, ⟨x, hxU, rfl⟩, hyV⟩

/-- If $x \in X$ is a super convex-cyclic vector for $T : X \to_L[\mathbb{K}] X$ and $c \neq 0$,
then $c \cdot x$ is also a super convex-cyclic vector for $T$. -/
theorem IsSuperConvexCyclicVector.smul {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X} (hx : IsSuperConvexCyclicVector T x)
    {c : 𝕜} (hc : c ≠ 0) :
    IsSuperConvexCyclicVector T (c • x) := by
  rw [isSuperConvexCyclicVector_iff]
  have heq : scaledConvexOrbit T (c • x) = scaledConvexOrbit T x := by
    ext y
    simp only [mem_scaledConvexOrbit_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, P, hP, rfl⟩
      exact ⟨d * c, P, hP, by rw [map_smul, smul_smul]⟩
    · rintro ⟨d, P, hP, rfl⟩
      refine ⟨d * c⁻¹, P, hP, ?_⟩
      rw [map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [heq]
  exact isSuperConvexCyclicVector_iff.mp hx

/-- **Invariance of super convex-cyclic vectors under convex polynomials**: if $x \in X$ is a
super convex-cyclic vector for $T : X \to_L[\mathbb{C}] X$ and $\sigma_p(T^*) = \emptyset$, then
for every convex polynomial $Q \in \mathbb{R}[X]$ and every nonzero scalar $\lambda \in \mathbb{C}$,
$\lambda Q(T) x$ is a super convex-cyclic vector for $T$. -/
theorem isSuperConvexCyclicVector_smul_evalRealPoly {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {x : X} (hx : IsSuperConvexCyclicVector T x)
    (hspec : HasEmptyDualPointSpectrum T) {Q : ℝ[X]} (hQ : IsConvexPolynomial Q)
    {c : ℂ} (hc : c ≠ 0) :
    IsSuperConvexCyclicVector T (c • evalRealPoly Q T x) := by
  refine IsSuperConvexCyclicVector.smul ?_ hc
  rw [isSuperConvexCyclicVector_iff]
  have hQ_map : Q.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    apply hQ.ne_zero
    ext i
    have hi := congr_arg (fun p : ℂ[X] ↦ p.coeff i) h0
    simpa using hi
  have hQ_dense : DenseRange (evalRealPoly Q T) := by
    rw [evalRealPoly_eq_aeval]
    exact denseRange_aeval_of_empty_dual_pointSpectrum hspec hQ_map
  have himg_sub :
      (evalRealPoly Q T) '' scaledConvexOrbit T x ⊆
        scaledConvexOrbit T (evalRealPoly Q T x) := by
    rintro z ⟨w, ⟨d, P, hP, rfl⟩, rfl⟩
    refine ⟨d, P, hP, ?_⟩
    rw [map_smul, ← mul_apply_eq_comp, ← evalRealPoly_mul, mul_comm, evalRealPoly_mul,
      mul_apply_eq_comp]
  exact (hQ_dense.dense_image (evalRealPoly Q T).continuous
    (isSuperConvexCyclicVector_iff.mp hx)).mono himg_sub

/-- **Dense invariant family of super convex-cyclic vectors**: if $T : X \to_L[\mathbb{C}] X$ is
super convex-cyclic and $\sigma_p(T^*) = \emptyset$, then for any super convex-cyclic vector $x$,
the scaled convex orbit $E = \{\lambda P(T) x : P\text{ is a convex polynomial},
\lambda \in \mathbb{C}\}$ is $T$-invariant, dense in $X$, closed under scalar multiplication, and
every vector $\lambda P(T) x \in E$ with $\lambda \neq 0$ is a super convex-cyclic vector for $T$;
in particular, the set of super convex-cyclic vectors of $T$ is $T$-invariant and dense in $X$. -/
theorem dense_superConvexCyclicVectors_of_hasEmptyDualPointSpectrum {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsSuperConvexCyclic T) (hspec : HasEmptyDualPointSpectrum T) :
    IsInvariantSubset (⇑T) {y : X | IsSuperConvexCyclicVector T y} ∧
      Dense {y : X | IsSuperConvexCyclicVector T y} := by
  refine ⟨?_, ?_⟩
  · rw [isInvariantSubset_iff_forall]
    intro y hy
    simpa [evalRealPoly_X, one_smul] using
      isSuperConvexCyclicVector_smul_evalRealPoly hy hspec isConvexPolynomial_X one_ne_zero
  · obtain ⟨x, hx⟩ := isSuperConvexCyclic_iff.mp hT
    intro z
    refine closure_minimal ?_ isClosed_closure ((isSuperConvexCyclicVector_iff.mp hx) z)
    rintro y ⟨c, P, hP, rfl⟩
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul]
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹)) atTop (nhds (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero, Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp h1
      have hlim :
          Tendsto (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹) • x) atTop (nhds (0 : X)) := by
        simpa only [zero_smul] using h2.smul_const x
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      have hne : Complex.ofReal (((n : ℝ) + 1)⁻¹) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact inv_ne_zero (by positivity)
      change IsSuperConvexCyclicVector T (Complex.ofReal (((n : ℝ) + 1)⁻¹) • x)
      simpa only [evalRealPoly_one, one_apply_eq_self] using
        isSuperConvexCyclicVector_smul_evalRealPoly hx hspec isConvexPolynomial_one hne
    · exact subset_closure
        (show IsSuperConvexCyclicVector T (c • evalRealPoly P T x) from
          isSuperConvexCyclicVector_smul_evalRealPoly hx hspec hP hc)

/-- **Invariance of super convex-cyclic vectors under arbitrary nonzero complex polynomials**:
if $x \in X$ is a super convex-cyclic vector for $T : X \to_L[\mathbb{C}] X$ and
$\sigma_p(T^*) = \emptyset$, then for every nonzero polynomial $q \in \mathbb{C}[X]$,
$q(T) x$ is a super convex-cyclic vector for $T$. -/
theorem isSuperConvexCyclicVector_aeval_of_ne_zero {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {x : X} (hx : IsSuperConvexCyclicVector T x)
    (hspec : HasEmptyDualPointSpectrum T) {q : ℂ[X]} (hq : q ≠ 0) :
    IsSuperConvexCyclicVector T (Polynomial.aeval T q x) := by
  rw [isSuperConvexCyclicVector_iff]
  have hq_dense : DenseRange (Polynomial.aeval T q) :=
    denseRange_aeval_of_empty_dual_pointSpectrum hspec hq
  have himg_sub :
      (Polynomial.aeval T q) '' scaledConvexOrbit T x ⊆
        scaledConvexOrbit T (Polynomial.aeval T q x) := by
    rintro z ⟨w, ⟨d, P, hP, rfl⟩, rfl⟩
    refine ⟨d, P, hP, ?_⟩
    rw [map_smul, evalRealPoly_eq_aeval, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
      mul_apply_eq_comp]
  exact (hq_dense.dense_image (Polynomial.aeval T q).continuous
    (isSuperConvexCyclicVector_iff.mp hx)).mono himg_sub

/-- **Lemma 2.2 (Dense $T$-invariant subspace of super convex-cyclic vectors)**: if
$T : X \to_L[\mathbb{C}] X$ is super convex-cyclic and $\sigma_p(T^*) = \emptyset$, then $T$
admits a $T$-invariant dense $\mathbb{C}$-linear subspace $M \le X$ whose every nonzero vector is
a super convex-cyclic vector for $T$. -/
theorem exists_invariant_dense_submodule_superConvexCyclicVectors {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsSuperConvexCyclic T) (hspec : HasEmptyDualPointSpectrum T) :
    ∃ M : Submodule ℂ X,
      IsInvariantSubset (⇑T) (M : Set X) ∧
      Dense (M : Set X) ∧
      ∀ y ∈ M, y ≠ 0 → IsSuperConvexCyclicVector T y := by
  obtain ⟨x, hx⟩ := isSuperConvexCyclic_iff.mp hT
  let evalAt : ℂ[X] →ₗ[ℂ] X :=
    { toFun := fun q ↦ Polynomial.aeval T q x
      map_add' := fun p q ↦ by rw [map_add, add_apply]
      map_smul' := fun c p ↦ by rw [map_smul, smul_apply, RingHom.id_apply] }
  refine ⟨LinearMap.range evalAt, ?_, ?_, ?_⟩
  · rw [isInvariantSubset_iff_forall]
    rintro _ ⟨q, rfl⟩
    refine ⟨Polynomial.X * q, ?_⟩
    change Polynomial.aeval T (Polynomial.X * q) x = T (Polynomial.aeval T q x)
    rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp]
  · refine (isSuperConvexCyclicVector_iff.mp hx).mono ?_
    rintro y ⟨c, P, _, rfl⟩
    refine ⟨Polynomial.C c * P.map (algebraMap ℝ ℂ), ?_⟩
    change Polynomial.aeval T (Polynomial.C c * P.map (algebraMap ℝ ℂ)) x = c • evalRealPoly P T x
    rw [map_mul, Polynomial.aeval_C, evalRealPoly_eq_aeval, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_apply]
  · rintro y ⟨q, rfl⟩ hy
    have hq : q ≠ 0 := by
      intro h0
      apply hy
      change Polynomial.aeval T q x = 0
      rw [h0, map_zero, zero_apply]
    exact isSuperConvexCyclicVector_aeval_of_ne_zero hx hspec hq

end InvarianceAndDualPointSpectrum

section SuperConvexTransitivityAndCriterion

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is super convex-transitive if for
every pair of nonempty open subsets $U, V \subseteq X$, there exist a convex polynomial
$P \in \mathbb{R}[X]$ and a scalar $\lambda \in \mathbb{K}$ such that
$(\lambda P(T))(U) \cap V \neq \emptyset$. -/
def IsSuperConvexTransitive (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ (P : ℝ[X]) (c : 𝕜), IsConvexPolynomial P ∧
      (((fun u : X ↦ c • evalRealPoly P T u) '' U) ∩ V).Nonempty

/-- Definitional equality for `IsSuperConvexTransitive`. -/
lemma isSuperConvexTransitive_def (T : X →L[𝕜] X) :
    IsSuperConvexTransitive T =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ (P : ℝ[X]) (c : 𝕜), IsConvexPolynomial P ∧
          (((fun u : X ↦ c • evalRealPoly P T u) '' U) ∩ V).Nonempty) := by
  rfl

/-- Equivalence characterizing `IsSuperConvexTransitive`. -/
@[simp, grind =]
lemma isSuperConvexTransitive_iff {T : X →L[𝕜] X} :
    IsSuperConvexTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ (P : ℝ[X]) (c : 𝕜), IsConvexPolynomial P ∧
          (((fun u : X ↦ c • evalRealPoly P T u) '' U) ∩ V).Nonempty := by
  rfl

private lemma superConvexCyclicVectors_eq_iInter_countableBasis [SecondCountableTopology X]
    (T : X →L[𝕜] X) :
    {x : X | IsSuperConvexCyclicVector T x} =
      ⋂ b : {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty},
        ⋃ (P : {P : ℝ[X] // IsConvexPolynomial P}) (c : 𝕜),
          (fun x : X ↦ c • evalRealPoly P.1 T x) ⁻¹' b.1 := by
  ext x
  rw [Set.mem_ofPred_eq, isSuperConvexCyclicVector_iff,
    (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
  refine ⟨fun hx ⟨U, hU, hUne⟩ ↦ ?_, fun hx U hU hUne ↦ ?_⟩
  · obtain ⟨_, huU, c, P, hP, rfl⟩ := hx U hU hUne
    exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, Set.mem_iUnion.mpr ⟨c, huU⟩⟩
  · obtain ⟨⟨P, hP⟩, hmem⟩ := Set.mem_iUnion.mp (hx ⟨U, hU, hUne⟩)
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hmem
    exact ⟨c • evalRealPoly P T x, hc, c, P, hP, rfl⟩

/-- On a second-countable topological $\mathbb{K}$-module $X$, the set of super convex-cyclic
vectors of $T : X \to_L[\mathbb{K}] X$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_superConvexCyclicVectors [SecondCountableTopology X] (T : X →L[𝕜] X) :
    IsGδ {x : X | IsSuperConvexCyclicVector T x} := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [superConvexCyclicVectors_eq_iInter_countableBasis T]
  refine IsGδ.iInter_of_isOpen fun b ↦ isOpen_iUnion fun P ↦ isOpen_iUnion fun c ↦ ?_
  exact ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).preimage
    ((continuous_const_smul c).comp (evalRealPoly P.1 T).continuous)

/-- On a second-countable topological $\mathbb{K}$-module $X$, if $T : X \to_L[\mathbb{K}] X$ is
super convex-transitive, then the set of super convex-cyclic vectors of $T$ is residual in $X$. -/
theorem IsSuperConvexTransitive.residual_superConvexCyclicVectors [SecondCountableTopology X]
    {T : X →L[𝕜] X} (hT : IsSuperConvexTransitive T) :
    {x : X | IsSuperConvexCyclicVector T x} ∈ residual X := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [superConvexCyclicVectors_eq_iInter_countableBasis T]
  refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
    (isOpen_iUnion fun P ↦ isOpen_iUnion fun c ↦
      ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).preimage
        ((continuous_const_smul c).comp (evalRealPoly P.1 T).continuous))
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun V hV hVne ↦ ?_)
  obtain ⟨P, c, hP, _, ⟨y, hyV, rfl⟩, hyU⟩ := isSuperConvexTransitive_iff.mp hT V b.1
    ((TopologicalSpace.isBasis_countableBasis X).isOpen hV) hVne
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1) b.2.2
  exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨⟨P, hP⟩, Set.mem_iUnion.mpr ⟨c, hyU⟩⟩⟩

/-- On a second-countable Baire topological $\mathbb{K}$-module $X$, if $T$ is super
convex-transitive, then its set of super convex-cyclic vectors is dense in $X$. -/
theorem IsSuperConvexTransitive.dense_superConvexCyclicVectors [SecondCountableTopology X]
    [BaireSpace X] {T : X →L[𝕜] X} (hT : IsSuperConvexTransitive T) :
    Dense {x : X | IsSuperConvexCyclicVector T x} :=
  dense_of_mem_residual hT.residual_superConvexCyclicVectors

/-- **Sufficiency in the transitivity characterization of super convex-cyclicity**: on a
second-countable Baire space $X$, if for all nonempty open subsets $U, V \subseteq X$ there exist
a convex polynomial $P$ and $\lambda \in \mathbb{K}$ such that $(\lambda P(T))(U) \cap V \neq
\emptyset$, then $T$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_of_isSuperConvexTransitive [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : IsSuperConvexTransitive T) :
    IsSuperConvexCyclic T :=
  have : Nonempty X := ⟨0⟩
  hT.dense_superConvexCyclicVectors.nonempty

end SuperConvexTransitivityAndCriterion

/-- **Necessity in the transitivity characterization of super convex-cyclicity**: if
$T : X \to_L[\mathbb{C}] X$ is super convex-cyclic and $\sigma_p(T^*) = \emptyset$, then for all
nonempty open subsets $U, V \subseteq X$ there exist a convex polynomial $P \in \mathbb{R}[X]$ and
$\lambda \in \mathbb{C}$ such that $(\lambda P(T))(U) \cap V \neq \emptyset$. -/
theorem isSuperConvexTransitive_of_isSuperConvexCyclic {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} (hT : IsSuperConvexCyclic T)
    (hspec : HasEmptyDualPointSpectrum T) :
    IsSuperConvexTransitive T := by
  rw [isSuperConvexTransitive_iff]
  intro U V hU hUne hV hVne
  have hdense := (dense_superConvexCyclicVectors_of_hasEmptyDualPointSpectrum hT hspec).2
  obtain ⟨x, hxU, hx⟩ := hdense.inter_open_nonempty U hU hUne
  obtain ⟨_, hyV, c, P, hP, rfl⟩ :=
    (isSuperConvexCyclicVector_iff.mp hx).inter_open_nonempty V hV hVne
  exact ⟨P, c, hP, c • evalRealPoly P T x, ⟨x, hxU, rfl⟩, hyV⟩

section SuperConvexCyclicityCriterionSection

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Super Convex-Cyclicity Criterion**: a continuous linear operator $T : X \to_L[\mathbb{K}] X$
on a normed space satisfies the Super Convex-Cyclicity Criterion if there exist two dense subsets
$Y, Z \subseteq X$, a sequence of convex polynomials $(P_k)_{k \in \mathbb{N}}$, and a sequence of
maps $S_k : X \to X$ such that:
(i) $\|P_k(T) y\| \|S_k z\| \to 0$ for every $y \in Y$ and $z \in Z$;
(ii) $P_k(T)(S_k z) \to z$ for every $z \in Z$. -/
def SuperConvexCyclicityCriterion (T : X →L[𝕜] X) : Prop :=
  ∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
    ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
      ∃ S : ℕ → X → X,
        (∀ y ∈ Y, ∀ z ∈ Z,
          Tendsto (fun k : ℕ ↦ ‖evalRealPoly (P k) T y‖ * ‖S k z‖) atTop (nhds 0)) ∧
        (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z))

/-- Definitional equality for `SuperConvexCyclicityCriterion`. -/
lemma superConvexCyclicityCriterion_def (T : X →L[𝕜] X) :
    SuperConvexCyclicityCriterion T =
      (∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
        ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
          ∃ S : ℕ → X → X,
            (∀ y ∈ Y, ∀ z ∈ Z,
              Tendsto (fun k : ℕ ↦ ‖evalRealPoly (P k) T y‖ * ‖S k z‖) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z))) := by
  rfl

/-- Equivalence characterizing `SuperConvexCyclicityCriterion`. -/
@[simp, grind =]
lemma superConvexCyclicityCriterion_iff {T : X →L[𝕜] X} :
    SuperConvexCyclicityCriterion T ↔
      ∃ Y Z : Set X, Dense Y ∧ Dense Z ∧
        ∃ P : ℕ → ℝ[X], (∀ k : ℕ, IsConvexPolynomial (P k)) ∧
          ∃ S : ℕ → X → X,
            (∀ y ∈ Y, ∀ z ∈ Z,
              Tendsto (fun k : ℕ ↦ ‖evalRealPoly (P k) T y‖ * ‖S k z‖) atTop (nhds 0)) ∧
            (∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z)) := by
  rfl

private noncomputable def balancingScalar (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  if α k = 0 ∧ β k = 0 then 1
  else if α k = 0 then (2 : ℝ) ^ k * β k
  else if β k = 0 then ((2 : ℝ) ^ k)⁻¹ * (α k)⁻¹
  else Real.sqrt (β k) * (Real.sqrt (α k))⁻¹

private lemma balancingScalar_ne_zero {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (k : ℕ) :
    balancingScalar α β k ≠ 0 := by
  dsimp only [balancingScalar]
  split_ifs with h1 h2 h3
  · exact one_ne_zero
  · have hβk : β k ≠ 0 := fun h0 ↦ h1 ⟨h2, h0⟩
    exact mul_ne_zero (pow_ne_zero k two_ne_zero) hβk
  · exact mul_ne_zero (inv_ne_zero (pow_ne_zero k two_ne_zero)) (inv_ne_zero h2)
  · have hα_pos : 0 < α k := lt_of_le_of_ne (hα k) (Ne.symm h2)
    have hβ_pos : 0 < β k := lt_of_le_of_ne (hβ k) (Ne.symm h3)
    exact mul_ne_zero (Real.sqrt_pos.mpr hβ_pos).ne' (inv_ne_zero (Real.sqrt_pos.mpr hα_pos).ne')

private lemma abs_balancingScalar_mul_le {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (k : ℕ) :
    |balancingScalar α β k| * α k ≤ Real.sqrt (α k * β k) + ((2 : ℝ) ^ k)⁻¹ := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (α k * β k) := Real.sqrt_nonneg _
  have hpow_nonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  dsimp only [balancingScalar]
  split_ifs with h1 h2 h3
  · have h0 : |1| * α k = 0 := by rw [h1.1, mul_zero]
    linarith
  · have h0 : |(2 : ℝ) ^ k * β k| * α k = 0 := by rw [h2, mul_zero]
    linarith
  · have hpos : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * (α k)⁻¹ :=
      mul_nonneg hpow_nonneg (inv_nonneg.mpr (hα k))
    rw [abs_of_nonneg hpos, mul_assoc, inv_mul_cancel₀ h2, mul_one]
    linarith
  · have hα_pos : 0 < α k := lt_of_le_of_ne (hα k) (Ne.symm h2)
    have hpos : 0 ≤ Real.sqrt (β k) * (Real.sqrt (α k))⁻¹ :=
      mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hpos]
    have hcalc : Real.sqrt (β k) * (Real.sqrt (α k))⁻¹ * α k = Real.sqrt (α k * β k) := by
      have hsq : α k = Real.sqrt (α k) * Real.sqrt (α k) := (Real.mul_self_sqrt (hα k)).symm
      have hne : Real.sqrt (α k) ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
      calc
        Real.sqrt (β k) * (Real.sqrt (α k))⁻¹ * α k
          = Real.sqrt (β k) * ((Real.sqrt (α k))⁻¹ * (Real.sqrt (α k) * Real.sqrt (α k))) := by
            rw [← hsq, mul_assoc]
        _ = Real.sqrt (β k) * Real.sqrt (α k) := by
            rw [inv_mul_cancel_left₀ hne]
        _ = Real.sqrt (α k * β k) := by
            rw [mul_comm, Real.sqrt_mul (hα k)]
    rw [hcalc]
    linarith

private lemma abs_inv_balancingScalar_mul_le {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (k : ℕ) :
    |(balancingScalar α β k)⁻¹| * β k ≤ Real.sqrt (α k * β k) + ((2 : ℝ) ^ k)⁻¹ := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (α k * β k) := Real.sqrt_nonneg _
  have hpow_nonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  dsimp only [balancingScalar]
  split_ifs with h1 h2 h3
  · have h0 : |(1 : ℝ)⁻¹| * β k = 0 := by rw [h1.2, mul_zero]
    linarith
  · have hβk : β k ≠ 0 := fun h0 ↦ h1 ⟨h2, h0⟩
    have hpos : 0 ≤ ((2 : ℝ) ^ k * β k)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (by positivity) (hβ k))
    rw [abs_of_nonneg hpos, mul_inv_rev, mul_comm (β k)⁻¹, mul_assoc, inv_mul_cancel₀ hβk,
      mul_one]
    linarith
  · have h0 : |(((2 : ℝ) ^ k)⁻¹ * (α k)⁻¹)⁻¹| * β k = 0 := by rw [h3, mul_zero]
    linarith
  · have hβ_pos : 0 < β k := lt_of_le_of_ne (hβ k) (Ne.symm h3)
    have hpos : 0 ≤ (Real.sqrt (β k) * (Real.sqrt (α k))⁻¹)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    rw [abs_of_nonneg hpos, mul_inv_rev, inv_inv]
    have hcalc : Real.sqrt (α k) * (Real.sqrt (β k))⁻¹ * β k = Real.sqrt (α k * β k) := by
      have hsq : β k = Real.sqrt (β k) * Real.sqrt (β k) := (Real.mul_self_sqrt (hβ k)).symm
      have hne : Real.sqrt (β k) ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
      calc
        Real.sqrt (α k) * (Real.sqrt (β k))⁻¹ * β k
          = Real.sqrt (α k) * ((Real.sqrt (β k))⁻¹ * (Real.sqrt (β k) * Real.sqrt (β k))) := by
            rw [← hsq, mul_assoc]
        _ = Real.sqrt (α k) * Real.sqrt (β k) := by
            rw [inv_mul_cancel_left₀ hne]
        _ = Real.sqrt (α k * β k) := (Real.sqrt_mul (hα k) (β k)).symm
    rw [hcalc]
    linarith

/-- Every operator satisfying `SuperConvexCyclicityCriterion` is super convex-transitive. -/
theorem isSuperConvexTransitive_of_superConvexCyclicityCriterion {T : X →L[𝕜] X}
    (hT : SuperConvexCyclicityCriterion T) :
    IsSuperConvexTransitive T := by
  rcases hT with ⟨Y, Z, hY, hZ, P, hP, S, hprod, hTS⟩
  rw [isSuperConvexTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨y, hyU, hyY⟩ := hY.inter_open_nonempty U hU hUne
  obtain ⟨z, hzV, hzZ⟩ := hZ.inter_open_nonempty V hV hVne
  let α : ℕ → ℝ := fun k ↦ ‖evalRealPoly (P k) T y‖
  let β : ℕ → ℝ := fun k ↦ ‖S k z‖
  have hα : ∀ k, 0 ≤ α k := fun _ ↦ norm_nonneg _
  have hβ : ∀ k, 0 ≤ β k := fun _ ↦ norm_nonneg _
  let lam : ℕ → 𝕜 := fun k ↦ (balancingScalar α β k : 𝕜)
  have hlam_ne : ∀ k, lam k ≠ 0 := fun k ↦ by
    dsimp only [lam]
    rw [RCLike.ofReal_ne_zero]
    exact balancingScalar_ne_zero hα hβ k
  have hbound_lim :
      Tendsto (fun k : ℕ ↦ Real.sqrt (α k * β k) + ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.sqrt (α k * β k)) atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp (hprod y hyY z hzZ)
      simpa only [Real.sqrt_zero, Function.comp_def] using h0
    have h2 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa only [inv_pow] using hpow
    simpa only [add_zero] using h1.add h2
  have hTy_lim : Tendsto (fun k : ℕ ↦ lam k • evalRealPoly (P k) T y) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim
    dsimp only [lam]
    rw [norm_smul, RCLike.norm_ofReal]
    exact abs_balancingScalar_mul_le hα k
  have hSz_lim : Tendsto (fun k : ℕ ↦ (lam k)⁻¹ • S k z) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim
    dsimp only [lam]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, ← abs_inv]
    exact abs_inv_balancingScalar_mul_le hα hβ k
  have hU_lim : Tendsto (fun k : ℕ ↦ y + (lam k)⁻¹ • S k z) atTop (nhds y) := by
    simpa only [add_zero] using tendsto_const_nhds.add hSz_lim
  have hV_lim :
      Tendsto (fun k : ℕ ↦ lam k • evalRealPoly (P k) T (y + (lam k)⁻¹ • S k z))
        atTop (nhds z) := by
    have hcongr :
        (fun k : ℕ ↦ lam k • evalRealPoly (P k) T (y + (lam k)⁻¹ • S k z)) =
          fun k : ℕ ↦ lam k • evalRealPoly (P k) T y + evalRealPoly (P k) T (S k z) := by
      ext k
      rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ (hlam_ne k), one_smul]
    rw [hcongr]
    simpa only [zero_add] using hTy_lim.add (hTS z hzZ)
  obtain ⟨k, hkU, hkV⟩ :=
    ((hU_lim.eventually (hU.mem_nhds hyU)).and (hV_lim.eventually (hV.mem_nhds hzV))).exists
  exact ⟨P k, lam k, hP k, lam k • evalRealPoly (P k) T (y + (lam k)⁻¹ • S k z),
    ⟨y + (lam k)⁻¹ • S k z, hkU, rfl⟩, hkV⟩

/-- **Super Convex-Cyclicity Criterion**: on a second-countable Baire normed space $X$, every
continuous linear operator $T : X \to_L[\mathbb{K}] X$ satisfying
`SuperConvexCyclicityCriterion` is super convex-cyclic. -/
theorem isSuperConvexCyclic_of_superConvexCyclicityCriterion [SecondCountableTopology X]
    [BaireSpace X] {T : X →L[𝕜] X} (hT : SuperConvexCyclicityCriterion T) :
    IsSuperConvexCyclic T :=
  isSuperConvexCyclic_of_isSuperConvexTransitive
    (isSuperConvexTransitive_of_superConvexCyclicityCriterion hT)

end SuperConvexCyclicityCriterionSection

end Papers.arxiv_2610_26978
