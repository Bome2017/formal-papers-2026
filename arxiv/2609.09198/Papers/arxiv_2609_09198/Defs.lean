module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.NonAssociative.Biderivation.LocalDerivation
public import PaperLib.Algebra.Lie.QuasiDerivation
public import PaperLib.Algebra.NonAssociative.LieTransformation
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Core Definitions for Reflexive Hulls and Derivations

Foundational definitions for the formalization of Zeyu Hao and Liangyun Chen,
*Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math., 2026):
algebraic reflexive hulls of operator sets and subspaces, normalizers in endomorphism algebras,
derivations and local derivations of algebras with arbitrary families of multilinear operations,
generalized / quasi- / pre-derivations of Lie algebras, and almost inner derivations of Lie
algebras and of arbitrary nonassociative algebras in the sense of Schafer.

## Main declarations

- `Papers.arxiv_2609_09198.reflexiveHull`, `reflexiveHullSubmodule`, `endNormalizer`
- `Papers.arxiv_2609_09198.IsMultilinearDer`, `isMultilinearDer_unit_iff`,
  `multilinearDerLieSubalgebra`, `multilinearLocDerSubmodule`,
  `mem_multilinearLocDerSubmodule_unit_iff`
- `Papers.arxiv_2609_09198.innerLieDerSubmodule`, `lieDerSubalgebra`,
  `mem_lieDerSubalgebra_iff_mem_derivationLieAlgebra_commutatorRing`,
  `lieDerSubalgebra_eq_derivationLieAlgebra_commutatorRing`, `almostInnerLieDerSubmodule`
- `Papers.arxiv_2609_09198.generalizedLieDerSubmodule`, `IsQuasiLieDer`,
  `quasiLieDerSubmodule`, `lieTripleMultilinear`, `IsPreLieDer`, `preLieDerSubmodule`
- `Papers.arxiv_2609_09198.schaferInnDer`,
  `mem_schaferInnDer_iff_mem_innerDerivationSubalgebra`,
  `schaferInnDer_eq_map_innerDerivationSubalgebra`, `schaferAID`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Definition — `reflexiveHull`, `reflexiveHullSubmodule`
  - Remark (Section 2.1, L124–136) — `localDerivationSubmodule_eq_reflexiveHullSubmodule`,
    `lieDerSubalgebra_eq_derivationLieAlgebra_commutatorRing`,
    `almostInnerLieDerSubmodule_eq_inf_reflexiveHull`
  - Normalizer definition in Lemma — `endNormalizer`
  - Definition (Section 2.2, L328–349) — `IsMultilinearDer`, `multilinearDerLieSubalgebra`,
    `multilinearLocDerSubmodule`
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L226–261) — `generalizedLieDerSubmodule`,
    `IsQuasiLieDer`, `quasiLieDerSubmodule`, `lieTripleMultilinear`, `IsPreLieDer`,
    `preLieDerSubmodule`
  - Definition — `schaferInnDer`,
    `schaferInnDer_eq_map_innerDerivationSubalgebra`, `schaferAID`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Algebraic reflexive hull and normalizer -/

section ReflexiveHull

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The algebraic reflexive hull $\mathrm{Ref}_a(E)$ of a set of linear endomorphisms
$E \subseteq \mathrm{End}_R(V)$: maps $f$ matching some $g \in E$ at each $v \in V$. -/
def reflexiveHull (E : Set (Module.End R V)) : Set (Module.End R V) :=
  {f | ∀ v : V, ∃ g ∈ E, f v = g v}

/-- Definitional unfolding of `reflexiveHull`. -/
theorem reflexiveHull_def (E : Set (Module.End R V)) :
    reflexiveHull E = {f | ∀ v : V, ∃ g ∈ E, f v = g v} := (rfl)

/-- Membership characterization for `reflexiveHull`. -/
@[simp, grind =] theorem mem_reflexiveHull_iff {E : Set (Module.End R V)} {f : Module.End R V} :
    f ∈ reflexiveHull E ↔ ∀ v : V, ∃ g ∈ E, f v = g v := (Iff.rfl)

/-- Every set of endomorphisms is contained in its algebraic reflexive hull. -/
theorem subset_reflexiveHull (E : Set (Module.End R V)) : E ⊆ reflexiveHull E :=
  fun f hf _ ↦ ⟨f, hf, rfl⟩

/-- Monotonicity of the algebraic reflexive hull. -/
theorem reflexiveHull_mono {E₁ E₂ : Set (Module.End R V)} (h : E₁ ⊆ E₂) :
    reflexiveHull E₁ ⊆ reflexiveHull E₂ := fun _ hf v ↦ by
  obtain ⟨g, hg, hgv⟩ := hf v; exact ⟨g, h hg, hgv⟩

end ReflexiveHull

section ReflexiveHullSubmodule

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The algebraic reflexive hull $\mathrm{Ref}_a(E)$ of a linear subspace
$E \subseteq \mathrm{End}_R(V)$ as an `R`-submodule of $\mathrm{End}_R(V)$. -/
def reflexiveHullSubmodule (E : Submodule R (Module.End R V)) : Submodule R (Module.End R V) where
  carrier := reflexiveHull (E : Set (Module.End R V))
  zero_mem' _ := ⟨0, E.zero_mem, rfl⟩
  add_mem' {f₁ f₂} h₁ h₂ v := by
    obtain ⟨g₁, hg₁, hv₁⟩ := h₁ v; obtain ⟨g₂, hg₂, hv₂⟩ := h₂ v
    exact ⟨g₁ + g₂, E.add_mem hg₁ hg₂, by simp [hv₁, hv₂]⟩
  smul_mem' c {f} hf v := by
    obtain ⟨g, hg, hv⟩ := hf v; exact ⟨c • g, E.smul_mem c hg, by simp [hv]⟩

/-- Carrier set of `reflexiveHullSubmodule`. -/
theorem reflexiveHullSubmodule_def (E : Submodule R (Module.End R V)) :
    (reflexiveHullSubmodule E : Set (Module.End R V)) =
      reflexiveHull (E : Set (Module.End R V)) := (rfl)

/-- Membership characterization for `reflexiveHullSubmodule`. -/
@[simp, grind =]
theorem mem_reflexiveHullSubmodule_iff {E : Submodule R (Module.End R V)} {f : Module.End R V} :
    f ∈ reflexiveHullSubmodule E ↔ ∀ v : V, ∃ g ∈ E, f v = g v := (Iff.rfl)

/-- Every linear subspace is contained in its algebraic reflexive hull. -/
theorem le_reflexiveHullSubmodule (E : Submodule R (Module.End R V)) :
    E ≤ reflexiveHullSubmodule E := fun f hf _ ↦ ⟨f, hf, rfl⟩

/-- Monotonicity of `reflexiveHullSubmodule`. -/
theorem reflexiveHullSubmodule_mono {E₁ E₂ : Submodule R (Module.End R V)} (h : E₁ ≤ E₂) :
    reflexiveHullSubmodule E₁ ≤ reflexiveHullSubmodule E₂ := reflexiveHull_mono h

end ReflexiveHullSubmodule

section Normalizer

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The normalizer $N(E) = \{g \in \mathrm{End}_R(V) \mid [g, E] \subseteq E\}$ of a linear
subspace $E \subseteq \mathrm{End}_R(V)$, viewed as an `R`-submodule of $\mathrm{End}_R(V)$. -/
def endNormalizer (E : Submodule R (Module.End R V)) : Submodule R (Module.End R V) where
  carrier := {g | ∀ h ∈ E, ⁅g, h⁆ ∈ E}
  zero_mem' h _ := by rw [zero_lie]; exact E.zero_mem
  add_mem' {g₁ g₂} h₁ h₂ h hh := by rw [add_lie]; exact E.add_mem (h₁ h hh) (h₂ h hh)
  smul_mem' c {g} hg h hh := by rw [smul_lie]; exact E.smul_mem c (hg h hh)

/-- Carrier set of `endNormalizer`. -/
theorem endNormalizer_def (E : Submodule R (Module.End R V)) :
    (endNormalizer E : Set (Module.End R V)) = {g | ∀ h ∈ E, ⁅g, h⁆ ∈ E} := (rfl)

/-- Membership characterization for `endNormalizer`. -/
@[simp, grind =]
theorem mem_endNormalizer_iff {E : Submodule R (Module.End R V)} {g : Module.End R V} :
    g ∈ endNormalizer E ↔ ∀ h ∈ E, ⁅g, h⁆ ∈ E := (Iff.rfl)

/-- Every Lie subalgebra $E \subseteq \mathrm{End}_R(V)$ is contained in its own normalizer. -/
theorem lieSubalgebra_le_endNormalizer (E : LieSubalgebra R (Module.End R V)) :
    E.toSubmodule ≤ endNormalizer E.toSubmodule := fun _ hg _ hh ↦ E.lie_mem hg hh

end Normalizer

/-! ### 2. Remark 2.2: Local derivations and almost inner derivations as reflexive hulls -/

section RemarkTwoTwo

/-- For any nonassociative `R`-algebra `A`, the submodule of local derivations coincides with the
algebraic reflexive hull of the derivation Lie algebra `TauCeti.derivationLieAlgebra R A`. -/
theorem localDerivationSubmodule_eq_reflexiveHullSubmodule (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    NonAssocRing.localDerivationSubmodule R A =
      reflexiveHullSubmodule (TauCeti.derivationLieAlgebra R A).toSubmodule := by
  ext f
  simp only [NonAssocRing.mem_localDerivationSubmodule_iff, NonAssocRing.isLocalDerivation_iff,
    mem_reflexiveHullSubmodule_iff, LieSubalgebra.mem_toSubmodule]
  constructor
  · intro hf x; obtain ⟨D, hD, hDx⟩ := hf x; exact ⟨D, hD, hDx.symm⟩
  · intro hf x; obtain ⟨D, hD, hDx⟩ := hf x; exact ⟨D, hD, hDx.symm⟩

/-- The Lie subalgebra $\mathrm{Der}(L) \subseteq \mathrm{End}_R(L)$ of derivations of a Lie
algebra `L`. -/
abbrev lieDerSubalgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieSubalgebra R (Module.End R L) :=
  LieAlgebra.derLieSubalgebra R L

/-- Membership characterization for `lieDerSubalgebra`. -/
theorem mem_lieDerSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {f : Module.End R L} :
    f ∈ lieDerSubalgebra R L ↔ ∀ x y : L, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆ :=
  LieAlgebra.mem_derLieSubalgebra_iff

/-- Membership in `lieDerSubalgebra R L` coincides with membership in
`TauCeti.derivationLieAlgebra R (CommutatorRing L)`. -/
theorem mem_lieDerSubalgebra_iff_mem_derivationLieAlgebra_commutatorRing
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {f : Module.End R L} :
    f ∈ lieDerSubalgebra R L ↔ f ∈ TauCeti.derivationLieAlgebra R (CommutatorRing L) := by
  rw [mem_lieDerSubalgebra_iff, TauCeti.leibniz_add_iff_leibniz_sub,
    TauCeti.mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub]

/-- For any Lie algebra `L`, `lieDerSubalgebra R L` coincides with
`TauCeti.derivationLieAlgebra R (CommutatorRing L)`. -/
theorem lieDerSubalgebra_eq_derivationLieAlgebra_commutatorRing
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    lieDerSubalgebra R L = TauCeti.derivationLieAlgebra R (CommutatorRing L) :=
  LieSubalgebra.ext _ _ fun _ ↦ mem_lieDerSubalgebra_iff_mem_derivationLieAlgebra_commutatorRing

/-- The subspace $\mathrm{Inn}(L) = \{\mathrm{ad}_x \mid x \in L\} \subseteq \mathrm{End}_R(L)$
of inner derivations of a Lie algebra `L`. -/
abbrev innerLieDerSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (Module.End R L) :=
  (LieAlgebra.innLieSubalgebra R L).toSubmodule

/-- Membership characterization for `innerLieDerSubmodule`. -/
theorem mem_innerLieDerSubmodule_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {f : Module.End R L} :
    f ∈ innerLieDerSubmodule R L ↔ ∃ x : L, LieAlgebra.ad R L x = f :=
  (LieSubalgebra.mem_toSubmodule _).trans LieAlgebra.mem_innLieSubalgebra_iff

/-- The subspace $\mathrm{AID}(L)$ of almost inner derivations of a Lie algebra `L`, viewed inside
`Module.End R L`: derivations $D \in \mathrm{Der}(L)$ such that $D(x) \in [L, x]$ for all $x \in L$.
-/
def almostInnerLieDerSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (Module.End R L) where
  carrier := {D | D ∈ lieDerSubalgebra R L ∧ ∀ x : L, ∃ y : L, D x = ⁅y, x⁆}
  zero_mem' := ⟨(lieDerSubalgebra R L).zero_mem, fun _ ↦ ⟨0, by simp⟩⟩
  add_mem' {D₁ D₂} h₁ h₂ := ⟨(lieDerSubalgebra R L).add_mem h₁.1 h₂.1, fun x ↦ by
    obtain ⟨y₁, hy₁⟩ := h₁.2 x; obtain ⟨y₂, hy₂⟩ := h₂.2 x
    exact ⟨y₁ + y₂, by simp [hy₁, hy₂]⟩⟩
  smul_mem' c {D} hD := ⟨(lieDerSubalgebra R L).smul_mem c hD.1, fun x ↦ by
    obtain ⟨y, hy⟩ := hD.2 x; exact ⟨c • y, by simp [hy]⟩⟩

/-- Membership characterization for `almostInnerLieDerSubmodule`. -/
@[simp, grind =] theorem mem_almostInnerLieDerSubmodule_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} :
    D ∈ almostInnerLieDerSubmodule R L ↔
      D ∈ lieDerSubalgebra R L ∧ ∀ x : L, ∃ y : L, D x = ⁅y, x⁆ := (Iff.rfl)

/-- Remark 2.2 identity for Lie algebras:
$\mathrm{AID}(L) = \mathrm{Der}(L) \cap \mathrm{Ref}_a(\mathrm{Inn}(L))$. -/
theorem almostInnerLieDerSubmodule_eq_inf_reflexiveHull (R L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] :
    almostInnerLieDerSubmodule R L =
      (lieDerSubalgebra R L).toSubmodule ⊓
        reflexiveHullSubmodule (innerLieDerSubmodule R L) := by
  ext D
  simp only [mem_almostInnerLieDerSubmodule_iff, Submodule.mem_inf, LieSubalgebra.mem_toSubmodule,
    mem_reflexiveHullSubmodule_iff, LieAlgebra.mem_innLieSubalgebra_iff]
  constructor
  · rintro ⟨hD, hAID⟩; refine ⟨hD, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hAID x; exact ⟨LieAlgebra.ad R L y, ⟨y, rfl⟩, hy⟩
  · rintro ⟨hD, hRef⟩; refine ⟨hD, fun x ↦ ?_⟩
    obtain ⟨g, ⟨y, rfl⟩, hgx⟩ := hRef x; exact ⟨y, hgx⟩

end RemarkTwoTwo

/-! ### 3. Derivations of algebras with families of multilinear operations -/

section MultilinearOperations

variable {R A Λ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  {n : Λ → ℕ}

/-- A linear map $D \in \mathrm{End}_R(A)$ is a derivation with respect to a family of multilinear
operations $\mu_\lambda : A^{n_\lambda} \to A$ if for every $\lambda \in \Lambda$ and
$x_1, \dots, x_{n_\lambda} \in A$,
$D(\mu_\lambda(x_1, \dots, x_{n_\lambda})) = \sum_{i} \mu_\lambda(x_1, \dots, D(x_i), \dots)$. -/
def IsMultilinearDer (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A)
    (D : Module.End R A) : Prop :=
  ∀ (l : Λ) (x : Fin (n l) → A),
    D (μ l x) = ∑ i : Fin (n l), μ l (Function.update x i (D (x i)))

/-- Definitional unfolding of `IsMultilinearDer`. -/
theorem isMultilinearDer_def (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A)
    (D : Module.End R A) :
    IsMultilinearDer μ D ↔
      ∀ (l : Λ) (x : Fin (n l) → A),
        D (μ l x) = ∑ i : Fin (n l), μ l (Function.update x i (D (x i))) := (Iff.rfl)

/-- Pointwise characterization of `IsMultilinearDer`. -/
@[simp, grind =] theorem isMultilinearDer_iff
    (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A) (D : Module.End R A) :
    IsMultilinearDer μ D ↔
      ∀ (l : Λ) (x : Fin (n l) → A),
        D (μ l x) = ∑ i : Fin (n l), μ l (Function.update x i (D (x i))) := (Iff.rfl)

/-- Derivation characterization for a single `k`-ary multilinear map viewed as a
`Unit`-indexed family. -/
theorem isMultilinearDer_unit_iff {k : ℕ} (μ₀ : (Fin k → A) →ₘₗ[R] A)
    (D : Module.End R A) :
    IsMultilinearDer (fun _ : Unit ↦ μ₀) D ↔
      ∀ x : Fin k → A, D (μ₀ x) = ∑ i : Fin k, μ₀ (Function.update x i (D (x i))) :=
  ⟨fun h x ↦ h () x, fun h _ x ↦ h x⟩

/-- The Lie subalgebra $\mathrm{Der}(A) \subseteq \mathrm{End}_R(A)$ of all derivations of a
module equipped with a family of multilinear operations. -/
def multilinearDerLieSubalgebra (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A) :
    LieSubalgebra R (Module.End R A) where
  carrier := {D | IsMultilinearDer μ D}
  zero_mem' l x := by simp
  add_mem' {D₁ D₂} h₁ h₂ l x := by
    simp only [LinearMap.add_apply, h₁ l x, h₂ l x, ← Finset.sum_add_distrib,
      ← (μ l).map_update_add]
  smul_mem' c {D} hD l x := by
    simp only [LinearMap.smul_apply, (μ l).map_update_smul, RingHom.id_apply,
      ← Finset.smul_sum, hD l x]
  lie_mem' {D₁ D₂} h₁ h₂ l x := by
    have hD₁₂ :
        D₁ (D₂ (μ l x)) = ∑ j : Fin (n l), ∑ i : Fin (n l),
          μ l (Function.update (Function.update x j (D₂ (x j))) i
            (D₁ (Function.update x j (D₂ (x j)) i))) := by
      rw [h₂ l x, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ h₁ l _
    have hD₂₁ :
        D₂ (D₁ (μ l x)) = ∑ j : Fin (n l), ∑ i : Fin (n l),
          μ l (Function.update (Function.update x i (D₁ (x i))) j
            (D₂ (Function.update x i (D₁ (x i)) j))) := by
      rw [h₁ l x, map_sum]
      calc ∑ i : Fin (n l), D₂ (μ l (Function.update x i (D₁ (x i))))
          = ∑ i : Fin (n l), ∑ j : Fin (n l),
              μ l (Function.update (Function.update x i (D₁ (x i))) j
                (D₂ (Function.update x i (D₁ (x i)) j))) :=
            Finset.sum_congr rfl fun i _ ↦ h₂ l _
        _ = _ := Finset.sum_comm
    have hterm : ∀ j i : Fin (n l),
        μ l (Function.update (Function.update x j (D₂ (x j))) i
            (D₁ (Function.update x j (D₂ (x j)) i))) -
          μ l (Function.update (Function.update x i (D₁ (x i))) j
            (D₂ (Function.update x i (D₁ (x i)) j))) =
          if i = j then μ l (Function.update x j (⁅D₁, D₂⁆ (x j))) else 0 := by
      intro j i
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Function.update_self, Function.update_idem, Ring.lie_def,
          LinearMap.sub_apply, mul_apply_eq_comp]
        rw [← (μ l).map_update_sub]
      · simp only [hij, ↓reduceIte]
        rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
          Function.update_comm (Ne.symm hij), sub_self]
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    rw [hD₁₂, hD₂₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    simp only [hterm j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp]

/-- Membership characterization for `multilinearDerLieSubalgebra`. -/
@[simp, grind =] theorem mem_multilinearDerLieSubalgebra_iff
    {μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A} {D : Module.End R A} :
    D ∈ multilinearDerLieSubalgebra μ ↔ IsMultilinearDer μ D := (Iff.rfl)

/-- The submodule $\mathrm{LocDer}(A) = \mathrm{Ref}_a(\mathrm{Der}(A))$ of local derivations
for a module equipped with a family of multilinear operations. -/
def multilinearLocDerSubmodule (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A) :
    Submodule R (Module.End R A) :=
  reflexiveHullSubmodule (multilinearDerLieSubalgebra μ).toSubmodule

/-- Definitional characterization of `multilinearLocDerSubmodule`. -/
theorem multilinearLocDerSubmodule_def
    (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A) :
    multilinearLocDerSubmodule μ =
      reflexiveHullSubmodule (multilinearDerLieSubalgebra μ).toSubmodule := (rfl)

/-- Membership characterization for `multilinearLocDerSubmodule`. -/
@[simp, grind =] theorem mem_multilinearLocDerSubmodule_iff
    {μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[R] A} {Δ : Module.End R A} :
    Δ ∈ multilinearLocDerSubmodule μ ↔
      ∀ x : A, ∃ D ∈ multilinearDerLieSubalgebra μ, Δ x = D x := (Iff.rfl)

/-- Membership characterization of `multilinearLocDerSubmodule` for a single `k`-ary
multilinear operation viewed as a `Unit`-indexed family. -/
theorem mem_multilinearLocDerSubmodule_unit_iff {k : ℕ} (μ₀ : (Fin k → A) →ₘₗ[R] A)
    {Δ : Module.End R A} :
    Δ ∈ multilinearLocDerSubmodule (fun _ : Unit ↦ μ₀) ↔
      ∀ x : A, ∃ D : Module.End R A,
        (∀ y : Fin k → A,
          D (μ₀ y) = ∑ i : Fin k, μ₀ (Function.update y i (D (y i)))) ∧ Δ x = D x := by
  simp only [mem_multilinearLocDerSubmodule_iff, mem_multilinearDerLieSubalgebra_iff,
    isMultilinearDer_unit_iff]

end MultilinearOperations

/-! ### 4. Remark 2.9: Generalized, quasi-, and pre-derivations of Lie algebras -/

section RemarkTwoNine

/-- The `R`-submodule $\mathrm{GDer}(L) \subseteq \mathrm{End}_R(L)$ of generalized derivations
of a Lie algebra `L` in the sense of Leger and Luks. -/
abbrev generalizedLieDerSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (Module.End R L) :=
  (LieAlgebra.gderLieSubalgebra R L).toSubmodule

/-- Membership characterization for `generalizedLieDerSubmodule`. -/
theorem mem_generalizedLieDerSubmodule_iff {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {D : Module.End R L} :
    D ∈ generalizedLieDerSubmodule R L ↔ LieAlgebra.IsGeneralizedDerivation R D :=
  (LieSubalgebra.mem_toSubmodule _).trans LieAlgebra.mem_gderLieSubalgebra_iff

/-- A linear endomorphism $D \in \mathrm{End}_R(L)$ is a *quasi-derivation* of a Lie algebra `L`
if there exists $D' \in \mathrm{End}_R(L)$ such that $[D(x), y] + [x, D(y)] = D'([x, y])$
for all $x, y \in L$. -/
abbrev IsQuasiLieDer (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (D : Module.End R L) : Prop :=
  LieAlgebra.IsQuasiDerivation D

/-- Definitional unfolding of `IsQuasiLieDer`. -/
theorem isQuasiLieDer_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (D : Module.End R L) :
    IsQuasiLieDer R L D ↔
      ∃ D' : Module.End R L, ∀ x y : L, ⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆ :=
  Iff.rfl

/-- Pointwise characterization of `IsQuasiLieDer`. -/
theorem isQuasiLieDer_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} :
    IsQuasiLieDer R L D ↔
      ∃ D' : Module.End R L, ∀ x y : L, ⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆ :=
  Iff.rfl

/-- Every quasi-derivation of a Lie algebra `L` is a generalized derivation. -/
theorem IsQuasiLieDer.isGeneralizedDerivation {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} (hD : IsQuasiLieDer R L D) :
    LieAlgebra.IsGeneralizedDerivation R D :=
  LieAlgebra.IsQuasiDerivation.isGeneralizedDerivation hD

/-- The `R`-submodule $\mathrm{QDer}(L) \subseteq \mathrm{End}_R(L)$ of quasi-derivations
of a Lie algebra `L`. -/
abbrev quasiLieDerSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (Module.End R L) :=
  (LieAlgebra.qderLieSubalgebra R L).toSubmodule

/-- Membership characterization for `quasiLieDerSubmodule`. -/
theorem mem_quasiLieDerSubmodule_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} :
    D ∈ quasiLieDerSubmodule R L ↔ IsQuasiLieDer R L D :=
  (LieSubalgebra.mem_toSubmodule _).trans LieAlgebra.mem_qderLieSubalgebra_iff

/-- The Lie triple product $(x, y, z) \mapsto [[x, y], z]$ as a `3`-ary multilinear map on `L`. -/
def lieTripleMultilinear (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    (Fin 3 → L) →ₘₗ[R] L where
  toFun x := ⁅⁅x 0, x 1⁆, x 2⁆
  map_update_add' m i x y := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec; fin_cases i <;> simp [add_lie, lie_add]
  map_update_smul' m i c x := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec; fin_cases i <;> simp [smul_lie, lie_smul]

/-- Evaluation of `lieTripleMultilinear`. -/
@[simp] theorem lieTripleMultilinear_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : Fin 3 → L) :
    lieTripleMultilinear R L x = ⁅⁅x 0, x 1⁆, x 2⁆ := by rfl

/-- A linear endomorphism $D \in \mathrm{End}_R(L)$ is a *pre-derivation* of a Lie algebra `L`
if it is a derivation of the Lie triple product `lieTripleMultilinear R L`. -/
def IsPreLieDer (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (D : Module.End R L) : Prop :=
  IsMultilinearDer (fun _ : Unit ↦ lieTripleMultilinear R L) D

/-- Definitional unfolding of `IsPreLieDer`. -/
theorem isPreLieDer_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (D : Module.End R L) :
    IsPreLieDer R L D ↔
      IsMultilinearDer (fun _ : Unit ↦ lieTripleMultilinear R L) D := (Iff.rfl)

/-- Pointwise characterization of `IsPreLieDer`. -/
@[simp, grind =] theorem isPreLieDer_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : Module.End R L} :
    IsPreLieDer R L D ↔
      ∀ x y z : L, D ⁅⁅x, y⁆, z⁆ = ⁅⁅D x, y⁆, z⁆ + ⁅⁅x, D y⁆, z⁆ + ⁅⁅x, y⁆, D z⁆ := by
  rw [isPreLieDer_def, isMultilinearDer_unit_iff]
  constructor
  · intro h x y z; have hx := h ![x, y, z]; rw [Fin.sum_univ_three] at hx
    simpa [lieTripleMultilinear_apply] using hx
  · intro h v; rw [Fin.sum_univ_three]
    simpa [lieTripleMultilinear_apply] using h (v 0) (v 1) (v 2)

/-- The `R`-submodule $\mathrm{PDer}(L) \subseteq \mathrm{End}_R(L)$ of pre-derivations
of a Lie algebra `L`. -/
def preLieDerSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (Module.End R L) :=
  (multilinearDerLieSubalgebra (fun _ : Unit ↦ lieTripleMultilinear R L)).toSubmodule

/-- Membership characterization for `preLieDerSubmodule`. -/
@[simp, grind =] theorem mem_preLieDerSubmodule_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} :
    D ∈ preLieDerSubmodule R L ↔ IsPreLieDer R L D := (Iff.rfl)

end RemarkTwoNine

/-! ### 5. Schafer's inner and almost inner derivations of arbitrary algebras -/

section Schafer

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The inner derivations of a nonassociative algebra `A` in the sense of Schafer:
$\mathrm{InnDer}(A) = \mathrm{Der}(A) \cap \mathfrak{L}(A)$. -/
def schaferInnDer : LieSubalgebra R (Module.End R A) :=
  TauCeti.derivationLieAlgebra R A ⊓ NonAssocRing.lieTransformationAlgebra R A

/-- Membership characterization for `schaferInnDer`. -/
@[simp, grind =] theorem mem_schaferInnDer_iff {D : Module.End R A} :
    D ∈ schaferInnDer R A ↔
      D ∈ TauCeti.derivationLieAlgebra R A ∧ D ∈ NonAssocRing.lieTransformationAlgebra R A :=
  (Iff.rfl)

section
variable {R A}

/-- A derivation `D : TauCeti.derivationLieAlgebra R A` belongs via its underlying endomorphism to
`schaferInnDer R A` if and only if it belongs to `NonAssocRing.innerDerivationSubalgebra R A`. -/
theorem mem_schaferInnDer_iff_mem_innerDerivationSubalgebra
    {D : TauCeti.derivationLieAlgebra R A} :
    (D : Module.End R A) ∈ schaferInnDer R A ↔
      D ∈ NonAssocRing.innerDerivationSubalgebra R A := by
  rw [mem_schaferInnDer_iff R A, NonAssocRing.mem_innerDerivationSubalgebra_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨D.2, h⟩⟩

end

/-- `schaferInnDer R A` is the image of `NonAssocRing.innerDerivationSubalgebra R A` under the
canonical inclusion `(TauCeti.derivationLieAlgebra R A).incl`. -/
theorem schaferInnDer_eq_map_innerDerivationSubalgebra :
    schaferInnDer R A =
      (NonAssocRing.innerDerivationSubalgebra R A).map
        (TauCeti.derivationLieAlgebra R A).incl := by
  ext D
  rw [mem_schaferInnDer_iff R A, LieSubalgebra.mem_map]
  simp only [LieSubalgebra.coe_incl]
  constructor
  · rintro ⟨hDer, hTrans⟩
    exact ⟨⟨D, hDer⟩, NonAssocRing.mem_innerDerivationSubalgebra_iff.mpr hTrans, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, NonAssocRing.mem_innerDerivationSubalgebra_iff.mp hy⟩

/-- The almost inner derivations of a nonassociative algebra `A` in the sense of Schafer:
$\mathrm{AID}(A) = \mathrm{Der}(A) \cap \mathrm{Ref}_a(\mathrm{InnDer}(A))$. -/
def schaferAID : Submodule R (Module.End R A) :=
  (TauCeti.derivationLieAlgebra R A).toSubmodule ⊓
    reflexiveHullSubmodule (schaferInnDer R A).toSubmodule

/-- Definitional characterization of `schaferAID`. -/
theorem schaferAID_def :
    schaferAID R A =
      (TauCeti.derivationLieAlgebra R A).toSubmodule ⊓
        reflexiveHullSubmodule (schaferInnDer R A).toSubmodule := (rfl)

/-- Membership characterization for `schaferAID`. -/
@[simp, grind =] theorem mem_schaferAID_iff {Δ : Module.End R A} :
    Δ ∈ schaferAID R A ↔
      Δ ∈ TauCeti.derivationLieAlgebra R A ∧
        ∀ x : A, ∃ D ∈ schaferInnDer R A, Δ x = D x := (Iff.rfl)

end Schafer

end Papers.arxiv_2609_09198
