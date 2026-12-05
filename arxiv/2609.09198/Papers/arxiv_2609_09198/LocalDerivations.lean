module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.ReflexiveHull
import Mathlib.Tactic.Abel

/-!
# Local Derivations, Multilinear Operations, and Generalized / Quasi-Derivations

Formalization of Section 2.2 (general local derivation theorem, multilinear local derivations
L324–361, and Remark 2.9 generalized and quasi-derivation applications, L226–261) of Zeyu Hao
and Liangyun Chen, *Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math.,
2026):
- closure of the algebraic reflexive hull $\mathrm{Ref}_a(E)$ of any Lie subalgebra
  $E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ under the commutator bracket;
- the resulting Lie algebra structure on $\mathrm{LocDer}(A)$ for finite-dimensional
  nonassociative algebras, Lie algebras, and algebras with arbitrary families of multilinear
  operations;
- Remark 2.9 applications: Lie subalgebras and local Lie subalgebras of generalized derivations
  and quasiderivations of Lie algebras.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.lie_mem_reflexiveHullSubmodule_of_lieSubalgebra`,
  `Papers.arxiv_2609_09198.reflexiveHullLieSubalgebra`
- `Papers.arxiv_2609_09198.lie_mem_localDerivationSubmodule`,
  `Papers.arxiv_2609_09198.localDerivationLieSubalgebra`,
  `Papers.arxiv_2609_09198.localLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.multilinearLocDerLieSubalgebra`
- `Papers.arxiv_2609_09198.generalizedLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localGeneralizedLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.quasiLieDerLieSubalgebra`,
  `Papers.arxiv_2609_09198.localQuasiLieDerLieSubalgebra`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Theorem — `lie_mem_reflexiveHullSubmodule_of_lieSubalgebra`,
    `reflexiveHullLieSubalgebra`
  - Theorem — `lie_mem_localDerivationSubmodule`,
    `localDerivationLieSubalgebra`, `localLieDerLieSubalgebra`
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L226–261) —
    `generalizedLieDerLieSubalgebra`, `localGeneralizedLieDerLieSubalgebra`,
    `quasiLieDerLieSubalgebra`, `localQuasiLieDerLieSubalgebra`
  - Theorem (Section 2.2, L359–361) — `multilinearLocDerLieSubalgebra`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Reflexive hull of a Lie subalgebra is a Lie subalgebra -/

section ReflexiveHullLieSubalgebra

/-- If $E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ is a Lie subalgebra on a finite-dimensional
complex vector space $V$, then $\mathrm{Ref}_a(E)$ is closed under the commutator bracket. -/
theorem lie_mem_reflexiveHullSubmodule_of_lieSubalgebra {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E : LieSubalgebra ℂ (Module.End ℂ V))
    {f g : Module.End ℂ V}
    (hf : f ∈ reflexiveHullSubmodule E.toSubmodule)
    (hg : g ∈ reflexiveHullSubmodule E.toSubmodule) :
    ⁅f, g⁆ ∈ reflexiveHullSubmodule E.toSubmodule := by
  rw [mem_reflexiveHullSubmodule_iff]
  intro v
  obtain ⟨m, hmE, hmv⟩ := mem_reflexiveHullSubmodule_iff.mp hf v
  obtain ⟨n, hnE, hnv⟩ := mem_reflexiveHullSubmodule_iff.mp hg v
  have hnorm : E.toSubmodule ≤ endNormalizer (reflexiveHullSubmodule E.toSubmodule) :=
    (lieSubalgebra_le_endNormalizer E).trans
      (endNormalizer_le_endNormalizer_reflexiveHull E.toSubmodule)
  have hnf : ⁅n, f⁆ ∈ reflexiveHullSubmodule E.toSubmodule :=
    mem_endNormalizer_iff.mp (hnorm hnE) f hf
  have hmg : ⁅m, g⁆ ∈ reflexiveHullSubmodule E.toSubmodule :=
    mem_endNormalizer_iff.mp (hnorm hmE) g hg
  obtain ⟨p, hpE, hpv⟩ := mem_reflexiveHullSubmodule_iff.mp hnf v
  obtain ⟨q, hqE, hqv⟩ := mem_reflexiveHullSubmodule_iff.mp hmg v
  have hmnE : ⁅m, n⁆ ∈ E.toSubmodule := E.lie_mem hmE hnE
  refine ⟨-p + q - ⁅m, n⁆, E.toSubmodule.sub_mem (E.toSubmodule.add_mem (E.toSubmodule.neg_mem hpE)
    hqE) hmnE, ?_⟩
  have hpv' : n (m v) - f (g v) = p v := by
    change n (f v) - f (n v) = p v at hpv
    rwa [hmv, ← hnv] at hpv
  have hqv' : m (n v) - g (f v) = q v := by
    change m (g v) - g (m v) = q v at hqv
    rwa [hnv, ← hmv] at hqv
  change f (g v) - g (f v) = -p v + q v - (m (n v) - n (m v))
  rw [← hpv', ← hqv']
  abel

/-- The algebraic reflexive hull $\mathrm{Ref}_a(E)$ of a Lie subalgebra
$E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ as a Lie subalgebra of $\mathrm{End}_{\mathbb{C}}(V)$.
-/
def reflexiveHullLieSubalgebra {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E : LieSubalgebra ℂ (Module.End ℂ V)) : LieSubalgebra ℂ (Module.End ℂ V) where
  toSubmodule := reflexiveHullSubmodule E.toSubmodule
  lie_mem' hf hg := lie_mem_reflexiveHullSubmodule_of_lieSubalgebra E hf hg

/-- Underlying submodule of `reflexiveHullLieSubalgebra`. -/
theorem toSubmodule_reflexiveHullLieSubalgebra {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : LieSubalgebra ℂ (Module.End ℂ V)) :
    (reflexiveHullLieSubalgebra E).toSubmodule = reflexiveHullSubmodule E.toSubmodule :=
  (rfl)

/-- Membership characterization for `reflexiveHullLieSubalgebra`. -/
@[simp, grind =]
theorem mem_reflexiveHullLieSubalgebra_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : LieSubalgebra ℂ (Module.End ℂ V)) {f : Module.End ℂ V} :
    f ∈ reflexiveHullLieSubalgebra E ↔ f ∈ reflexiveHullSubmodule E.toSubmodule :=
  (Iff.rfl)

end ReflexiveHullLieSubalgebra

/-! ### 2. Local derivations of nonassociative, Lie, and multilinear algebras -/

section LocalDerivations

/-- For any finite-dimensional complex nonassociative algebra `A`, the space of local derivations
$\mathrm{LocDer}(A)$ is closed under the commutator bracket. -/
theorem lie_mem_localDerivationSubmodule {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {f g : Module.End ℂ A}
    (hf : f ∈ NonAssocRing.localDerivationSubmodule ℂ A)
    (hg : g ∈ NonAssocRing.localDerivationSubmodule ℂ A) :
    ⁅f, g⁆ ∈ NonAssocRing.localDerivationSubmodule ℂ A := by
  rw [localDerivationSubmodule_eq_reflexiveHullSubmodule] at hf hg ⊢
  exact lie_mem_reflexiveHullSubmodule_of_lieSubalgebra (TauCeti.derivationLieAlgebra ℂ A) hf hg

/-- The Lie subalgebra $\mathrm{LocDer}(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of local
derivations of a finite-dimensional complex nonassociative algebra `A`. -/
def localDerivationLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    LieSubalgebra ℂ (Module.End ℂ A) where
  toSubmodule := NonAssocRing.localDerivationSubmodule ℂ A
  lie_mem' hf hg := lie_mem_localDerivationSubmodule hf hg

/-- Underlying submodule of `localDerivationLieSubalgebra`. -/
theorem toSubmodule_localDerivationLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    (localDerivationLieSubalgebra A).toSubmodule = NonAssocRing.localDerivationSubmodule ℂ A :=
  (rfl)

/-- Membership characterization for `localDerivationLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localDerivationLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {f : Module.End ℂ A} :
    f ∈ localDerivationLieSubalgebra A ↔ f ∈ NonAssocRing.localDerivationSubmodule ℂ A :=
  (Iff.rfl)

/-- The Lie subalgebra $\mathrm{LocDer}(L) \subseteq \mathrm{End}_{\mathbb{C}}(L)$ of local
derivations of a finite-dimensional complex Lie algebra `L`. -/
def localLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (LieAlgebra.derLieSubalgebra ℂ L)

/-- Underlying submodule of `localLieDerLieSubalgebra`. -/
theorem toSubmodule_localLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] :
    (localLieDerLieSubalgebra L).toSubmodule =
      reflexiveHullSubmodule (LieAlgebra.derLieSubalgebra ℂ L).toSubmodule :=
  (rfl)

/-- Membership characterization for `localLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {Δ : Module.End ℂ L} :
    Δ ∈ localLieDerLieSubalgebra L ↔
      Δ ∈ reflexiveHullSubmodule (LieAlgebra.derLieSubalgebra ℂ L).toSubmodule :=
  (Iff.rfl)

/-- Pointwise characterization of `localLieDerLieSubalgebra` in terms of `LieDerivation`. -/
theorem mem_localLieDerLieSubalgebra_iff_exists_lieDerivation {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {Δ : Module.End ℂ L} :
    Δ ∈ localLieDerLieSubalgebra L ↔ ∀ x : L, ∃ D : LieDerivation ℂ L L, Δ x = D x := by
  rw [mem_localLieDerLieSubalgebra_iff, mem_reflexiveHullSubmodule_iff]
  constructor
  · intro h x
    obtain ⟨D, hD, hx⟩ := h x
    exact ⟨LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L ⟨D, hD⟩, by
      simpa [LieAlgebra.derLieSubalgebraEquivLieDerivation_apply] using hx⟩
  · intro h x
    obtain ⟨D, hx⟩ := h x
    refine ⟨((LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm D : Module.End ℂ L),
      ((LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm D).2, ?_⟩
    simpa [LieAlgebra.derLieSubalgebraEquivLieDerivation_symm_apply] using hx

/-- The Lie subalgebra $\mathrm{LocDer}(A) \subseteq \mathrm{End}_{\mathbb{C}}(A)$ of local
derivations for a finite-dimensional complex vector space `A` equipped with an arbitrary family of
multilinear operations. -/
def multilinearLocDerLieSubalgebra {A Λ : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] {n : Λ → ℕ}
    (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[ℂ] A) :
    LieSubalgebra ℂ (Module.End ℂ A) where
  toSubmodule := multilinearLocDerSubmodule μ
  lie_mem' hf hg := by
    rw [multilinearLocDerSubmodule_def] at hf hg ⊢
    exact lie_mem_reflexiveHullSubmodule_of_lieSubalgebra (multilinearDerLieSubalgebra μ) hf hg

/-- Underlying submodule of `multilinearLocDerLieSubalgebra`. -/
theorem toSubmodule_multilinearLocDerLieSubalgebra {A Λ : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] {n : Λ → ℕ}
    (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[ℂ] A) :
    (multilinearLocDerLieSubalgebra μ).toSubmodule = multilinearLocDerSubmodule μ :=
  (rfl)

/-- Membership characterization for `multilinearLocDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_multilinearLocDerLieSubalgebra_iff {A Λ : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] {n : Λ → ℕ}
    (μ : (l : Λ) → (Fin (n l) → A) →ₘₗ[ℂ] A) {Δ : Module.End ℂ A} :
    Δ ∈ multilinearLocDerLieSubalgebra μ ↔ Δ ∈ multilinearLocDerSubmodule μ :=
  (Iff.rfl)

end LocalDerivations

/-! ### 3. Generalized derivations and quasiderivations of Lie algebras -/

section GeneralizedAndQuasiDerivations

/-- The commutator of two generalized derivations of a Lie algebra `L` is again a generalized
derivation. -/
theorem lie_mem_generalizedLieDerSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D₁ D₂ : Module.End R L}
    (h₁ : D₁ ∈ generalizedLieDerSubmodule R L) (h₂ : D₂ ∈ generalizedLieDerSubmodule R L) :
    ⁅D₁, D₂⁆ ∈ generalizedLieDerSubmodule R L :=
  (LieAlgebra.gderLieSubalgebra R L).lie_mem h₁ h₂

/-- The Lie subalgebra $\mathrm{GDer}(L) \subseteq \mathrm{End}_R(L)$ of generalized derivations
of a Lie algebra `L`. -/
public abbrev generalizedLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieSubalgebra R (Module.End R L) :=
  LieAlgebra.gderLieSubalgebra R L

/-- Underlying submodule of `generalizedLieDerLieSubalgebra`. -/
theorem toSubmodule_generalizedLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    (generalizedLieDerLieSubalgebra R L).toSubmodule = generalizedLieDerSubmodule R L :=
  (rfl)

/-- Membership characterization for `generalizedLieDerLieSubalgebra`. -/
theorem mem_generalizedLieDerLieSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {D : Module.End R L} :
    D ∈ generalizedLieDerLieSubalgebra R L ↔ LieAlgebra.IsGeneralizedDerivation R D :=
  LieAlgebra.mem_gderLieSubalgebra_iff

/-- The Lie subalgebra $\mathrm{Ref}_a(\mathrm{GDer}(L)) \subseteq \mathrm{End}_{\mathbb{C}}(L)$
of local generalized derivations of a finite-dimensional complex Lie algebra `L`. -/
def localGeneralizedLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (generalizedLieDerLieSubalgebra ℂ L)

/-- Underlying submodule of `localGeneralizedLieDerLieSubalgebra`. -/
theorem toSubmodule_localGeneralizedLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] :
    (localGeneralizedLieDerLieSubalgebra L).toSubmodule =
      reflexiveHullSubmodule (generalizedLieDerSubmodule ℂ L) :=
  (rfl)

/-- Membership characterization for `localGeneralizedLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localGeneralizedLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {Δ : Module.End ℂ L} :
    Δ ∈ localGeneralizedLieDerLieSubalgebra L ↔
      Δ ∈ reflexiveHullSubmodule (generalizedLieDerSubmodule ℂ L) :=
  (Iff.rfl)

/-- The commutator of two quasiderivations of a Lie algebra `L` is again a quasiderivation. -/
theorem lie_mem_quasiLieDerSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D₁ D₂ : Module.End R L}
    (h₁ : D₁ ∈ quasiLieDerSubmodule R L) (h₂ : D₂ ∈ quasiLieDerSubmodule R L) :
    ⁅D₁, D₂⁆ ∈ quasiLieDerSubmodule R L :=
  (LieAlgebra.qderLieSubalgebra R L).lie_mem h₁ h₂

/-- The Lie subalgebra $\mathrm{QDer}(L) \subseteq \mathrm{End}_R(L)$ of quasiderivations
of a Lie algebra `L`. -/
public abbrev quasiLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieSubalgebra R (Module.End R L) :=
  LieAlgebra.qderLieSubalgebra R L

/-- Underlying submodule of `quasiLieDerLieSubalgebra`. -/
theorem toSubmodule_quasiLieDerLieSubalgebra (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    (quasiLieDerLieSubalgebra R L).toSubmodule = quasiLieDerSubmodule R L :=
  (rfl)

/-- Membership characterization for `quasiLieDerLieSubalgebra`. -/
theorem mem_quasiLieDerLieSubalgebra_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : Module.End R L} :
    D ∈ quasiLieDerLieSubalgebra R L ↔ IsQuasiLieDer R L D :=
  LieAlgebra.mem_qderLieSubalgebra_iff

/-- The Lie subalgebra $\mathrm{Ref}_a(\mathrm{QDer}(L)) \subseteq \mathrm{End}_{\mathbb{C}}(L)$
of local quasiderivations of a finite-dimensional complex Lie algebra `L`. -/
def localQuasiLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : LieSubalgebra ℂ (Module.End ℂ L) :=
  reflexiveHullLieSubalgebra (quasiLieDerLieSubalgebra ℂ L)

/-- Underlying submodule of `localQuasiLieDerLieSubalgebra`. -/
theorem toSubmodule_localQuasiLieDerLieSubalgebra (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] :
    (localQuasiLieDerLieSubalgebra L).toSubmodule =
      reflexiveHullSubmodule (quasiLieDerSubmodule ℂ L) :=
  (rfl)

/-- Membership characterization for `localQuasiLieDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_localQuasiLieDerLieSubalgebra_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {Δ : Module.End ℂ L} :
    Δ ∈ localQuasiLieDerLieSubalgebra L ↔
      Δ ∈ reflexiveHullSubmodule (quasiLieDerSubmodule ℂ L) :=
  (Iff.rfl)

end GeneralizedAndQuasiDerivations

end Papers.arxiv_2609_09198
