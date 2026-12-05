module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, "Semisimple derivations, rational
   slice and kernels over affine domains", arXiv:2603.19587 (v1),
   https://arxiv.org/abs/2603.19587. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.LinearAlgebra.End.LocallyFinite
public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Locally Finite and Semisimple Derivations

This module formalizes Section 2 of Luis Cid's preprint *Semisimple derivations, rational slices,
and kernels over affine domains* (`arXiv:2603.19587v1`), establishing the foundational definitions
and structural properties of locally finite and semisimple derivations on $k$-algebras and domains.
Reuses canonical shared carriers `Module.End.IsLocallyFinite`, `Derivation.localization`,
`Derivation.conjAlgEquiv`, and `Derivation.kerSubalgebra`.

## Main declarations

- `Papers.arxiv_2603_19587.IsLocallyFiniteEndo`, `Papers.arxiv_2603_19587.IsSemisimpleEndo`:
  locally finite and semisimple $k$-linear endomorphisms (`Module.End.IsLocallyFinite` and
  eigenspace direct-sum decomposition), with cyclic-span and `DirectSum.IsInternal`
  characterizations and bridge to `Module.End.IsSemisimple`.
- `Papers.arxiv_2603_19587.IsLocallyFiniteDerivation`,
  `Papers.arxiv_2603_19587.IsSemisimpleDerivation`,
  `Papers.arxiv_2603_19587.IsIntSemisimpleDerivation`: the classes $\mathrm{LFD}(B)$,
  $\mathrm{SSD}(B)$, and $\mathrm{SSD}^*(B)$.
- `Papers.arxiv_2603_19587.localization_mk'_eq`,
  `Papers.arxiv_2603_19587.existsUnique_localization`,
  `Papers.arxiv_2603_19587.existsUnique_fractionRing_localization`: unique extension of a
  $k$-derivation to localizations and fraction fields via the quotient rule.
- `Papers.arxiv_2603_19587.apply_inv_of_eigenvector`,
  `Papers.arxiv_2603_19587.apply_zpow_of_eigenvector`,
  `Papers.arxiv_2603_19587.localization_inv_of_eigenvector`,
  `Papers.arxiv_2603_19587.localization_zpow_of_eigenvector`: $D(b^{-1}) = -\lambda b^{-1}$ and
  $D(b^m) = m \lambda b^m$ ($m \in \mathbb{Z}$).
- `Papers.arxiv_2603_19587.isSemisimpleDerivation_conjAlgEquiv`,
  `Papers.arxiv_2603_19587.isSemisimpleDerivation_add`,
  `Papers.arxiv_2603_19587.isSemisimpleDerivation_smul_iff`: closure under automorphism
  conjugation, commuting sums, and invariant scalar multiplication criterion.
- `Papers.arxiv_2603_19587.range_eq_iSup_eigenspace_ne_zero`,
  `Papers.arxiv_2603_19587.range_lt_top`,
  `Papers.arxiv_2603_19587.not_surjective`: image decomposition
  $D(B) = \bigoplus_{\lambda \ne 0} B_\lambda$ and non-surjectivity $D(B) \subsetneq B$.

## Source correspondence

- Section 2 (`arXiv:2603.19587v1`):
  - Definition 2.1: `IsLocallyFiniteEndo`, `isLocallyFiniteEndo_iff_forall_finiteDimensional`,
    `IsSemisimpleEndo`, `isSemisimpleEndo_iff_isInternal`.
  - Definition 2.2: `IsLocallyFiniteDerivation`, `IsSemisimpleDerivation`,
    `IsIntSemisimpleDerivation`.
  - Remark 2.3: `IsSemisimpleEndo.isLocallyFiniteEndo`,
    `IsSemisimpleDerivation.isLocallyFiniteDerivation`.
  - Lemma 2.4: `localization_mk'_eq`, `existsUnique_localization`,
    `existsUnique_fractionRing_localization` (via `Derivation.localization`).
  - Lemma 2.5: `apply_inv_of_eigenvector`, `apply_zpow_of_eigenvector`,
    `localization_inv_of_eigenvector`, `localization_zpow_of_eigenvector`.
  - Proposition 2.6: `isSemisimpleDerivation_conjAlgEquiv`,
    `isSemisimpleDerivation_conjAlgEquiv_iff` (via `Derivation.conjAlgEquiv`).
  - Proposition 2.7: `isSemisimpleDerivation_add`.
  - Proposition 2.8: `isSemisimpleDerivation_smul_iff`.
  - Remark 2.9: `isSemisimpleDerivation_smul_of_zero`.
  - Proposition 2.11: `range_eq_iSup_eigenspace_ne_zero`, `range_lt_top`, `not_surjective`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_19587

section Endomorphisms

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A $k$-linear endomorphism $T \in \mathrm{End}_k(V)$ is *locally finite* (`IsLocallyFiniteEndo`)
in the canonical sense `Module.End.IsLocallyFinite T`. -/
def IsLocallyFiniteEndo (T : Module.End k V) : Prop :=
  Module.End.IsLocallyFinite T

/-- Explicit definitional unfolding of `IsLocallyFiniteEndo`. -/
theorem isLocallyFiniteEndo_def (T : Module.End k V) :
    IsLocallyFiniteEndo T ↔ Module.End.IsLocallyFinite T :=
  Iff.rfl

/-- Characterization of `IsLocallyFiniteEndo` via `Module.End.IsLocallyFinite`. -/
@[simp, grind =]
theorem isLocallyFiniteEndo_iff {T : Module.End k V} :
    IsLocallyFiniteEndo T ↔ Module.End.IsLocallyFinite T :=
  Iff.rfl

/-- Over a field $k$, `IsLocallyFiniteEndo T` holds if and only if for every $v \in V$, the cyclic
subspace $\mathrm{Span}_k\{T^n(v) \mid n \ge 0\}$ is finite-dimensional over $k$. -/
theorem isLocallyFiniteEndo_iff_forall_finiteDimensional {T : Module.End k V} :
    IsLocallyFiniteEndo T ↔
      ∀ v : V, FiniteDimensional k (Submodule.span k (Set.range fun n : ℕ ↦ (T ^ n) v)) := by
  rw [isLocallyFiniteEndo_iff, Module.End.isLocallyFinite_iff_forall_isEndoFinite]
  refine forall_congr' fun v ↦ ?_
  rw [PaperLib.LinearMap.isEndoFinite_iff, Submodule.fg_iff_finiteDimensional]

/-- A $k$-linear endomorphism $T \in \mathrm{End}_k(V)$ is *semisimple* (`IsSemisimpleEndo`) if $V$
is spanned by its eigenspaces $V_\mu(T) = \{v \in V \mid T(v) = \mu v\}$ (equivalently, decomposes
as their internal direct sum). -/
def IsSemisimpleEndo (T : Module.End k V) : Prop :=
  (⨆ μ : k, T.eigenspace μ) = ⊤

/-- Explicit definitional unfolding of `IsSemisimpleEndo`. -/
theorem isSemisimpleEndo_def (T : Module.End k V) :
    IsSemisimpleEndo T ↔ (⨆ μ : k, T.eigenspace μ) = ⊤ :=
  Iff.rfl

/-- Characterization of `IsSemisimpleEndo` via `DirectSum.IsInternal` of eigenspaces. -/
theorem isSemisimpleEndo_iff_isInternal [DecidableEq k] {T : Module.End k V} :
    IsSemisimpleEndo T ↔ DirectSum.IsInternal (fun μ : k ↦ T.eigenspace μ) :=
  ⟨fun htop ↦ DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      T.eigenspaces_iSupIndep htop,
    fun h ↦ h.submodule_iSup_eq_top⟩

/-- Every endomorphism satisfying `IsSemisimpleEndo T` is semisimple in the sense of
`Module.End.IsSemisimple`. -/
theorem IsSemisimpleEndo.isSemisimple {T : Module.End k V} (hT : IsSemisimpleEndo T) :
    Module.End.IsSemisimple T :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hT

private lemma pow_apply_mem_eigenspace {T : Module.End k V} {μ : k} {w : V}
    (hw : w ∈ T.eigenspace μ) (n : ℕ) : (T ^ n) w = μ ^ n • w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change T ((T ^ n) w) = μ ^ (n + 1) • w
    rw [ih, map_smul, Module.End.mem_eigenspace_iff.mp hw, smul_smul, mul_comm, ← pow_succ']

/-- Every semisimple $k$-linear endomorphism is locally finite. -/
theorem IsSemisimpleEndo.isLocallyFiniteEndo {T : Module.End k V} (hT : IsSemisimpleEndo T) :
    IsLocallyFiniteEndo T := by
  classical
  rw [isLocallyFiniteEndo_iff_forall_finiteDimensional]
  intro v
  obtain ⟨c, hc⟩ := (isSemisimpleEndo_iff_isInternal.mp hT).2 v
  have hspan_le : Submodule.span k (Set.range fun n : ℕ ↦ (T ^ n) v) ≤
      Submodule.span k ((c.support.image fun μ : k ↦ (c μ : V) : Finset V) : Set V) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← hc, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    rw [pow_apply_mem_eigenspace (c μ).2 n]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨μ, hμ, rfl⟩
  have hfin_sup : FiniteDimensional k
      (Submodule.span k ((c.support.image fun μ : k ↦ (c μ : V) : Finset V) : Set V)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Finset.finite_toSet _))
  exact Module.Finite.of_injective (Submodule.inclusion hspan_le)
    (Submodule.inclusion_injective hspan_le)

end Endomorphisms

section DerivationClasses

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- A derivation $D \in \mathrm{Der}_k(B)$ is *locally finite* (`IsLocallyFiniteDerivation`) if its
underlying $k$-linear endomorphism is locally finite. -/
def IsLocallyFiniteDerivation (D : Derivation k B B) : Prop :=
  IsLocallyFiniteEndo D.toLinearMap

/-- Explicit definitional unfolding of `IsLocallyFiniteDerivation`. -/
theorem isLocallyFiniteDerivation_def (D : Derivation k B B) :
    IsLocallyFiniteDerivation D ↔ IsLocallyFiniteEndo D.toLinearMap :=
  Iff.rfl

/-- Characterization of `IsLocallyFiniteDerivation`. -/
@[simp, grind =]
theorem isLocallyFiniteDerivation_iff {D : Derivation k B B} :
    IsLocallyFiniteDerivation D ↔ IsLocallyFiniteEndo D.toLinearMap :=
  Iff.rfl

/-- Cyclic-span finite-dimensionality characterization of `IsLocallyFiniteDerivation`. -/
theorem isLocallyFiniteDerivation_iff_forall_finiteDimensional {D : Derivation k B B} :
    IsLocallyFiniteDerivation D ↔
      ∀ b : B, FiniteDimensional k
        (Submodule.span k (Set.range fun n : ℕ ↦ (D.toLinearMap ^ n) b)) :=
  isLocallyFiniteEndo_iff_forall_finiteDimensional

/-- A derivation $D \in \mathrm{Der}_k(B)$ is *semisimple* (`IsSemisimpleDerivation`) if its
underlying $k$-linear endomorphism is semisimple. -/
def IsSemisimpleDerivation (D : Derivation k B B) : Prop :=
  IsSemisimpleEndo D.toLinearMap

/-- Explicit definitional unfolding of `IsSemisimpleDerivation`. -/
theorem isSemisimpleDerivation_def (D : Derivation k B B) :
    IsSemisimpleDerivation D ↔ IsSemisimpleEndo D.toLinearMap :=
  Iff.rfl

/-- Characterization of `IsSemisimpleDerivation`. -/
@[grind =]
theorem isSemisimpleDerivation_iff {D : Derivation k B B} :
    IsSemisimpleDerivation D ↔ IsSemisimpleEndo D.toLinearMap :=
  Iff.rfl

/-- A derivation $D \in \mathrm{Der}_k(B)$ belongs to $\mathrm{SSD}^*(B)$ if it is semisimple
and every eigenvalue of $D$ is the image of an integer in $k$. -/
def IsIntSemisimpleDerivation (D : Derivation k B B) : Prop :=
  IsSemisimpleDerivation D ∧
    ∀ μ : k, Module.End.HasEigenvalue D.toLinearMap μ → ∃ m : ℤ, (m : k) = μ

/-- Explicit definitional unfolding of `IsIntSemisimpleDerivation`. -/
theorem isIntSemisimpleDerivation_def (D : Derivation k B B) :
    IsIntSemisimpleDerivation D ↔
      IsSemisimpleDerivation D ∧
        ∀ μ : k, Module.End.HasEigenvalue D.toLinearMap μ → ∃ m : ℤ, (m : k) = μ :=
  Iff.rfl

/-- Characterization of `IsIntSemisimpleDerivation`. -/
@[simp, grind =]
theorem isIntSemisimpleDerivation_iff {D : Derivation k B B} :
    IsIntSemisimpleDerivation D ↔
      IsSemisimpleDerivation D ∧
        ∀ μ : k, Module.End.HasEigenvalue D.toLinearMap μ → ∃ m : ℤ, (m : k) = μ :=
  Iff.rfl

/-- Every derivation in $\mathrm{SSD}^*(B)$ is semisimple. -/
theorem IsIntSemisimpleDerivation.isSemisimpleDerivation {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) : IsSemisimpleDerivation D :=
  hD.1

/-- Every semisimple derivation is locally finite. -/
theorem IsSemisimpleDerivation.isLocallyFiniteDerivation {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) : IsLocallyFiniteDerivation D :=
  hD.isLocallyFiniteEndo

end DerivationClasses

section LocalizationExtension

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- Quotient rule for `D.localization S T` in the exact numerator-order form
$D(b/s) = (D(b)s - bD(s))/s^2$. -/
theorem localization_mk'_eq (S : Submonoid B) (T : Type*) [CommRing T] [Algebra k T]
    [Algebra B T] [IsScalarTower k B T] [IsLocalization S T] (D : Derivation k B B)
    (b : B) (s : S) :
    D.localization S T (IsLocalization.mk' T b s) =
      IsLocalization.mk' T (D b * s - b * D s) (s * s) := by
  rw [Derivation.localization_mk', sq, mul_comm (s : B) (D b)]

/-- Existence and uniqueness of the extension of $D \in \mathrm{Der}_k(B)$ to any localization $T$
of $B$ at $S$. -/
theorem existsUnique_localization (S : Submonoid B) (T : Type*) [CommRing T] [Algebra k T]
    [Algebra B T] [IsScalarTower k B T] [IsLocalization S T] (D : Derivation k B B) :
    ∃! D' : Derivation k T T, ∀ b : B, D' (algebraMap B T b) = algebraMap B T (D b) :=
  ⟨D.localization S T, D.localization_algebraMap S T, fun _ hE ↦ D.localization_unique S T hE⟩

/-- Existence and uniqueness of the extension of $D \in \mathrm{Der}_k(B)$ to the field of
fractions $K$ of a commutative ring $B$. -/
theorem existsUnique_fractionRing_localization (K : Type*) [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] (D : Derivation k B B) :
    ∃! D' : Derivation k K K, ∀ b : B, D' (algebraMap B K b) = algebraMap B K (D b) :=
  existsUnique_localization (nonZeroDivisors B) K D

/-- Derivative of the inverse of a nonzero semi-invariant in a field $K$: if $D(b) = \lambda b$
with $b \ne 0$, then $D(b^{-1}) = -\lambda b^{-1}$. -/
theorem apply_inv_of_eigenvector {K : Type*} [Field K] [Algebra k K] (D : Derivation k K K)
    {b : K} (hb : b ≠ 0) {μ : k} (hDb : D b = μ • b) :
    D b⁻¹ = (-μ) • b⁻¹ := by
  have h1 : D (b * b⁻¹) = 0 := by rw [mul_inv_cancel₀ hb, D.map_one_eq_zero]
  rw [D.leibniz, hDb, smul_eq_mul, smul_eq_mul, Algebra.smul_def] at h1
  have h2 : b * (D b⁻¹ + algebraMap k K μ * b⁻¹) = 0 := by
    calc
      b * (D b⁻¹ + algebraMap k K μ * b⁻¹)
        = b * D b⁻¹ + b⁻¹ * (algebraMap k K μ * b) := by ring
      _ = 0 := h1
  have h3 : D b⁻¹ + algebraMap k K μ * b⁻¹ = 0 := (mul_eq_zero.mp h2).resolve_left hb
  rw [neg_smul, Algebra.smul_def]
  exact eq_neg_of_add_eq_zero_left h3

/-- Derivative of integer powers of a nonzero semi-invariant in a field $K$: if $D(b) = \lambda b$
with $b \ne 0$, then $D(b^m) = (m \lambda) b^m$ for every $m \in \mathbb{Z}$. -/
theorem apply_zpow_of_eigenvector {K : Type*} [Field K] [Algebra k K] (D : Derivation k K K)
    {b : K} (hb : b ≠ 0) {μ : k} (hDb : D b = μ • b) (m : ℤ) :
    D (b ^ m) = ((m : k) * μ) • b ^ m := by
  have hnat : ∀ n : ℕ, D (b ^ n) = ((n : k) * μ) • b ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, D.leibniz, ih, hDb, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
        Algebra.smul_def, Algebra.smul_def]
      push_cast
      ring
  cases m with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, apply_inv_of_eigenvector D (pow_ne_zero (n + 1) hb) (hnat (n + 1))]
    push_cast
    ring_nf

/-- Specialization of the inverse formula to a nonzero semi-invariant $b \in B$ viewed inside a
fraction field $K$ of $B$. -/
theorem localization_inv_of_eigenvector {K : Type*} [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] (D : Derivation k B B)
    {b : B} (hb : b ≠ 0) {μ : k} (hDb : D b = μ • b) :
    D.localization (nonZeroDivisors B) K (algebraMap B K b)⁻¹ =
      (-μ) • (algebraMap B K b)⁻¹ := by
  refine apply_inv_of_eigenvector (D.localization (nonZeroDivisors B) K) ?_ ?_
  · exact (map_ne_zero_iff (algebraMap B K) (IsFractionRing.injective B K)).mpr hb
  · rw [Derivation.localization_algebraMap, hDb, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k B K, ← Algebra.smul_def]

/-- Specialization of the integer-power formula to a nonzero semi-invariant $b \in B$ viewed inside
a fraction field $K$ of $B$. -/
theorem localization_zpow_of_eigenvector {K : Type*} [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] (D : Derivation k B B)
    {b : B} (hb : b ≠ 0) {μ : k} (hDb : D b = μ • b) (m : ℤ) :
    D.localization (nonZeroDivisors B) K ((algebraMap B K b) ^ m) =
      ((m : k) * μ) • (algebraMap B K b) ^ m := by
  refine apply_zpow_of_eigenvector (D.localization (nonZeroDivisors B) K) ?_ ?_ m
  · exact (map_ne_zero_iff (algebraMap B K) (IsFractionRing.injective B K)).mpr hb
  · rw [Derivation.localization_algebraMap, hDb, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k B K, ← Algebra.smul_def]

end LocalizationExtension

section ConjugationAndSum

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- Conjugation by a $k$-algebra automorphism preserves semisimplicity of derivations. -/
theorem isSemisimpleDerivation_conjAlgEquiv (φ : B ≃ₐ[k] B) {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    IsSemisimpleDerivation (D.conjAlgEquiv φ) := by
  rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def, eq_top_iff]
  rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def] at hD
  rintro b -
  have hmem : φ.symm b ∈ ⨆ μ : k, Module.End.eigenspace D.toLinearMap μ := by
    rw [hD]
    trivial
  have hmap : ∀ x ∈ ⨆ μ : k, Module.End.eigenspace D.toLinearMap μ,
      φ x ∈ ⨆ μ : k, Module.End.eigenspace (D.conjAlgEquiv φ).toLinearMap μ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem μ y hy =>
      refine Submodule.mem_iSup_of_mem μ ?_
      have hy' : D y = μ • y := Module.End.mem_eigenspace_iff.mp hy
      rw [Module.End.mem_eigenspace_iff]
      change D.conjAlgEquiv φ (φ y) = μ • φ y
      rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_apply_apply, hy', map_smul]
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
  simpa using hmap (φ.symm b) hmem

/-- Conjugation by a $k$-algebra automorphism preserves and reflects semisimplicity. -/
@[simp]
theorem isSemisimpleDerivation_conjAlgEquiv_iff (φ : B ≃ₐ[k] B) (D : Derivation k B B) :
    IsSemisimpleDerivation (D.conjAlgEquiv φ) ↔ IsSemisimpleDerivation D := by
  refine ⟨fun h ↦ ?_, isSemisimpleDerivation_conjAlgEquiv φ⟩
  have heq : (D.conjAlgEquiv φ).conjAlgEquiv φ.symm = D := by
    ext b
    simp
  rw [← heq]
  exact isSemisimpleDerivation_conjAlgEquiv φ.symm h

/-- The sum of two commuting semisimple derivations is semisimple. -/
theorem isSemisimpleDerivation_add {D₁ D₂ : Derivation k B B}
    (hD₁ : IsSemisimpleDerivation D₁) (hD₂ : IsSemisimpleDerivation D₂)
    (hcomm : Commute D₁.toLinearMap D₂.toLinearMap) :
    IsSemisimpleDerivation (D₁ + D₂) := by
  classical
  rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def] at hD₁ hD₂ ⊢
  rw [eq_top_iff]
  rintro b -
  have hb₁ : b ∈ ⨆ μ : k, Module.End.eigenspace D₁.toLinearMap μ := by rw [hD₁]; trivial
  induction hb₁ using Submodule.iSup_induction' with
  | mem μ x hx =>
    have hInt₂ := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep D₂.toLinearMap) hD₂
    obtain ⟨c, hc⟩ := hInt₂.2 x
    let φ : ∀ ν : k,
        Module.End.eigenspace D₂.toLinearMap ν →ₗ[k]
          Module.End.eigenspace D₂.toLinearMap ν := fun ν ↦
      { toFun := fun y ↦
          ⟨D₁ (y : B) - μ • (y : B), by
            refine Submodule.sub_mem _ ?_
              ((Module.End.eigenspace D₂.toLinearMap ν).smul_mem μ y.2)
            have hy₂ : D₂ (y : B) = ν • (y : B) := Module.End.mem_eigenspace_iff.mp y.2
            have hcomm_apply : D₁ (D₂ (y : B)) = D₂ (D₁ (y : B)) :=
              LinearMap.congr_fun hcomm (y : B)
            rw [Module.End.mem_eigenspace_iff]
            change D₂ (D₁ (y : B)) = ν • D₁ (y : B)
            rw [← hcomm_apply, hy₂, Derivation.map_smul]⟩
        map_add' := fun y z ↦ Subtype.ext (by
          change D₁ ((y : B) + (z : B)) - μ • ((y : B) + (z : B)) =
            (D₁ (y : B) - μ • (y : B)) + (D₁ (z : B) - μ • (z : B))
          rw [map_add, smul_add]
          abel)
        map_smul' := fun r y ↦ Subtype.ext (by
          change D₁ (r • (y : B)) - μ • (r • (y : B)) = r • (D₁ (y : B) - μ • (y : B))
          rw [Derivation.map_smul, smul_sub, smul_comm r μ]) }
    have hsum : ∑ ν ∈ c.support, (c ν : B) = x := by
      simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using hc
    have hsub : (DirectSum.lmap φ c).support ⊆ c.support := by
      intro ν hν
      rw [DFinsupp.mem_support_iff] at hν ⊢
      intro hc0
      apply hν
      simp [DirectSum.lmap_apply, hc0]
    have hcoe_map :
        DirectSum.coeAddMonoidHom (Module.End.eigenspace D₂.toLinearMap)
          (DirectSum.lmap φ c) = 0 := by
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum,
        Finset.sum_subset hsub (fun ν _ hν ↦ by simp [DFinsupp.notMem_support_iff.mp hν])]
      calc
        ∑ ν ∈ c.support, ((DirectSum.lmap φ c ν : Module.End.eigenspace D₂.toLinearMap ν) : B)
          = ∑ ν ∈ c.support, (D₁ (c ν : B) - μ • (c ν : B)) := rfl
        _ = (∑ ν ∈ c.support, D₁ (c ν : B)) - ∑ ν ∈ c.support, μ • (c ν : B) :=
            Finset.sum_sub_distrib (fun ν ↦ D₁ (c ν : B)) (fun ν ↦ μ • (c ν : B))
        _ = D₁ (∑ ν ∈ c.support, (c ν : B)) - μ • (∑ ν ∈ c.support, (c ν : B)) := by
            rw [map_sum, Finset.smul_sum]
        _ = D₁ x - μ • x := by rw [hsum]
        _ = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hx)
    have hzero : DirectSum.lmap φ c = 0 :=
      hInt₂.1 (hcoe_map.trans (map_zero _).symm)
    have hEach : ∀ ν ∈ c.support, D₁ (c ν : B) = μ • (c ν : B) := by
      intro ν _
      have hν' := congrArg Subtype.val (DFunLike.congr_fun hzero ν)
      exact sub_eq_zero.mp hν'
    rw [← hsum]
    refine Submodule.sum_mem _ fun ν hν ↦ ?_
    refine Submodule.mem_iSup_of_mem (μ + ν) ?_
    have hν₂ : D₂ (c ν : B) = ν • (c ν : B) := Module.End.mem_eigenspace_iff.mp (c ν).2
    rw [Module.End.mem_eigenspace_iff]
    change D₁ (c ν : B) + D₂ (c ν : B) = (μ + ν) • (c ν : B)
    rw [hEach ν hν, hν₂, add_smul]
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy

end ConjugationAndSum

section ScalarMultipleAndRange

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

private lemma smul_derivation_iterate_eigenvector {D : Derivation k B B} {a b : B}
    (ha : D a = 0) {μ : k} (hb : D b = μ • b) (n : ℕ) :
    (((a • D).toLinearMap) ^ n) b = (μ ^ n) • (a ^ n * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (a • D) (((a • D).toLinearMap ^ n) b) = (μ ^ (n + 1)) • (a ^ (n + 1) * b)
    rw [ih, Derivation.map_smul, smul_apply]
    have hDan : ∀ k : ℕ, D (a ^ k) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm => rw [pow_succ, D.leibniz, ihm, ha, smul_zero, smul_zero, add_zero]
    rw [D.leibniz, hDan n, hb, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]
    push_cast
    ring

/-- If $0 \ne D \in \mathrm{SSD}(B)$ over an algebraically closed field $k$ and
$a \in \ker(D)$ in a $k$-domain $B$, then $aD \in \mathrm{SSD}(B)$ if and only if $a \in k$. -/
theorem isSemisimpleDerivation_smul_iff [IsAlgClosed k] [IsDomain B]
    {D : Derivation k B B} (hD0 : D ≠ 0) (hD : IsSemisimpleDerivation D)
    {a : B} (ha : a ∈ D.kerSubalgebra) :
    IsSemisimpleDerivation (a • D) ↔ a ∈ Set.range (algebraMap k B) := by
  rw [Derivation.mem_kerSubalgebra_iff] at ha
  constructor
  · intro haD
    have hex : ∃ μ : k, μ ≠ 0 ∧ ∃ b : B, b ≠ 0 ∧ D b = μ • b := by
      by_contra hnone
      push Not at hnone
      apply hD0
      ext x
      have hx : x ∈ ⨆ μ : k, Module.End.eigenspace D.toLinearMap μ := by
        rw [(isSemisimpleEndo_def D.toLinearMap).mp hD]
        trivial
      induction hx using Submodule.iSup_induction' with
      | mem μ y hy =>
        by_cases hμ : μ = 0
        · subst hμ
          simpa using Module.End.mem_eigenspace_iff.mp hy
        · by_cases hy0 : y = 0
          · simp [hy0]
          · exact False.elim (hnone μ hμ y hy0 (Module.End.mem_eigenspace_iff.mp hy))
      | zero => simp
      | add x y _ _ ihx ihy => simp [ihx, ihy]
    obtain ⟨μ, hμ0, b, hb0, hDb⟩ := hex
    have hfin : FiniteDimensional k
        (Submodule.span k (Set.range fun n : ℕ ↦ (((a • D).toLinearMap) ^ n) b)) :=
      isLocallyFiniteDerivation_iff_forall_finiteDimensional.mp haD.isLocallyFiniteDerivation b
    let mulB : B →ₗ[k] B := LinearMap.mulRight k b
    have hmul_inj : Function.Injective mulB := fun x y hxy ↦ mul_right_cancel₀ hb0 hxy
    have hmap_le : (Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)).map mulB ≤
        Submodule.span k (Set.range fun n : ℕ ↦ (((a • D).toLinearMap) ^ n) b) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨n, rfl⟩
      have hterm : mulB (a ^ n) = (μ⁻¹ ^ n) • (((a • D).toLinearMap) ^ n) b := by
        rw [smul_derivation_iterate_eigenvector ha hDb n, smul_smul, ← mul_pow,
          inv_mul_cancel₀ hμ0, one_pow, one_smul]
        rfl
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    have hfin_map : FiniteDimensional k
        ((Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)).map mulB) :=
      Module.Finite.of_injective (Submodule.inclusion hmap_le)
        (Submodule.inclusion_injective hmap_le)
    have hfg_map : ((Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)).map mulB).FG :=
      (Submodule.fg_iff_finiteDimensional _).mpr hfin_map
    have hfg_span : (Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)).FG :=
      Submodule.fg_of_fg_map_injective mulB hmul_inj hfg_map
    have hfin_span : FiniteDimensional k (Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)) :=
      (Submodule.fg_iff_finiteDimensional _).mp hfg_span
    have hadj_le : Subalgebra.toSubmodule (Algebra.adjoin k ({a} : Set B)) ≤
        Submodule.span k (Set.range fun n : ℕ ↦ a ^ n) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      rintro _ ⟨p, rfl⟩
      change Polynomial.aeval a p ∈ Submodule.span k (Set.range fun n : ℕ ↦ a ^ n)
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hadj_fd : FiniteDimensional k (Algebra.adjoin k ({a} : Set B)) :=
      Subalgebra.finiteDimensional_toSubmodule.mp
        (Module.Finite.of_injective (Submodule.inclusion hadj_le)
          (Submodule.inclusion_injective hadj_le))
    have hfg_adj : (Subalgebra.toSubmodule (Algebra.adjoin k ({a} : Set B))).FG :=
      (Submodule.fg_iff_finiteDimensional _).mpr hadj_fd
    have ha_int : IsIntegral k a :=
      IsIntegral.of_mem_of_fg (Algebra.adjoin k ({a} : Set B)) hfg_adj a
        (Algebra.self_mem_adjoin_singleton k a)
    have hirr : Irreducible (minpoly k a) := minpoly.irreducible ha_int
    have hdeg1 : (minpoly k a).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k hirr
    have hnat1 : (minpoly k a).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg1
    exact minpoly.natDegree_eq_one_iff.mp hnat1
  · rintro ⟨c, rfl⟩
    rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def, eq_top_iff]
    rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def] at hD
    rintro b -
    have hb : b ∈ ⨆ μ : k, Module.End.eigenspace D.toLinearMap μ := by rw [hD]; trivial
    induction hb using Submodule.iSup_induction' with
    | mem μ x hx =>
      refine Submodule.mem_iSup_of_mem (c * μ) ?_
      have hx' : D x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      rw [Module.End.mem_eigenspace_iff]
      change (algebraMap k B c • D) x = (c * μ) • x
      rw [smul_apply, hx', smul_eq_mul, ← Algebra.smul_def, smul_smul]
    | zero => exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy

/-- When $D = 0$, $aD = 0$ is semisimple for every $a \in B$, showing that $D \ne 0$ in
`isSemisimpleDerivation_smul_iff` is necessary. -/
theorem isSemisimpleDerivation_smul_of_zero {D : Derivation k B B} (hD0 : D = 0) (a : B) :
    IsSemisimpleDerivation (a • D) := by
  subst hD0
  rw [smul_zero, isSemisimpleDerivation_iff, isSemisimpleEndo_def, eq_top_iff]
  intro b _
  refine Submodule.mem_iSup_of_mem 0 ?_
  simp

/-- For a semisimple derivation $D \in \mathrm{SSD}(B)$, the image $D(B)$ is the direct sum of all
eigenspaces with nonzero eigenvalues. -/
theorem range_eq_iSup_eigenspace_ne_zero {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    LinearMap.range D.toLinearMap =
      ⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D.toLinearMap μ := by
  rw [isSemisimpleDerivation_iff, isSemisimpleEndo_def] at hD
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, rfl⟩
    have hb : b ∈ ⨆ μ : k, Module.End.eigenspace D.toLinearMap μ := by rw [hD]; trivial
    induction hb using Submodule.iSup_induction' with
    | mem μ x hx =>
      have hx' : D x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      by_cases hμ : μ = 0
      · subst hμ
        have hx0 : D x = 0 := by simpa using hx'
        change D x ∈ _
        rw [hx0]
        exact Submodule.zero_mem _
      · refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
        change D x ∈ Module.End.eigenspace D.toLinearMap μ
        rw [hx']
        exact (Module.End.eigenspace D.toLinearMap μ).smul_mem μ hx
    | zero =>
      change D 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
      change D (x + y) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
  · refine iSup₂_le fun μ hμ x hx ↦ ?_
    refine ⟨μ⁻¹ • x, ?_⟩
    have hx' : D x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    change D (μ⁻¹ • x) = x
    rw [Derivation.map_smul, hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- Every semisimple derivation on a nontrivial $k$-algebra $B$ fails to have full range:
$D(B) \subsetneq B$. -/
theorem range_lt_top [Nontrivial B] {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    LinearMap.range D.toLinearMap < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have h1 : (1 : B) ∈ LinearMap.range D.toLinearMap := by rw [htop]; trivial
  rw [range_eq_iSup_eigenspace_ne_zero hD] at h1
  have h1_zero : (1 : B) ∈ Module.End.eigenspace D.toLinearMap 0 := by
    rw [Module.End.mem_eigenspace_iff]
    simp
  have hind := Module.End.eigenspaces_iSupIndep D.toLinearMap
  have hdisj : Disjoint (Module.End.eigenspace D.toLinearMap 0)
      (⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D.toLinearMap μ) := by
    have hbi : (⨆ (μ : k) (_ : μ ≠ 0), Module.End.eigenspace D.toLinearMap μ) =
        ⨆ (μ ∈ ({(0 : k)}ᶜ : Set k)), Module.End.eigenspace D.toLinearMap μ := by
      simp [Set.mem_compl_iff]
    rw [hbi]
    exact hind.disjoint_biSup (Set.notMem_compl_iff.mpr rfl)
  have h10 : (1 : B) = 0 := Submodule.disjoint_def.mp hdisj 1 h1_zero h1
  exact one_ne_zero h10

/-- Every semisimple derivation on a nontrivial $k$-algebra $B$ is not surjective. -/
theorem not_surjective [Nontrivial B] {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    ¬ Function.Surjective D := by
  intro hsurj
  exact (range_lt_top hD).ne (LinearMap.range_eq_top.mpr hsurj)

end ScalarMultipleAndRange

end Papers.arxiv_2603_19587
