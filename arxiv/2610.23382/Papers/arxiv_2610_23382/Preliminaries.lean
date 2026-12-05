module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev,
   Zarina Shermatova, "Quasi-derivations of the (extended) Schrödinger--Witt algebras",
   arXiv:2610.23382, https://arxiv.org/abs/2610.23382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_23382/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Functional Equations for Schrödinger--Witt Algebras

This module formalizes the general Lie-algebraic preliminaries and integer functional equations for
the study of quasi-derivations, $\delta$-derivations, $\delta$-biderivations, and transposed
$\delta$-Poisson structures on the (extended) Schrödinger--Witt algebras in Lean with standard
axioms:

1. **Quasi-derivations and central maps**: `IsQuasiDerivationWith`, `IsQuasiDerivation`,
   `quasiDerivationSubmodule`, `IsCentralMap`, `centralMapSubmodule`, and `centralMapLinearEquiv`.
2. **Derivations and $\delta$-derivation bridges**: `derivationEndSubmodule`, `derivationEndEquiv`,
   `innerDerivationEndSubmodule`, and bridges connecting `LieDerivation`, `LieAlgebra.ad`, and
   nonzero-scalar `LieAlgebra.IsDeltaDerivation` to `IsQuasiDerivationWith`.
3. **$\delta$-Biderivations and vanishing criteria**: `IsDeltaBiderivation`, `IsLieBiderivation`,
   `deltaBiderivationSubmodule`, slice characterization via `LieAlgebra.IsDeltaDerivation`, inner
   biderivations `isLieBiderivation_smul_ad`, and vanishing criteria when
   `LieAlgebra.deltaDerivationSubmodule` is trivial or spanned by `LinearMap.id`.
4. **Transposed $\delta$-Poisson structures**: `IsTransposedDeltaPoissonMul`,
   `IsTrivialTransposedDeltaPoissonMul`, equivalence with `LieAlgebra.IsTransposedPoissonMul` at
   $\delta = \frac{1}{2}$, and the bridge to $\delta$-biderivations.
5. **Perfect and graded Lie algebras**: uniqueness and linearity of the associated map `assocMap`
   on perfect Lie algebras, `IsHomogeneousLinearMap`, pointwise finite decomposition into
   `LieAlgebra.gradeProj` components, preservation of quasi-derivations, $\delta$-derivations, and
   quasicentroid maps (`IsLieQuasiCentroid`) under homogeneous projections, and homogeneity of the
   associated map on graded perfect Lie algebras.
6. **Finite differences and functional equations**: characterizations of vanishing second and third
   differences on $\mathbb{Z} \to \mathbb{C}$ (`secondDiff_eq_zero_iff`, `thirdDiff_eq_zero_iff`)
   and complete solutions of the three Witt-action functional equations (`witt_functional_eq`,
   `half_functional_eq`, `zero_functional_eq`).

## Main declarations

* `Papers.arxiv_2610_23382.IsQuasiDerivationWith`,
  `Papers.arxiv_2610_23382.IsQuasiDerivation`,
  `Papers.arxiv_2610_23382.quasiDerivationSubmodule`,
  `Papers.arxiv_2610_23382.IsCentralMap`,
  `Papers.arxiv_2610_23382.centralMapSubmodule`,
  `Papers.arxiv_2610_23382.centralMapLinearEquiv`.
* `Papers.arxiv_2610_23382.derivationEndSubmodule`,
  `Papers.arxiv_2610_23382.derivationEndEquiv`,
  `Papers.arxiv_2610_23382.innerDerivationEndSubmodule`,
  `Papers.arxiv_2610_23382.isQuasiDerivationWith_of_isDeltaDerivation`,
  `Papers.arxiv_2610_23382.isDeltaDerivation_iff_isQuasiDerivationWith_inv_smul`.
* `Papers.arxiv_2610_23382.IsDeltaBiderivation`,
  `Papers.arxiv_2610_23382.IsLieBiderivation`,
  `Papers.arxiv_2610_23382.deltaBiderivationSubmodule`,
  `Papers.arxiv_2610_23382.IsDeltaBiderivation.eq_zero_of_deltaDerivationSubmodule_eq_bot`,
  `Papers.arxiv_2610_23382.IsDeltaBiderivation.eq_zero_of_deltaDerivationSubmodule_le_span_id`.
* `Papers.arxiv_2610_23382.IsTransposedDeltaPoissonMul`,
  `Papers.arxiv_2610_23382.IsTrivialTransposedDeltaPoissonMul`,
  `Papers.arxiv_2610_23382.isTransposedDeltaPoissonMul_inv_two_iff`,
  `Papers.arxiv_2610_23382.IsTransposedDeltaPoissonMul.isDeltaBiderivation`,
  `Papers.arxiv_2610_23382.isDeltaBiderivation_half_of_isTransposedPoissonMul`.
* `Papers.arxiv_2610_23382.IsQuasiDerivationWith.unique`,
  `Papers.arxiv_2610_23382.assocMap`,
  `Papers.arxiv_2610_23382.IsHomogeneousLinearMap`,
  `Papers.arxiv_2610_23382.exists_finset_sum_gradeProj_apply`,
  `Papers.arxiv_2610_23382.finsum_gradeProj_apply`,
  `Papers.arxiv_2610_23382.IsQuasiDerivationWith.gradeProj`,
  `Papers.arxiv_2610_23382.IsQuasiDerivationWith.isHomogeneousLinearMap_right`,
  `Papers.arxiv_2610_23382.IsLieQuasiCentroid`,
  `Papers.arxiv_2610_23382.IsLieQuasiCentroid.gradeProj`.
* `Papers.arxiv_2610_23382.secondDiff_eq_zero_iff`,
  `Papers.arxiv_2610_23382.thirdDiff_eq_zero_iff`,
  `Papers.arxiv_2610_23382.witt_functional_eq`,
  `Papers.arxiv_2610_23382.half_functional_eq`,
  `Papers.arxiv_2610_23382.zero_functional_eq`.

## Source correspondence

* Section 1:
  - Definition 1 — `IsQuasiDerivationWith`, `IsQuasiDerivation`,
    `quasiDerivationSubmodule`, `IsCentralMap`, `centralMapSubmodule`, `centralMapLinearEquiv`.
  - Definition 2 — `LieAlgebra.IsDeltaDerivation`,
    `LieAlgebra.deltaDerivationSubmodule`, `derivationEndSubmodule`, `derivationEndEquiv`,
    `innerDerivationEndSubmodule`.
  - Definition 3 — `IsDeltaBiderivation`, `IsLieBiderivation`,
    `deltaBiderivationSubmodule`, `isDeltaBiderivation_iff_isDeltaDerivation`,
    `isLieBiderivation_smul_ad`.
  - Definition 4 & Lemma 5 —
    `IsTransposedDeltaPoissonMul`, `IsTrivialTransposedDeltaPoissonMul`,
    `isTransposedDeltaPoissonMul_half_iff`, `isTransposedDeltaPoissonMul_inv_two_iff`,
    `IsTransposedDeltaPoissonMul.isDeltaBiderivation`,
    `isDeltaBiderivation_half_of_isTransposedPoissonMul`.
  - Lemma 6 — `IsQuasiDerivationWith.unique`, `assocMap`,
    `isQuasiDerivationWith_assocMap`, `assocMap_eq_iff`, `assocMap_of_isCentralMap`,
    `isDeltaDerivation_one_iff_assocMap_eq`.
  - Graded components & Lemma 7 — `IsHomogeneousLinearMap`,
    `gradeProj_eq_self_iff_isHomogeneousLinearMap`, `exists_finset_sum_gradeProj_apply`,
    `finsum_gradeProj_apply`, `IsQuasiDerivationWith.gradeProj`, `IsQuasiDerivation.gradeProj`,
    `IsDeltaDerivation.gradeProj`, `IsQuasiDerivationWith.isHomogeneousLinearMap_right`,
    `IsLieQuasiCentroid`, `IsLieQuasiCentroid.gradeProj`.
* Subsection 2.1:
  - Finite-difference preliminaries — `secondDiff_eq_zero_iff`, `thirdDiff_eq_zero_iff`.
  - Lemma 12 — `witt_functional_eq`.
  - Lemma 13 — `half_functional_eq`.
  - Lemma 14 — `zero_functional_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Quasi-derivations and central maps -/

section QuasiDerivations

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear map `D : L →ₗ[R] L` is a *quasi-derivation with associated map* `D' : L →ₗ[R] L` if
`⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆` for all `x, y : L`. -/
def IsQuasiDerivationWith (D D' : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆

/-- Definitional unfolding of `IsQuasiDerivationWith`. -/
theorem isQuasiDerivationWith_def (D D' : L →ₗ[R] L) :
    IsQuasiDerivationWith D D' = (∀ x y : L, ⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆) := rfl

/-- Characterization of `IsQuasiDerivationWith`. -/
@[simp, grind =]
theorem isQuasiDerivationWith_iff {D D' : L →ₗ[R] L} :
    IsQuasiDerivationWith D D' ↔ ∀ x y : L, ⁅D x, y⁆ + ⁅x, D y⁆ = D' ⁅x, y⁆ := Iff.rfl

/-- Evaluate the associated map `D'` on a Lie bracket `⁅x, y⁆`. -/
theorem IsQuasiDerivationWith.map_lie {D D' : L →ₗ[R] L} (hD : IsQuasiDerivationWith D D')
    (x y : L) : D' ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ :=
  (hD x y).symm

/-- The zero endomorphism is a quasi-derivation with associated map `0`. -/
theorem isQuasiDerivationWith_zero :
    IsQuasiDerivationWith (0 : L →ₗ[R] L) (0 : L →ₗ[R] L) :=
  fun _ _ ↦ by simp

/-- Closure of `IsQuasiDerivationWith` under addition. -/
theorem IsQuasiDerivationWith.add {D₁ D₁' D₂ D₂' : L →ₗ[R] L}
    (h₁ : IsQuasiDerivationWith D₁ D₁') (h₂ : IsQuasiDerivationWith D₂ D₂') :
    IsQuasiDerivationWith (D₁ + D₂) (D₁' + D₂') := fun x y ↦ by
  simp only [LinearMap.add_apply, add_lie, lie_add, ← h₁ x y, ← h₂ x y]
  abel

/-- Closure of `IsQuasiDerivationWith` under negation. -/
theorem IsQuasiDerivationWith.neg {D D' : L →ₗ[R] L} (hD : IsQuasiDerivationWith D D') :
    IsQuasiDerivationWith (-D) (-D') := fun x y ↦ by
  simp only [LinearMap.neg_apply, neg_lie, lie_neg, ← neg_add, hD x y]

/-- Closure of `IsQuasiDerivationWith` under subtraction. -/
theorem IsQuasiDerivationWith.sub {D₁ D₁' D₂ D₂' : L →ₗ[R] L}
    (h₁ : IsQuasiDerivationWith D₁ D₁') (h₂ : IsQuasiDerivationWith D₂ D₂') :
    IsQuasiDerivationWith (D₁ - D₂) (D₁' - D₂') := fun x y ↦ by
  simp only [LinearMap.sub_apply, sub_lie, lie_sub, ← h₁ x y, ← h₂ x y]
  abel

/-- Closure of `IsQuasiDerivationWith` under scalar multiplication. -/
theorem IsQuasiDerivationWith.smul (r : R) {D D' : L →ₗ[R] L}
    (hD : IsQuasiDerivationWith D D') :
    IsQuasiDerivationWith (r • D) (r • D') := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_lie, lie_smul, ← smul_add, hD x y]

/-- The identity map is a quasi-derivation with associated map `(2 : R) • LinearMap.id`. -/
theorem isQuasiDerivationWith_id :
    IsQuasiDerivationWith (LinearMap.id : L →ₗ[R] L) ((2 : R) • (LinearMap.id : L →ₗ[R] L)) :=
  fun x y ↦ by simp [two_smul]

/-- Any scalar multiple `c • LinearMap.id` is a quasi-derivation with associated map
`((2 : R) * c) • LinearMap.id`. -/
theorem isQuasiDerivationWith_smul_id (c : R) :
    IsQuasiDerivationWith (c • (LinearMap.id : L →ₗ[R] L))
      (((2 : R) * c) • (LinearMap.id : L →ₗ[R] L)) := by
  simpa only [smul_smul, mul_comm c (2 : R)] using
    (isQuasiDerivationWith_id (R := R) (L := L)).smul c

/-- A linear map `D : L →ₗ[R] L` is a *quasi-derivation* if there exists an associated linear map
`D' : L →ₗ[R] L` satisfying `IsQuasiDerivationWith D D'`. -/
def IsQuasiDerivation (D : L →ₗ[R] L) : Prop :=
  ∃ D' : L →ₗ[R] L, IsQuasiDerivationWith D D'

/-- Definitional unfolding of `IsQuasiDerivation`. -/
theorem isQuasiDerivation_def (D : L →ₗ[R] L) :
    IsQuasiDerivation D = (∃ D' : L →ₗ[R] L, IsQuasiDerivationWith D D') := rfl

/-- Characterization of `IsQuasiDerivation`. -/
@[simp, grind =]
theorem isQuasiDerivation_iff {D : L →ₗ[R] L} :
    IsQuasiDerivation D ↔ ∃ D' : L →ₗ[R] L, IsQuasiDerivationWith D D' := Iff.rfl

/-- Forget the specific associated map of `IsQuasiDerivationWith`. -/
theorem IsQuasiDerivationWith.isQuasiDerivation {D D' : L →ₗ[R] L}
    (hD : IsQuasiDerivationWith D D') : IsQuasiDerivation D :=
  ⟨D', hD⟩

/-- The zero endomorphism is a quasi-derivation. -/
theorem isQuasiDerivation_zero : IsQuasiDerivation (0 : L →ₗ[R] L) :=
  ⟨0, isQuasiDerivationWith_zero⟩

/-- Closure of `IsQuasiDerivation` under addition. -/
theorem IsQuasiDerivation.add {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsQuasiDerivation D₁) (h₂ : IsQuasiDerivation D₂) :
    IsQuasiDerivation (D₁ + D₂) := by
  rcases h₁ with ⟨D₁', h₁⟩
  rcases h₂ with ⟨D₂', h₂⟩
  exact ⟨D₁' + D₂', h₁.add h₂⟩

/-- Closure of `IsQuasiDerivation` under negation. -/
theorem IsQuasiDerivation.neg {D : L →ₗ[R] L} (hD : IsQuasiDerivation D) :
    IsQuasiDerivation (-D) := by
  rcases hD with ⟨D', hD⟩
  exact ⟨-D', hD.neg⟩

/-- Closure of `IsQuasiDerivation` under subtraction. -/
theorem IsQuasiDerivation.sub {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsQuasiDerivation D₁) (h₂ : IsQuasiDerivation D₂) :
    IsQuasiDerivation (D₁ - D₂) := by
  rcases h₁ with ⟨D₁', h₁⟩
  rcases h₂ with ⟨D₂', h₂⟩
  exact ⟨D₁' - D₂', h₁.sub h₂⟩

/-- Closure of `IsQuasiDerivation` under scalar multiplication. -/
theorem IsQuasiDerivation.smul (r : R) {D : L →ₗ[R] L} (hD : IsQuasiDerivation D) :
    IsQuasiDerivation (r • D) := by
  rcases hD with ⟨D', hD⟩
  exact ⟨r • D', hD.smul r⟩

/-- The identity endomorphism is a quasi-derivation. -/
theorem isQuasiDerivation_id : IsQuasiDerivation (LinearMap.id : L →ₗ[R] L) :=
  ⟨(2 : R) • LinearMap.id, isQuasiDerivationWith_id⟩

variable (R L) in
/-- The `R`-submodule $\mathrm{QDer}(L)$ of all quasi-derivations of a Lie `R`-algebra `L`. -/
def quasiDerivationSubmodule : Submodule R (Module.End R L) where
  carrier := {D | IsQuasiDerivation D}
  zero_mem' := isQuasiDerivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul r

variable (R L) in
/-- Carrier set definition of `quasiDerivationSubmodule`. -/
theorem quasiDerivationSubmodule_def :
    (quasiDerivationSubmodule R L : Set (Module.End R L)) = {D | IsQuasiDerivation D} := rfl

/-- Membership characterization for `quasiDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_quasiDerivationSubmodule_iff {D : Module.End R L} :
    D ∈ quasiDerivationSubmodule R L ↔ IsQuasiDerivation D := Iff.rfl

/-- A linear map `ζ : L →ₗ[R] L` is a *central map* if its image is contained in the center
`LieAlgebra.center R L`. -/
def IsCentralMap (ζ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ζ x ∈ LieAlgebra.center R L

/-- Definitional unfolding of `IsCentralMap`. -/
theorem isCentralMap_def (ζ : L →ₗ[R] L) :
    IsCentralMap ζ = (∀ x : L, ζ x ∈ LieAlgebra.center R L) := rfl

/-- Characterization of `IsCentralMap`. -/
@[simp, grind =]
theorem isCentralMap_iff {ζ : L →ₗ[R] L} :
    IsCentralMap ζ ↔ ∀ x : L, ζ x ∈ LieAlgebra.center R L := Iff.rfl

/-- Every central linear map is a quasi-derivation with associated map `0`. -/
theorem IsCentralMap.isQuasiDerivationWith_zero {ζ : L →ₗ[R] L} (hζ : IsCentralMap ζ) :
    IsQuasiDerivationWith ζ 0 := fun x y ↦ by
  have hx : ⁅ζ x, y⁆ = 0 := by
    rw [← lie_skew (ζ x) y, (LieModule.mem_maxTrivSubmodule R L L (ζ x)).mp (hζ x) y, neg_zero]
  have hy : ⁅x, ζ y⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L (ζ y)).mp (hζ y) x
  simp [hx, hy]

/-- Every central linear map is a quasi-derivation. -/
theorem IsCentralMap.isQuasiDerivation {ζ : L →ₗ[R] L} (hζ : IsCentralMap ζ) :
    IsQuasiDerivation ζ :=
  ⟨0, hζ.isQuasiDerivationWith_zero⟩

variable (R L) in
/-- The `R`-submodule of central endomorphisms `{ζ : Module.End R L | ∀ x, ζ x ∈ center R L}`. -/
def centralMapSubmodule : Submodule R (Module.End R L) where
  carrier := {ζ | IsCentralMap ζ}
  zero_mem' _ := (LieAlgebra.center R L).zero_mem
  add_mem' h₁ h₂ x := (LieAlgebra.center R L).add_mem (h₁ x) (h₂ x)
  smul_mem' r _ h x := (LieAlgebra.center R L).smul_mem r (h x)

variable (R L) in
/-- Carrier set definition of `centralMapSubmodule`. -/
theorem centralMapSubmodule_def :
    (centralMapSubmodule R L : Set (Module.End R L)) = {ζ | IsCentralMap ζ} := rfl

/-- Membership characterization for `centralMapSubmodule`. -/
@[simp, grind =]
theorem mem_centralMapSubmodule_iff {ζ : Module.End R L} :
    ζ ∈ centralMapSubmodule R L ↔ IsCentralMap ζ := Iff.rfl

/-- Every central map belongs to `quasiDerivationSubmodule R L`. -/
theorem centralMapSubmodule_le_quasiDerivationSubmodule :
    centralMapSubmodule R L ≤ quasiDerivationSubmodule R L :=
  fun _ hζ ↦ hζ.isQuasiDerivation

variable (R L) in
/-- Canonical `R`-linear equivalence identifying `centralMapSubmodule R L` with
`L →ₗ[R] LieAlgebra.center R L` via codomain restriction. -/
def centralMapLinearEquiv :
    centralMapSubmodule R L ≃ₗ[R] (L →ₗ[R] LieAlgebra.center R L) where
  toFun ζ := LinearMap.codRestrict (LieAlgebra.center R L : Submodule R L) ζ.1 ζ.2
  invFun f := ⟨(LieAlgebra.center R L : Submodule R L).subtype ∘ₗ f, fun x ↦ (f x).2⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Pointwise evaluation of `centralMapLinearEquiv`. -/
@[simp, grind =]
theorem centralMapLinearEquiv_apply (ζ : centralMapSubmodule R L) (x : L) :
    (centralMapLinearEquiv R L ζ x : L) = ζ.1 x := rfl

/-- Pointwise evaluation of `(centralMapLinearEquiv R L).symm`. -/
@[simp, grind =]
theorem centralMapLinearEquiv_symm_apply (f : L →ₗ[R] LieAlgebra.center R L) (x : L) :
    ((centralMapLinearEquiv R L).symm f : L →ₗ[R] L) x = (f x : L) := rfl

end QuasiDerivations

/-! ### 2. Derivations and $\delta$-derivations -/

section DerivationsAndDeltaDerivations

section OverCommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The `R`-submodule $\mathrm{Der}(L) = \Delta_1(L)$ of derivations inside `Module.End R L`. -/
def derivationEndSubmodule : Submodule R (Module.End R L) :=
  LieAlgebra.deltaDerivationSubmodule R L 1

variable (R L) in
/-- Definitional equality between `derivationEndSubmodule` and
`LieAlgebra.deltaDerivationSubmodule R L 1`. -/
theorem derivationEndSubmodule_def :
    derivationEndSubmodule R L = LieAlgebra.deltaDerivationSubmodule R L 1 := rfl

/-- Membership characterization for `derivationEndSubmodule`. -/
@[simp, grind =]
theorem mem_derivationEndSubmodule_iff {φ : Module.End R L} :
    φ ∈ derivationEndSubmodule R L ↔ LieAlgebra.IsDeltaDerivation (1 : R) φ :=
  LieAlgebra.mem_deltaDerivationSubmodule_iff

variable (R L) in
/-- Canonical `R`-linear equivalence between `LieDerivation R L L` and
`derivationEndSubmodule R L`. -/
def derivationEndEquiv : LieDerivation R L L ≃ₗ[R] derivationEndSubmodule R L where
  toFun d := ⟨(d : L →ₗ[R] L),
    mem_derivationEndSubmodule_iff.mpr (LieAlgebra.isDeltaDerivation_one_of_lieDerivation d)⟩
  invFun φ := (mem_derivationEndSubmodule_iff.mp φ.2).toLieDerivation
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Underlying linear map of `derivationEndEquiv R L d`. -/
@[simp, grind =]
theorem coe_derivationEndEquiv_apply (d : LieDerivation R L L) :
    (derivationEndEquiv R L d : L →ₗ[R] L) = (d : L →ₗ[R] L) := rfl

/-- Pointwise evaluation of `(derivationEndEquiv R L).symm`. -/
@[simp, grind =]
theorem derivationEndEquiv_symm_apply (φ : derivationEndSubmodule R L) (x : L) :
    (derivationEndEquiv R L).symm φ x = φ.1 x := rfl

variable (R L) in
/-- The `R`-submodule $\mathrm{Inn}(L) = \{\mathrm{ad}_x \mid x \in L\}$ of inner derivations inside
`Module.End R L`. -/
def innerDerivationEndSubmodule : Submodule R (Module.End R L) :=
  LinearMap.range (LieAlgebra.ad R L).toLinearMap

variable (R L) in
/-- Definitional unfolding of `innerDerivationEndSubmodule`. -/
theorem innerDerivationEndSubmodule_def :
    innerDerivationEndSubmodule R L = LinearMap.range (LieAlgebra.ad R L).toLinearMap := rfl

/-- Membership characterization for `innerDerivationEndSubmodule`. -/
@[simp, grind =]
theorem mem_innerDerivationEndSubmodule_iff {φ : Module.End R L} :
    φ ∈ innerDerivationEndSubmodule R L ↔ ∃ x : L, LieAlgebra.ad R L x = φ :=
  LinearMap.mem_range

/-- Every `1`-derivation is a quasi-derivation with itself as associated map. -/
theorem isQuasiDerivationWith_of_isDeltaDerivation_one {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsDeltaDerivation (1 : R) φ) :
    IsQuasiDerivationWith φ φ := fun x y ↦ by
  rw [hφ.map_lie x y, one_smul]

/-- Every `LieDerivation R L L` is a quasi-derivation with itself as associated map. -/
theorem isQuasiDerivationWith_coe_lieDerivation (d : LieDerivation R L L) :
    IsQuasiDerivationWith (d : L →ₗ[R] L) (d : L →ₗ[R] L) :=
  isQuasiDerivationWith_of_isDeltaDerivation_one
    (LieAlgebra.isDeltaDerivation_one_of_lieDerivation d)

/-- Every inner derivation `LieAlgebra.ad R L x` is a `1`-derivation. -/
theorem isDeltaDerivation_one_ad (x : L) :
    LieAlgebra.IsDeltaDerivation (1 : R) (LieAlgebra.ad R L x) := by
  rw [← LieDerivation.coe_ad_apply_eq_ad_apply]
  exact LieAlgebra.isDeltaDerivation_one_of_lieDerivation (LieDerivation.ad R L x)

/-- Every inner derivation `LieAlgebra.ad R L x` is a quasi-derivation with itself as associated
map. -/
theorem isQuasiDerivationWith_ad (x : L) :
    IsQuasiDerivationWith (LieAlgebra.ad R L x) (LieAlgebra.ad R L x) :=
  isQuasiDerivationWith_of_isDeltaDerivation_one (isDeltaDerivation_one_ad x)

/-- Every inner derivation belongs to `derivationEndSubmodule R L`. -/
theorem innerDerivationEndSubmodule_le_derivationEndSubmodule :
    innerDerivationEndSubmodule R L ≤ derivationEndSubmodule R L := by
  rintro _ ⟨x, rfl⟩
  exact mem_derivationEndSubmodule_iff.mpr (isDeltaDerivation_one_ad x)

/-- Every derivation belongs to `quasiDerivationSubmodule R L`. -/
theorem derivationEndSubmodule_le_quasiDerivationSubmodule :
    derivationEndSubmodule R L ≤ quasiDerivationSubmodule R L :=
  fun _ hφ ↦ ⟨_, isQuasiDerivationWith_of_isDeltaDerivation_one
    (mem_derivationEndSubmodule_iff.mp hφ)⟩

end OverCommRing

section OverField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field, every `δ`-derivation with `δ ≠ 0` is a quasi-derivation with associated map
`δ⁻¹ • φ`. -/
theorem isQuasiDerivationWith_of_isDeltaDerivation {δ : K} (hδ : δ ≠ 0) {φ : L →ₗ[K] L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    IsQuasiDerivationWith φ (δ⁻¹ • φ) := fun x y ↦ by
  rw [LinearMap.smul_apply, hφ.map_lie x y, smul_smul, inv_mul_cancel₀ hδ, one_smul]

/-- For `δ ≠ 0` over a field, `φ` is a `δ`-derivation if and only if `φ` is a quasi-derivation with
associated map `δ⁻¹ • φ`. -/
theorem isDeltaDerivation_iff_isQuasiDerivationWith_inv_smul {δ : K} (hδ : δ ≠ 0)
    {φ : L →ₗ[K] L} :
    LieAlgebra.IsDeltaDerivation δ φ ↔ IsQuasiDerivationWith φ (δ⁻¹ • φ) := by
  refine ⟨isQuasiDerivationWith_of_isDeltaDerivation hδ, fun h ↦ ?_⟩
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  rw [h x y, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hδ, one_smul]

end OverField

end DerivationsAndDeltaDerivations

/-! ### 3. $\delta$-Biderivations and vanishing criteria -/

section DeltaBiderivations

section OverCommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-bilinear map `φ : L →ₗ[R] L →ₗ[R] L` is a *`δ`-biderivation* of `L` if it satisfies
`φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)` and `φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)`
for all `x, y, z : L`. -/
def IsDeltaBiderivation (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)) ∧
    (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆))

/-- Definitional unfolding of `IsDeltaBiderivation`. -/
theorem isDeltaBiderivation_def (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) :
    IsDeltaBiderivation δ φ =
      ((∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)) ∧
        (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆))) := rfl

/-- Characterization of `IsDeltaBiderivation`. -/
@[simp, grind =]
theorem isDeltaBiderivation_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔
      (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)) ∧
        (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) := Iff.rfl

/-- Left-argument `δ`-derivation law of a `δ`-biderivation. -/
theorem IsDeltaBiderivation.map_lie_left {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (x y z : L) :
    φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆) :=
  hφ.1 x y z

/-- Right-argument `δ`-derivation law of a `δ`-biderivation. -/
theorem IsDeltaBiderivation.map_lie_right {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (x y z : L) :
    φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆) :=
  hφ.2 x y z

/-- A bilinear map `φ` is a `δ`-biderivation if and only if for every `z : L`, both `φ.flip z`
(`x ↦ φ x z`) and `φ z` (`x ↦ φ z x`) are `δ`-derivations. -/
theorem isDeltaBiderivation_iff_isDeltaDerivation {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔
      (∀ z : L, LieAlgebra.IsDeltaDerivation δ (φ.flip z)) ∧
        (∀ z : L, LieAlgebra.IsDeltaDerivation δ (φ z)) := by
  simp only [isDeltaBiderivation_iff, LieAlgebra.isDeltaDerivation_iff, LinearMap.flip_apply]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun z x y ↦ h₁ x y z, fun z x y ↦ h₂ z x y⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x y z ↦ h₁ z x y, fun x y z ↦ h₂ x y z⟩⟩

/-- A *biderivation* of a Lie algebra is a `1`-biderivation. -/
abbrev IsLieBiderivation (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsDeltaBiderivation (1 : R) φ

/-- The zero bilinear map is a `δ`-biderivation for every `δ`. -/
theorem isDeltaBiderivation_zero (δ : R) :
    IsDeltaBiderivation δ (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Closure of `IsDeltaBiderivation` under addition. -/
theorem IsDeltaBiderivation.add {δ : R} {φ ψ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (hψ : IsDeltaBiderivation δ ψ) :
    IsDeltaBiderivation δ (φ + ψ) := by
  rw [isDeltaBiderivation_iff_isDeltaDerivation] at hφ hψ ⊢
  exact ⟨fun z ↦ (hφ.1 z).add (hψ.1 z), fun z ↦ (hφ.2 z).add (hψ.2 z)⟩

/-- Closure of `IsDeltaBiderivation` under negation. -/
theorem IsDeltaBiderivation.neg {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) :
    IsDeltaBiderivation δ (-φ) := by
  rw [isDeltaBiderivation_iff_isDeltaDerivation] at hφ ⊢
  exact ⟨fun z ↦ (hφ.1 z).neg, fun z ↦ (hφ.2 z).neg⟩

/-- Closure of `IsDeltaBiderivation` under subtraction. -/
theorem IsDeltaBiderivation.sub {δ : R} {φ ψ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (hψ : IsDeltaBiderivation δ ψ) :
    IsDeltaBiderivation δ (φ - ψ) := by
  rw [isDeltaBiderivation_iff_isDeltaDerivation] at hφ hψ ⊢
  exact ⟨fun z ↦ (hφ.1 z).sub (hψ.1 z), fun z ↦ (hφ.2 z).sub (hψ.2 z)⟩

/-- Closure of `IsDeltaBiderivation` under scalar multiplication. -/
theorem IsDeltaBiderivation.smul (r : R) {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) :
    IsDeltaBiderivation δ (r • φ) := by
  rw [isDeltaBiderivation_iff_isDeltaDerivation] at hφ ⊢
  exact ⟨fun z ↦ (hφ.1 z).smul r, fun z ↦ (hφ.2 z).smul r⟩

variable (R L) in
/-- The `R`-submodule of all `δ`-biderivations inside `L →ₗ[R] L →ₗ[R] L`. -/
def deltaBiderivationSubmodule (δ : R) : Submodule R (L →ₗ[R] L →ₗ[R] L) where
  carrier := {φ | IsDeltaBiderivation δ φ}
  zero_mem' := isDeltaBiderivation_zero δ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul r

variable (R L) in
/-- Carrier set definition of `deltaBiderivationSubmodule`. -/
theorem deltaBiderivationSubmodule_def (δ : R) :
    (deltaBiderivationSubmodule R L δ : Set (L →ₗ[R] L →ₗ[R] L)) =
      {φ | IsDeltaBiderivation δ φ} := rfl

/-- Membership characterization for `deltaBiderivationSubmodule`. -/
@[simp, grind =]
theorem mem_deltaBiderivationSubmodule_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    φ ∈ deltaBiderivationSubmodule R L δ ↔ IsDeltaBiderivation δ φ := Iff.rfl

/-- By the Jacobi identity, any scalar multiple `r • (LieAlgebra.ad R L).toLinearMap`
(`(x, y) ↦ r • ⁅x, y⁆`) is a Lie biderivation. -/
theorem isLieBiderivation_smul_ad (r : R) :
    IsLieBiderivation (r • (LieAlgebra.ad R L).toLinearMap) := by
  refine IsDeltaBiderivation.smul r ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, one_smul]
    rw [← lie_skew ⁅x, y⁆ z, leibniz_lie z x y, ← lie_skew x z, ← lie_skew y z,
      neg_lie, lie_neg, neg_add]
  · simp only [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, one_smul]
    exact leibniz_lie x y z

/-- If `LieAlgebra.deltaDerivationSubmodule R L δ = ⊥`, then every `δ`-biderivation of `L` is `0`.
-/
theorem IsDeltaBiderivation.eq_zero_of_deltaDerivationSubmodule_eq_bot {δ : R}
    {φ : L →ₗ[R] L →ₗ[R] L} (hφ : IsDeltaBiderivation δ φ)
    (hbot : LieAlgebra.deltaDerivationSubmodule R L δ = ⊥) : φ = 0 := by
  have hright := (isDeltaBiderivation_iff_isDeltaDerivation.mp hφ).2
  ext x y
  have hx : φ x ∈ LieAlgebra.deltaDerivationSubmodule R L δ :=
    LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr (hright x)
  rw [hbot, Submodule.mem_bot] at hx
  simp [hx]

end OverCommRing

section VanishingOverField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- If every `δ`-derivation of `L` is a scalar multiple of `LinearMap.id` and `L` contains a
linearly independent pair `![e₁, e₂]`, then every `δ`-biderivation of `L` vanishes. -/
theorem IsDeltaBiderivation.eq_zero_of_deltaDerivationSubmodule_le_span_id {δ : K}
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsDeltaBiderivation δ φ)
    (hle : LieAlgebra.deltaDerivationSubmodule K L δ ≤ Submodule.span K {LinearMap.id})
    (hli : ∃ e₁ e₂ : L, LinearIndependent K ![e₁, e₂]) : φ = 0 := by
  obtain ⟨e₁, e₂, he⟩ := hli
  have he₁ : e₁ ≠ 0 := he.ne_zero 0
  obtain ⟨hleft, hright⟩ := isDeltaBiderivation_iff_isDeltaDerivation.mp hφ
  have hL : ∀ y : L, ∃ c : K, ∀ x : L, φ x y = c • x := fun y ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hle (LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr (hleft y)))
    exact ⟨c, fun x ↦ by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.flip_apply] using
        (LinearMap.congr_fun hc x).symm⟩
  have hR : ∀ x : L, ∃ d : K, ∀ y : L, φ x y = d • y := fun x ↦ by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      (hle (LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr (hright x)))
    exact ⟨d, fun y ↦ by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
        (LinearMap.congr_fun hd y).symm⟩
  ext x y
  obtain ⟨c, hc⟩ := hL y
  have hc0 : c = 0 := by
    by_cases hy : ∃ a : K, y = a • e₁
    · obtain ⟨a, rfl⟩ := hy
      obtain ⟨d, hd⟩ := hR e₂
      have hrel : (-(d * a)) • e₁ + c • e₂ = 0 := by
        have h₁ := hc e₂
        have h₂ := hd (a • e₁)
        rw [smul_smul] at h₂
        rw [neg_smul, ← h₂, h₁, neg_add_cancel]
      exact (Fintype.linearIndependent_iff.mp he) ![- (d * a), c]
        (by simpa [Fin.sum_univ_two] using hrel) 1
    · obtain ⟨d, hd⟩ := hR e₁
      have hrel : c • e₁ = d • y := (hc e₁).symm.trans (hd y)
      have hd0 : d = 0 := by
        by_contra hd0
        apply hy
        refine ⟨d⁻¹ * c, ?_⟩
        rw [← smul_smul, hrel, inv_smul_smul₀ hd0]
      rw [hd0, zero_smul] at hrel
      exact (smul_eq_zero.mp hrel).resolve_right he₁
  simp [hc x, hc0]

end VanishingOverField

end DeltaBiderivations

/-! ### 4. Transposed $\delta$-Poisson structures -/

section TransposedDeltaPoisson

section OverCommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A *transposed `δ`-Poisson structure* on a Lie `R`-algebra `L` is a commutative associative
`R`-bilinear multiplication `mul` satisfying
`mul z ⁅x, y⁆ = δ • (⁅mul z x, y⁆ + ⁅x, mul z y⁆)` for all `x, y, z : L`. -/
def IsTransposedDeltaPoissonMul (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧
    (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z : L, mul z ⁅x, y⁆ = δ • (⁅mul z x, y⁆ + ⁅x, mul z y⁆))

/-- Definitional unfolding of `IsTransposedDeltaPoissonMul`. -/
theorem isTransposedDeltaPoissonMul_def (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedDeltaPoissonMul δ mul =
      ((∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, mul z ⁅x, y⁆ = δ • (⁅mul z x, y⁆ + ⁅x, mul z y⁆))) := rfl

/-- Characterization of `IsTransposedDeltaPoissonMul`. -/
@[simp, grind =]
theorem isTransposedDeltaPoissonMul_iff {δ : R} {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedDeltaPoissonMul δ mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, mul z ⁅x, y⁆ = δ • (⁅mul z x, y⁆ + ⁅x, mul z y⁆)) := Iff.rfl

/-- Commutativity of a transposed `δ`-Poisson multiplication. -/
theorem IsTransposedDeltaPoissonMul.mul_comm {δ : R} {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedDeltaPoissonMul δ mul) (x y : L) : mul x y = mul y x :=
  hmul.1 x y

/-- Associativity of a transposed `δ`-Poisson multiplication. -/
theorem IsTransposedDeltaPoissonMul.mul_assoc {δ : R} {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedDeltaPoissonMul δ mul) (x y z : L) :
    mul (mul x y) z = mul x (mul y z) :=
  hmul.2.1 x y z

/-- Transposed `δ`-Leibniz identity of a transposed `δ`-Poisson multiplication. -/
theorem IsTransposedDeltaPoissonMul.transposedLeibniz {δ : R} {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedDeltaPoissonMul δ mul) (x y z : L) :
    mul z ⁅x, y⁆ = δ • (⁅mul z x, y⁆ + ⁅x, mul z y⁆) :=
  hmul.2.2 x y z

/-- Left multiplication `mul z` in a transposed `δ`-Poisson structure is a `δ`-derivation. -/
theorem IsTransposedDeltaPoissonMul.isDeltaDerivation_mulLeft {δ : R} {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedDeltaPoissonMul δ mul) (z : L) :
    LieAlgebra.IsDeltaDerivation δ (mul z) :=
  LieAlgebra.isDeltaDerivation_iff.mpr fun x y ↦ hmul.transposedLeibniz x y z

/-- A transposed `δ`-Poisson multiplication `mul` is *trivial* if `mul x y = 0` for all `x, y`. -/
def IsTrivialTransposedDeltaPoissonMul (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  ∀ x y : L, mul x y = 0

/-- Definitional unfolding of `IsTrivialTransposedDeltaPoissonMul`. -/
theorem isTrivialTransposedDeltaPoissonMul_def (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTrivialTransposedDeltaPoissonMul mul = (∀ x y : L, mul x y = 0) := rfl

/-- `IsTrivialTransposedDeltaPoissonMul mul` holds if and only if `mul = 0`. -/
@[simp, grind =]
theorem isTrivialTransposedDeltaPoissonMul_iff_eq_zero {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTrivialTransposedDeltaPoissonMul mul ↔ mul = 0 :=
  ⟨fun h ↦ by ext x y; exact h x y, fun h _ _ ↦ by simp [h]⟩

/-- The zero multiplication is a transposed `δ`-Poisson structure for every `δ`. -/
theorem isTransposedDeltaPoissonMul_zero (δ : R) :
    IsTransposedDeltaPoissonMul δ (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Every transposed `δ`-Poisson multiplication on a Lie algebra is a `δ`-biderivation. -/
theorem IsTransposedDeltaPoissonMul.isDeltaBiderivation {δ : R} {mul : L →ₗ[R] L →ₗ[R] L}
    (hmul : IsTransposedDeltaPoissonMul δ mul) :
    IsDeltaBiderivation δ mul := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ hmul.transposedLeibniz y z x⟩
  rw [hmul.mul_comm ⁅x, y⁆ z, hmul.transposedLeibniz x y z, hmul.mul_comm z x, hmul.mul_comm z y]

end OverCommRing

section OverField

/-- Over any field `K` of characteristic not `2`, a transposed `(1 / 2)`-Poisson structure is
equivalent to `LieAlgebra.IsTransposedPoissonMul`. -/
theorem isTransposedDeltaPoissonMul_half_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h2 : (2 : K) ≠ 0) {mul : L →ₗ[K] L →ₗ[K] L} :
    IsTransposedDeltaPoissonMul (1 / 2 : K) mul ↔ LieAlgebra.IsTransposedPoissonMul mul := by
  rw [isTransposedDeltaPoissonMul_iff, LieAlgebra.isTransposedPoissonMul_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun x y z ↦ ?_
  have hnsmul : (2 : ℕ) • mul z ⁅x, y⁆ = (2 : K) • mul z ⁅x, y⁆ := by
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
  rw [hnsmul, one_div]
  constructor
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ h2, one_smul]
  · intro h
    rw [← h, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Over `ℂ`, `IsTransposedDeltaPoissonMul (2⁻¹ : ℂ) mul` is equivalent to
`LieAlgebra.IsTransposedPoissonMul mul`. -/
theorem isTransposedDeltaPoissonMul_inv_two_iff_inv {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} :
    IsTransposedDeltaPoissonMul (2⁻¹ : ℂ) mul ↔ LieAlgebra.IsTransposedPoissonMul mul := by
  simpa only [one_div] using isTransposedDeltaPoissonMul_half_iff (two_ne_zero : (2 : ℂ) ≠ 0)

/-- Over `ℂ`, `IsTransposedDeltaPoissonMul (1 / 2 : ℂ) mul` is equivalent to
`LieAlgebra.IsTransposedPoissonMul mul`. -/
theorem isTransposedDeltaPoissonMul_inv_two_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} :
    IsTransposedDeltaPoissonMul (1 / 2 : ℂ) mul ↔ LieAlgebra.IsTransposedPoissonMul mul :=
  isTransposedDeltaPoissonMul_half_iff two_ne_zero

/-- Over `ℂ`, every transposed Poisson multiplication on `L` is a `(1 / 2)`-biderivation. -/
theorem isDeltaBiderivation_half_of_isTransposedPoissonMul {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    IsDeltaBiderivation (1 / 2 : ℂ) mul :=
  (isTransposedDeltaPoissonMul_inv_two_iff.mpr hmul).isDeltaBiderivation

end OverField

end TransposedDeltaPoisson

/-! ### 5. Perfect Lie algebras and uniqueness of the associated map -/

section PerfectLieAlgebras

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma ext_of_derivedSeries_one_eq_top (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {f g : L →ₗ[R] L} (hfg : ∀ x y : L, f ⁅x, y⁆ = g ⁅x, y⁆) : f = g := by
  have hker : (LieAlgebra.derivedSeries R L 1).toSubmodule ≤ LinearMap.ker (f - g) := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    simp [LinearMap.mem_ker, hfg x y]
  rw [hperf, LieSubmodule.top_toSubmodule, top_le_iff] at hker
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker)

/-- On a perfect Lie algebra (`LieAlgebra.derivedSeries R L 1 = ⊤`), the linear map associated with
a quasi-derivation `D` is unique. -/
theorem IsQuasiDerivationWith.unique (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {D D₁' D₂' : L →ₗ[R] L} (h₁ : IsQuasiDerivationWith D D₁')
    (h₂ : IsQuasiDerivationWith D D₂') : D₁' = D₂' :=
  ext_of_derivedSeries_one_eq_top hperf fun x y ↦ by rw [h₁.map_lie x y, h₂.map_lie x y]

/-- On a perfect Lie algebra (`LieAlgebra.derivedSeries R L 1 = ⊤`), the `R`-linear map
`D ↦ D'` sending each quasi-derivation in `quasiDerivationSubmodule R L` to its unique associated
endomorphism. -/
noncomputable def assocMap (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) :
    quasiDerivationSubmodule R L →ₗ[R] Module.End R L where
  toFun D := Classical.choose (mem_quasiDerivationSubmodule_iff.mp D.2)
  map_add' D₁ D₂ := by
    have h₁ : IsQuasiDerivationWith D₁.1
        (Classical.choose (mem_quasiDerivationSubmodule_iff.mp D₁.2)) :=
      Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp D₁.2)
    have h₂ : IsQuasiDerivationWith D₂.1
        (Classical.choose (mem_quasiDerivationSubmodule_iff.mp D₂.2)) :=
      Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp D₂.2)
    have hsum : IsQuasiDerivationWith (D₁ + D₂).1
        (Classical.choose (mem_quasiDerivationSubmodule_iff.mp (D₁ + D₂).2)) :=
      Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp (D₁ + D₂).2)
    exact hsum.unique hperf (h₁.add h₂)
  map_smul' r D := by
    have hD : IsQuasiDerivationWith D.1
        (Classical.choose (mem_quasiDerivationSubmodule_iff.mp D.2)) :=
      Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp D.2)
    have hsmul : IsQuasiDerivationWith (r • D).1
        (Classical.choose (mem_quasiDerivationSubmodule_iff.mp (r • D).2)) :=
      Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp (r • D).2)
    exact hsmul.unique hperf (hD.smul r)

/-- `assocMap hperf D` is associated with `(D : L →ₗ[R] L)`. -/
theorem isQuasiDerivationWith_assocMap (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    (D : quasiDerivationSubmodule R L) :
    IsQuasiDerivationWith (D : L →ₗ[R] L) (assocMap hperf D) :=
  Classical.choose_spec (mem_quasiDerivationSubmodule_iff.mp D.2)

/-- On a perfect Lie algebra, `assocMap hperf ⟨D, hD⟩ = D'` holds if and only if
`IsQuasiDerivationWith D D'`. -/
theorem assocMap_eq_iff (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {D D' : L →ₗ[R] L} {hD : D ∈ quasiDerivationSubmodule R L} :
    assocMap hperf ⟨D, hD⟩ = D' ↔ IsQuasiDerivationWith D D' :=
  ⟨fun h ↦ h ▸ isQuasiDerivationWith_assocMap hperf ⟨D, hD⟩,
    fun h ↦ (isQuasiDerivationWith_assocMap hperf ⟨D, hD⟩).unique hperf h⟩

/-- On a perfect Lie algebra, every central linear map has associated map `0`. -/
theorem assocMap_of_isCentralMap (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {D : L →ₗ[R] L} {hD : D ∈ quasiDerivationSubmodule R L} (hcent : IsCentralMap D) :
    assocMap hperf ⟨D, hD⟩ = 0 :=
  (assocMap_eq_iff hperf).mpr hcent.isQuasiDerivationWith_zero

/-- On a perfect Lie algebra, a quasi-derivation `D` with associated map `D'` is a derivation
(`1`-derivation) if and only if `D' = D`. -/
theorem IsQuasiDerivationWith.isDeltaDerivation_one_iff_eq
    (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) {D D' : L →ₗ[R] L}
    (hD : IsQuasiDerivationWith D D') :
    LieAlgebra.IsDeltaDerivation (1 : R) D ↔ D' = D := by
  refine ⟨fun hder ↦ hD.unique hperf (isQuasiDerivationWith_of_isDeltaDerivation_one hder),
    fun heq ↦ ?_⟩
  subst heq
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  rw [one_smul, hD.map_lie x y]

/-- On a perfect Lie algebra, `D ∈ quasiDerivationSubmodule R L` is a `1`-derivation if and only if
`assocMap hperf ⟨D, hD⟩ = D`. -/
theorem isDeltaDerivation_one_iff_assocMap_eq (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {D : L →ₗ[R] L} {hD : D ∈ quasiDerivationSubmodule R L} :
    LieAlgebra.IsDeltaDerivation (1 : R) D ↔ assocMap hperf ⟨D, hD⟩ = D :=
  (isQuasiDerivationWith_assocMap hperf ⟨D, hD⟩).isDeltaDerivation_one_iff_eq hperf

end PerfectLieAlgebras

/-! ### 6. Graded Lie algebras, homogeneous projections, and quasicentroid -/

section GradedLieAlgebras

section HomogeneousMaps

variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup G]

/-- A linear map `D : L →ₗ[R] L` is *homogeneous of degree `g`* with respect to `ℒ` if
`D (ℒ h) ⊆ ℒ (h + g)` for every `h : G`. -/
def IsHomogeneousLinearMap (ℒ : G → Submodule R L) (g : G) (D : L →ₗ[R] L) : Prop :=
  ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → D x ∈ ℒ (h + g)

/-- Definitional unfolding of `IsHomogeneousLinearMap`. -/
theorem isHomogeneousLinearMap_def (ℒ : G → Submodule R L) (g : G) (D : L →ₗ[R] L) :
    IsHomogeneousLinearMap ℒ g D = (∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → D x ∈ ℒ (h + g)) := rfl

/-- Characterization of `IsHomogeneousLinearMap`. -/
@[simp, grind =]
theorem isHomogeneousLinearMap_iff {ℒ : G → Submodule R L} {g : G} {D : L →ₗ[R] L} :
    IsHomogeneousLinearMap ℒ g D ↔ ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → D x ∈ ℒ (h + g) := Iff.rfl

variable [DecidableEq G]

/-- Every homogeneous projection `LieAlgebra.gradeProj ℒ D g` is homogeneous of degree `g`. -/
theorem isHomogeneousLinearMap_gradeProj (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (D : L →ₗ[R] L) (g : G) :
    IsHomogeneousLinearMap ℒ g (LieAlgebra.gradeProj ℒ D g) := fun h _ hx ↦ by
  rw [add_comm h g]
  exact LieAlgebra.gradeProj_mem ℒ D g hx

/-- A linear map `D` satisfies `LieAlgebra.gradeProj ℒ D g = D` if and only if `D` is homogeneous
of degree `g`. -/
theorem gradeProj_eq_self_iff_isHomogeneousLinearMap (ℒ : G → Submodule R L)
    [DirectSum.Decomposition ℒ] {g : G} {D : L →ₗ[R] L} :
    LieAlgebra.gradeProj ℒ D g = D ↔ IsHomogeneousLinearMap ℒ g D := by
  refine ⟨fun h ↦ h ▸ isHomogeneousLinearMap_gradeProj ℒ D g, fun hD ↦ ?_⟩
  exact LieAlgebra.gradeProj_eq_self_of_mapsTo ℒ fun h _ hx ↦ add_comm g h ▸ hD hx

/-- If `D` is homogeneous of degree `g` and `g ≠ g₀`, then `LieAlgebra.gradeProj ℒ D g₀ = 0`. -/
theorem gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (ℒ : G → Submodule R L)
    [DirectSum.Decomposition ℒ] {g g₀ : G} (hne : g ≠ g₀) {D : L →ₗ[R] L}
    (hD : IsHomogeneousLinearMap ℒ g D) :
    LieAlgebra.gradeProj ℒ D g₀ = 0 :=
  LieAlgebra.gradeProj_eq_zero_of_mapsTo_ne ℒ hne fun h _ hx ↦ add_comm g h ▸ hD hx

/-- Pointwise finite-support decomposition of a linear map `D : L →ₗ[R] L` into its homogeneous
projections `LieAlgebra.gradeProj ℒ D g`. -/
theorem exists_finset_sum_gradeProj_apply (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (D : L →ₗ[R] L) (x : L) :
    ∃ T : Finset G, (∀ g ∉ T, LieAlgebra.gradeProj ℒ D g x = 0) ∧
      D x = ∑ g ∈ T, LieAlgebra.gradeProj ℒ D g x := by
  classical
  let Q : Finset G := (DirectSum.decompose ℒ x).support
  let u : G → L := fun h ↦ D (DirectSum.decompose ℒ x h : L)
  let T : Finset G := Q.biUnion fun h ↦ (DirectSum.decompose ℒ (u h)).support.image (· - h)
  have hx_eq : x = ∑ h ∈ Q, (DirectSum.decompose ℒ x h : L) :=
    (DirectSum.sum_support_decompose ℒ x).symm
  have hgp : ∀ g : G, LieAlgebra.gradeProj ℒ D g x =
      ∑ h ∈ Q, (DirectSum.decompose ℒ (u h) (g + h) : L) := fun g ↦ by
    conv_lhs => rw [hx_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ LieAlgebra.gradeProj_apply_coe ℒ D g _
  refine ⟨T, fun g hgT ↦ ?_, ?_⟩
  · rw [hgp g]
    refine Finset.sum_eq_zero fun h hhQ ↦ ?_
    have hnot : g + h ∉ (DirectSum.decompose ℒ (u h)).support := by
      intro hmem
      apply hgT
      exact Finset.mem_biUnion.mpr ⟨h, hhQ,
        Finset.mem_image.mpr ⟨g + h, hmem, add_sub_cancel_right g h⟩⟩
    rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero]
  · simp_rw [hgp]
    rw [Finset.sum_comm]
    conv_lhs => rw [hx_eq, map_sum]
    refine Finset.sum_congr rfl fun h hhQ ↦ ?_
    have himg : ∑ g ∈ T, (DirectSum.decompose ℒ (u h) (g + h) : L) =
        ∑ r ∈ T.image (· + h), (DirectSum.decompose ℒ (u h) r : L) := by
      symm
      exact Finset.sum_image fun a _ b _ hab ↦ add_right_cancel hab
    rw [himg]
    have hsub : (DirectSum.decompose ℒ (u h)).support ⊆ T.image (· + h) := by
      intro r hr
      refine Finset.mem_image.mpr ⟨r - h, ?_, sub_add_cancel r h⟩
      exact Finset.mem_biUnion.mpr ⟨h, hhQ, Finset.mem_image_of_mem (· - h) hr⟩
    change u h = _
    conv_lhs => rw [← DirectSum.sum_support_decompose ℒ (u h)]
    refine Finset.sum_subset hsub fun r _ hr ↦ ?_
    rw [DFinsupp.notMem_support_iff.mp hr, ZeroMemClass.coe_zero]

/-- For every linear map `D : L →ₗ[R] L` and `x : L`, `D x` equals the finitely supported sum
`∑ᶠ g : G, LieAlgebra.gradeProj ℒ D g x`. -/
theorem finsum_gradeProj_apply (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (D : L →ₗ[R] L) (x : L) :
    (∑ᶠ g : G, LieAlgebra.gradeProj ℒ D g x) = D x := by
  obtain ⟨T, hzero, hsum⟩ := exists_finset_sum_gradeProj_apply ℒ D x
  have hsupp : Function.support (fun g : G ↦ LieAlgebra.gradeProj ℒ D g x) ⊆ (T : Set G) := by
    intro g hg
    by_contra hgT
    exact hg (hzero g hgT)
  rw [finsum_eq_sum_of_support_subset _ hsupp, hsum]

/-- Two linear maps on a graded Lie algebra are equal if all their homogeneous projections agree. -/
theorem ext_of_forall_gradeProj_eq (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    {D₁ D₂ : L →ₗ[R] L} (h : ∀ g : G, LieAlgebra.gradeProj ℒ D₁ g = LieAlgebra.gradeProj ℒ D₂ g) :
    D₁ = D₂ := by
  ext x
  rw [← finsum_gradeProj_apply ℒ D₁ x, ← finsum_gradeProj_apply ℒ D₂ x]
  simp only [h]

end HomogeneousMaps

section GradedProjectionsAndQuasiCentroid

variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear map `T : L →ₗ[R] L` belongs to the *quasicentroid* of `L` if `⁅T x, y⁆ = ⁅x, T y⁆`
for all `x, y : L`. -/
def IsLieQuasiCentroid (T : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅T x, y⁆ = ⁅x, T y⁆

/-- Definitional unfolding of `IsLieQuasiCentroid`. -/
theorem isLieQuasiCentroid_def (T : L →ₗ[R] L) :
    IsLieQuasiCentroid T = (∀ x y : L, ⁅T x, y⁆ = ⁅x, T y⁆) := rfl

/-- Characterization of `IsLieQuasiCentroid`. -/
@[simp, grind =]
theorem isLieQuasiCentroid_iff {T : L →ₗ[R] L} :
    IsLieQuasiCentroid T ↔ ∀ x y : L, ⁅T x, y⁆ = ⁅x, T y⁆ := Iff.rfl

/-- Every scalar multiple of `LinearMap.id` belongs to the quasicentroid. -/
theorem isLieQuasiCentroid_smul_id (c : R) :
    IsLieQuasiCentroid (c • (LinearMap.id : L →ₗ[R] L)) :=
  fun x y ↦ by simp [smul_lie, lie_smul]

variable [AddCommGroup G] [DecidableEq G]

private lemma decompose_lie_add_right_of_mem (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {u y : L} {m k : G} (hy : y ∈ ℒ k) :
    (DirectSum.decompose ℒ ⁅u, y⁆ (m + k) : L) = ⁅(DirectSum.decompose ℒ u m : L), y⁆ := by
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous i u =>
    have hmem : ⁅(u : L), y⁆ ∈ ℒ (i + k) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem u.2 hy
    by_cases him : i = m
    · subst him
      rw [DirectSum.decompose_of_mem_same ℒ hmem, DirectSum.decompose_of_mem_same ℒ u.2]
    · rw [DirectSum.decompose_of_mem_ne ℒ hmem fun hc ↦ him (add_right_cancel hc),
        DirectSum.decompose_of_mem_ne ℒ u.2 him, zero_lie]
  | add a b ha hb => simp [add_lie, ha, hb]

private lemma decompose_lie_add_left_of_mem (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {x v : L} {h m : G} (hx : x ∈ ℒ h) :
    (DirectSum.decompose ℒ ⁅x, v⁆ (h + m) : L) = ⁅x, (DirectSum.decompose ℒ v m : L)⁆ := by
  induction v using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous j v =>
    have hmem : ⁅x, (v : L)⁆ ∈ ℒ (h + j) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hx v.2
    by_cases hjm : j = m
    · subst hjm
      rw [DirectSum.decompose_of_mem_same ℒ hmem, DirectSum.decompose_of_mem_same ℒ v.2]
    · rw [DirectSum.decompose_of_mem_ne ℒ hmem fun hc ↦ hjm (add_left_cancel hc),
        DirectSum.decompose_of_mem_ne ℒ v.2 hjm, lie_zero]
  | add a b ha hb => simp [lie_add, ha, hb]

/-- If `D` is a quasi-derivation of a `G`-graded Lie algebra with associated map `D'`, then for
every `g : G`, `LieAlgebra.gradeProj ℒ D g` is a quasi-derivation with associated map
`LieAlgebra.gradeProj ℒ D' g`. -/
theorem IsQuasiDerivationWith.gradeProj (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {D D' : L →ₗ[R] L} (hD : IsQuasiDerivationWith D D') (g : G) :
    IsQuasiDerivationWith (LieAlgebra.gradeProj ℒ D g) (LieAlgebra.gradeProj ℒ D' g) := by
  intro x y
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_lie, ← ha, ← hb]
    abel
  | @homogeneous h x =>
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, lie_add, ← ha, ← hb]
      abel
    | @homogeneous k y =>
      have hxy : ⁅(x : L), (y : L)⁆ ∈ ℒ (h + k) := by
        simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem x.2 y.2
      rw [LieAlgebra.gradeProj_of_mem ℒ D' g hxy, ← hD (x : L) (y : L),
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      have h₁ : g + (h + k) = (g + h) + k := by abel
      have h₂ : g + (h + k) = h + (g + k) := by abel
      rw [h₁, decompose_lie_add_right_of_mem ℒ y.2, ← LieAlgebra.gradeProj_apply_coe ℒ D g x,
        ← h₁, h₂, decompose_lie_add_left_of_mem ℒ x.2, ← LieAlgebra.gradeProj_apply_coe ℒ D g y]

/-- Every homogeneous projection of a quasi-derivation of a `G`-graded Lie algebra is a
quasi-derivation. -/
theorem IsQuasiDerivation.gradeProj (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {D : L →ₗ[R] L} (hD : IsQuasiDerivation D) (g : G) :
    IsQuasiDerivation (LieAlgebra.gradeProj ℒ D g) := by
  rcases hD with ⟨D', hD⟩
  exact ⟨LieAlgebra.gradeProj ℒ D' g, hD.gradeProj ℒ g⟩

/-- Every homogeneous projection of a `δ`-derivation of a `G`-graded Lie algebra is a
`δ`-derivation. -/
theorem IsDeltaDerivation.gradeProj (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {δ : R} {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) (g : G) :
    LieAlgebra.IsDeltaDerivation δ (LieAlgebra.gradeProj ℒ φ g) :=
  (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g).isDeltaDerivation

/-- On a perfect `G`-graded Lie algebra, if `D` is homogeneous of degree `g` and `D'` is associated
with `D`, then `D'` is also homogeneous of degree `g`. -/
theorem IsQuasiDerivationWith.isHomogeneousLinearMap_right (ℒ : G → Submodule R L)
    [GradedLieAlgebra ℒ] (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) {g : G} {D D' : L →ₗ[R] L}
    (hD : IsQuasiDerivationWith D D') (hgh : IsHomogeneousLinearMap ℒ g D) :
    IsHomogeneousLinearMap ℒ g D' := by
  have hgp : IsQuasiDerivationWith D (LieAlgebra.gradeProj ℒ D' g) := by
    have h := hD.gradeProj ℒ g
    rwa [(gradeProj_eq_self_iff_isHomogeneousLinearMap ℒ).mpr hgh] at h
  exact (gradeProj_eq_self_iff_isHomogeneousLinearMap ℒ).mp (hgp.unique hperf hD)

/-- Every homogeneous projection of a quasicentroid map on a `G`-graded Lie algebra belongs to the
quasicentroid. -/
theorem IsLieQuasiCentroid.gradeProj (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {T : L →ₗ[R] L} (hT : IsLieQuasiCentroid T) (g : G) :
    IsLieQuasiCentroid (LieAlgebra.gradeProj ℒ T g) := by
  intro x y
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add a b ha hb => rw [map_add, add_lie, add_lie, ha, hb]
  | @homogeneous h x =>
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add a b ha hb => rw [lie_add, ha, hb, map_add, lie_add]
    | @homogeneous k y =>
      rw [LieAlgebra.gradeProj_apply_coe ℒ T g x, LieAlgebra.gradeProj_apply_coe ℒ T g y,
        ← decompose_lie_add_right_of_mem ℒ y.2, ← decompose_lie_add_left_of_mem ℒ x.2,
        hT (x : L) (y : L)]
      have heq : (g + h) + k = h + (g + k) := by abel
      rw [heq]

end GradedProjectionsAndQuasiCentroid

end GradedLieAlgebras

/-! ### 7. Finite differences and three functional equations -/

section FunctionalEquations

private lemma firstDiff_eq_const {u : ℤ → ℂ} {c : ℂ}
    (h : ∀ m : ℤ, u (m + 1) - u m = c) (m : ℤ) :
    u m = u 0 + c * (m : ℂ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk := h k
    push_cast
    linear_combination hk + ih
  | pred k ih =>
    have hk := h (-(k : ℤ) - 1)
    have hidx : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by omega
    rw [hidx] at hk
    push_cast at ih ⊢
    linear_combination ih - hk

/-- The second differences `u (m + 2) - 2 * u (m + 1) + u m` vanish for all `m : ℤ` if and only if
`u` is affine-linear (`u m = α + β * m`). -/
theorem secondDiff_eq_zero_iff {u : ℤ → ℂ} :
    (∀ m : ℤ, u (m + 2) - 2 * u (m + 1) + u m = 0) ↔
      ∃ α β : ℂ, ∀ m : ℤ, u m = α + β * (m : ℂ) := by
  constructor
  · intro hw
    let d : ℤ → ℂ := fun m ↦ u (m + 1) - u m
    have hd : ∀ m : ℤ, d (m + 1) - d m = 0 := fun m ↦ by
      change u (m + 1 + 1) - u (m + 1) - (u (m + 1) - u m) = 0
      rw [show m + 1 + 1 = m + 2 by omega]
      linear_combination hw m
    have hd_const : ∀ m : ℤ, u (m + 1) - u m = d 0 := fun m ↦ by
      simpa [d] using firstDiff_eq_const hd m
    exact ⟨u 0, d 0, firstDiff_eq_const hd_const⟩
  · rintro ⟨α, β, hu⟩ m
    rw [hu (m + 2), hu (m + 1), hu m]
    push_cast
    ring

/-- The third differences `u (m + 3) - 3 * u (m + 2) + 3 * u (m + 1) - u m` vanish for all `m : ℤ`
if and only if `u` is quadratic (`u m = α + β * m + γ * m ^ 2`). -/
theorem thirdDiff_eq_zero_iff {u : ℤ → ℂ} :
    (∀ m : ℤ, u (m + 3) - 3 * u (m + 2) + 3 * u (m + 1) - u m = 0) ↔
      ∃ α β γ : ℂ, ∀ m : ℤ, u m = α + β * (m : ℂ) + γ * (m : ℂ) ^ 2 := by
  constructor
  · intro ht
    let w : ℤ → ℂ := fun m ↦ u (m + 2) - 2 * u (m + 1) + u m
    have hw_diff : ∀ m : ℤ, w (m + 1) - w m = 0 := fun m ↦ by
      change (u (m + 1 + 2) - 2 * u (m + 1 + 1) + u (m + 1)) -
        (u (m + 2) - 2 * u (m + 1) + u m) = 0
      rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
      linear_combination ht m
    have hw_const : ∀ m : ℤ, w m = w 0 := fun m ↦ by
      simpa using firstDiff_eq_const hw_diff m
    let γ : ℂ := w 0 / 2
    let v : ℤ → ℂ := fun m ↦ u m - γ * (m : ℂ) ^ 2
    have hv : ∀ m : ℤ, v (m + 2) - 2 * v (m + 1) + v m = 0 := fun m ↦ by
      have hm : u (m + 2) - 2 * u (m + 1) + u m = w 0 := hw_const m
      dsimp only [v, γ]
      push_cast
      linear_combination hm
    obtain ⟨α, β, hv_eq⟩ := secondDiff_eq_zero_iff.mp hv
    exact ⟨α, β, γ, fun m ↦ by linear_combination hv_eq m⟩
  · rintro ⟨α, β, γ, hu⟩ m
    rw [hu (m + 3), hu (m + 2), hu (m + 1), hu m]
    push_cast
    ring

/-- Solution of the Witt functional equation
`(m - n + j) * a m + (m - n - j) * a n = (m - n) * a' (m + n)` over `ℤ → ℂ`. -/
theorem witt_functional_eq (j : ℂ) (a a' : ℤ → ℂ)
    (h : ∀ m n : ℤ, ((m : ℂ) - (n : ℂ) + j) * a m + ((m : ℂ) - (n : ℂ) - j) * a n =
      ((m : ℂ) - (n : ℂ)) * a' (m + n)) :
    ∃ α β : ℂ, (∀ m : ℤ, a m = α + β * (m : ℂ)) ∧
      (∀ m : ℤ, a' m = 2 * α + β * ((m : ℂ) + j)) := by
  let w : ℤ → ℂ := fun m ↦ a (m + 2) - 2 * a (m + 1) + a m
  have hR3 : ∀ m : ℤ, (3 + j) * w (m + 1) + (3 - j) * w m = 0 := fun m ↦ by
    have h₁ := h m (m + 3)
    have h₂ := h (m + 1) (m + 2)
    rw [show m + (m + 3) = 2 * m + 3 by omega] at h₁
    rw [show (m + 1) + (m + 2) = 2 * m + 3 by omega] at h₂
    push_cast at h₁ h₂
    dsimp only [w]
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    linear_combination -h₁ + 3 * h₂
  have hR4 : ∀ m : ℤ, (4 + j) * w (m + 2) + 4 * w (m + 1) + (4 - j) * w m = 0 := fun m ↦ by
    have h₁ := h m (m + 4)
    have h₂ := h (m + 1) (m + 3)
    rw [show m + (m + 4) = 2 * m + 4 by omega] at h₁
    rw [show (m + 1) + (m + 3) = 2 * m + 4 by omega] at h₂
    push_cast at h₁ h₂
    dsimp only [w]
    rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    linear_combination -h₁ + 2 * h₂
  have hw0 : ∀ m : ℤ, a (m + 2) - 2 * a (m + 1) + a m = 0 := fun m ↦ by
    have r30 := hR3 m
    have r31 := hR3 (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega] at r31
    have r40 := hR4 m
    have h36 : (36 : ℂ) * w m = 0 := by
      linear_combination (3 + j) ^ 2 * r40 - (4 + j) * (3 + j) * r31 -
        ((4 + j) * (j - 3) + 4 * (3 + j)) * r30
    exact (mul_eq_zero.mp h36).resolve_left (by norm_num)
  obtain ⟨α, β, ha⟩ := secondDiff_eq_zero_iff.mp hw0
  refine ⟨α, β, ha, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    have h0 := h 1 (-1)
    rw [ha 1, ha (-1)] at h0
    norm_num at h0 ⊢
    linear_combination -h0 / 2
  · have hm0 := h m 0
    rw [add_zero, ha m, ha 0] at hm0
    push_cast at hm0
    have hmul : (m : ℂ) * (a' m - (2 * α + β * ((m : ℂ) + j))) = 0 := by
      linear_combination -hm0
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm_ne)

/-- Solution of the half-integer Witt-action functional equation
`(m + s - n / 2) * f m + (m / 2 - n - s) * f n = (m - n) * f' (m + n)` over `ℤ → ℂ`. -/
theorem half_functional_eq (s : ℂ) (f f' : ℤ → ℂ)
    (h : ∀ m n : ℤ, ((m : ℂ) + s - (n : ℂ) / 2) * f m + ((m : ℂ) / 2 - (n : ℂ) - s) * f n =
      ((m : ℂ) - (n : ℂ)) * f' (m + n)) :
    ∃ φ ψ : ℂ, (∀ m : ℤ, f m = φ + ψ * (m : ℂ)) ∧
      (∀ m : ℤ, f' m = (3 / 2 : ℂ) * φ + ψ * ((m : ℂ) + s)) := by
  let w : ℤ → ℂ := fun m ↦ f (m + 2) - 2 * f (m + 1) + f m
  let τ : ℤ → ℂ := fun m ↦ (m : ℂ) / 2 + s
  have hR3 : ∀ m : ℤ, (τ m + 3) * w (m + 1) - (τ m - 3 / 2) * w m = 0 := fun m ↦ by
    have h₁ := h m (m + 3)
    have h₂ := h (m + 1) (m + 2)
    rw [show m + (m + 3) = 2 * m + 3 by omega] at h₁
    rw [show (m + 1) + (m + 2) = 2 * m + 3 by omega] at h₂
    push_cast at h₁ h₂
    dsimp only [w, τ]
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    linear_combination -h₁ + 3 * h₂
  have hR4 : ∀ m : ℤ, -(τ m + 4) * w (m + 2) - 3 * w (m + 1) + (τ m - 2) * w m = 0 := fun m ↦ by
    have h₁ := h m (m + 4)
    have h₂ := h (m + 1) (m + 3)
    rw [show m + (m + 4) = 2 * m + 4 by omega] at h₁
    rw [show (m + 1) + (m + 3) = 2 * m + 4 by omega] at h₂
    push_cast at h₁ h₂
    dsimp only [w, τ]
    rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    linear_combination h₁ - 2 * h₂
  have hw0 : ∀ m : ℤ, f (m + 2) - 2 * f (m + 1) + f m = 0 := fun m ↦ by
    have r30 := hR3 m
    have r31 : (τ m + 7 / 2) * w (m + 2) - (τ m - 1) * w (m + 1) = 0 := by
      have h' := hR3 (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega] at h'
      dsimp only [τ] at h' ⊢
      push_cast at h'
      linear_combination h'
    have r40 := hR4 m
    have h45 : (45 / 4 : ℂ) * w m = 0 := by
      linear_combination -(τ m + 7 / 2) * (τ m + 3) * r40 -
        (τ m + 4) * (τ m + 3) * r31 -
        ((τ m + 4) * (τ m - 1) + 3 * (τ m + 7 / 2)) * r30
    exact (mul_eq_zero.mp h45).resolve_left (by norm_num)
  obtain ⟨φ, ψ, hf⟩ := secondDiff_eq_zero_iff.mp hw0
  refine ⟨φ, ψ, hf, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    have h0 := h 1 (-1)
    rw [hf 1, hf (-1)] at h0
    norm_num at h0 ⊢
    linear_combination -h0 / 2
  · have hm0 := h m 0
    rw [add_zero, hf m, hf 0] at hm0
    push_cast at hm0
    have hmul : (m : ℂ) * (f' m - ((3 / 2 : ℂ) * φ + ψ * ((m : ℂ) + s))) = 0 := by
      linear_combination -hm0
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm_ne)

/-- Solution of the central-extension Witt-action functional equation
`(m + j) * b m - (n + j) * b n = (m - n) * b' (m + n)` over `ℤ → ℂ`. -/
theorem zero_functional_eq (j : ℤ) (b b' : ℤ → ℂ)
    (h : ∀ m n : ℤ, ((m + j : ℤ) : ℂ) * b m - ((n + j : ℤ) : ℂ) * b n =
      ((m : ℂ) - (n : ℂ)) * b' (m + n)) :
    ∃ β₁ β₂ : ℂ, (∀ m : ℤ, m ≠ -j → b m = β₁ + β₂ * (m : ℂ)) ∧
      (∀ m : ℤ, b' m = β₁ + β₂ * ((m + j : ℤ) : ℂ)) := by
  let g : ℤ → ℂ := fun m ↦ ((m + j : ℤ) : ℂ) * b m
  have hg : ∀ m n : ℤ, g m - g n = ((m : ℂ) - (n : ℂ)) * b' (m + n) := h
  have htd : ∀ m : ℤ, g (m + 3) - 3 * g (m + 2) + 3 * g (m + 1) - g m = 0 := fun m ↦ by
    have h₁ := hg m (m + 3)
    have h₂ := hg (m + 1) (m + 2)
    rw [show m + (m + 3) = 2 * m + 3 by omega] at h₁
    rw [show (m + 1) + (m + 2) = 2 * m + 3 by omega] at h₂
    push_cast at h₁ h₂
    linear_combination -h₁ + 3 * h₂
  obtain ⟨P, Q, R, hg_poly⟩ := thirdDiff_eq_zero_iff.mp htd
  have hgj : P + Q * ((-j : ℤ) : ℂ) + R * ((-j : ℤ) : ℂ) ^ 2 = 0 := by
    have h0 : g (-j) = 0 := by
      dsimp only [g]
      simp
    rw [← h0, hg_poly (-j)]
  let β₁ : ℂ := Q - R * (j : ℂ)
  let β₂ : ℂ := R
  have hg_fac : ∀ m : ℤ, g m = ((m + j : ℤ) : ℂ) * (β₁ + β₂ * (m : ℂ)) := fun m ↦ by
    rw [hg_poly m]
    dsimp only [β₁, β₂]
    push_cast at hgj ⊢
    linear_combination hgj
  refine ⟨β₁, β₂, fun m hm ↦ ?_, fun k ↦ ?_⟩
  · have hm_eq := hg_fac m
    dsimp only [g] at hm_eq
    have hmj_ne : ((m + j : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (by omega)
    have hsub : ((m + j : ℤ) : ℂ) * (b m - (β₁ + β₂ * (m : ℂ))) = 0 := by
      linear_combination hm_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hmj_ne)
  · by_cases hk : k = 0
    · subst hk
      have h0 := hg 1 (-1)
      rw [hg_fac 1, hg_fac (-1)] at h0
      push_cast at h0 ⊢
      linear_combination -h0 / 2
    · have hk0 := hg k 0
      rw [add_zero, hg_fac k, hg_fac 0] at hk0
      push_cast at hk0 ⊢
      have hmul : (k : ℂ) * (b' k - (β₁ + β₂ * ((k : ℂ) + (j : ℂ)))) = 0 := by
        linear_combination -hk0
      have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk_ne)

end FunctionalEquations

end Papers.arxiv_2610_23382
