module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeo Koshitani and Taro Sakurai,
"Reciprocity for projective and injective direct summands", arXiv:2610.11276 (v1),
https://arxiv.org/abs/2610.11276.
Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_11276/README.md.
-/

public import Papers.arxiv_2610_11276.Preliminaries
public import TauCeti.Algebra.Module.ProjectiveCover.Simple

/-!
# Main Results: Stable–Costable Tensor–Hom Adjunction and Reciprocity

This module proves the main theorems and corollaries of `arXiv:2610.11276v1` (*Reciprocity for
projective and injective direct summands*, by Shigeo Koshitani and Taro Sakurai), covering
Theorems A and B from Section 1 together with all proofs, remarks, and corollaries in Section 3.

## Main declarations

- `Papers.arxiv_2610_11276.stableCostableTensorHomEquiv`,
  `Papers.arxiv_2610_11276.stableCostableTensorHomEquiv_naturality`: **Theorem B** — for a
  skew $(A, B)$-bimodule $M$ over finite-dimensional $F$-algebras $A$ and $B$, the natural
  $F$-linear isomorphism
  $\underline{\mathrm{Hom}}_B(X \otimes_A M, Y) \simeq_F
  \overline{\mathrm{Hom}}_A(X, \mathrm{Hom}_B(M, Y))$.
- `Papers.arxiv_2610_11276.finrank_linearMap_eq_multiplicity_injectiveHull_mul_finrank_end`:
  injective-hull Hom-dimension multiplicity formula
  $\dim_F \mathrm{Hom}_A(S, J) = [I(S) \mid J] \cdot \dim_F \mathrm{End}_A(S)$.
- `Papers.arxiv_2610_11276.reciprocity_mul_finrank_end`: general reciprocity formula over an
  arbitrary base field $F$:
  $[P(T) \mid S \otimes_A M] \cdot \dim_F \mathrm{End}_B(T) =
  [I(S) \mid \mathrm{Hom}_B(M, T)] \cdot \dim_F \mathrm{End}_A(S)$.
- `Papers.arxiv_2610_11276.reciprocity_projective_injective`: **Theorem A** — over splitting
  fields (`IsSplitAlgebra F A` and `IsSplitAlgebra F B`),
  $[P(T) \mid S \otimes_A M] = [I(S) \mid \mathrm{Hom}_B(M, T)]$.
- `Papers.arxiv_2610_11276.reciprocity_frobenius`: specialization to Frobenius algebras and
  perfect $(A, B)$-bimodules, $[P(T) \mid S \otimes_A M] = [I(S) \mid T \otimes_B M^\vee]$.
- `Papers.arxiv_2610_11276.reciprocity_symmetric`: specialization to symmetric algebras and
  perfect $(A, B)$-bimodules, $[P(T) \mid S \otimes_A M] = [P(S) \mid T \otimes_B M^*]$.

## Source correspondence

-  (`st-cat.tex`, lines 197–206 and 372–439):
  `map_projFactorSubmodule_tensorHomEquiv`, `stableCostableTensorHomEquiv`,
  `stableCostableTensorHomEquiv_naturality`.
-  (`st-cat.tex`, lines 175–182 and 452–508):
  `reciprocity_projective_injective`, `reciprocity_of_isProjectiveCover_isInjectiveEnvelope`,
  `reciprocity_of_isAlgClosed`.
- Section 3 unnumbered remark (`st-cat.tex`, lines 510–517): `reciprocity_mul_finrank_end`.
-  (`st-cat.tex`, lines 519–532): `isSkewBimodule_of_isPerfectBimodule`,
  `rightTensorRightDualEquiv`, `reciprocity_frobenius`.
-  (`st-cat.tex`, lines 535–546):
  `nonempty_injectiveHull_linearEquiv_projectiveCover`, `rightDualEquivStandardDual`,
  `reciprocity_symmetric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11276

open MulOpposite TauCeti

universe u

/-! ### Finite-generation instances and `StandardDual` functoriality lemmas -/

section AuxInstancesAndLemmas

/-- If `A` and `B` are finite-dimensional over `F`, `X` is finitely generated over `Aᵐᵒᵖ`, and `M`
is finitely generated over `Bᵐᵒᵖ`, then `RightTensor F A X M` ($X \otimes_A M$) is finitely
generated over `Bᵐᵒᵖ`. -/
instance instFiniteRightTensor (F A B X M : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module.Finite Bᵐᵒᵖ M] :
    Module.Finite Bᵐᵒᵖ (RightTensor F A X M) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F X := Module.Finite.trans Aᵐᵒᵖ X
  have : FiniteDimensional F M := Module.Finite.trans Bᵐᵒᵖ M
  have : FiniteDimensional F (RightTensor F A X M) :=
    Module.Finite.of_surjective (BalancedTensorProduct.mkQ F A (M := X) (N := M))
      (BalancedTensorProduct.mkQ_surjective F A)
  exact Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ (RightTensor F A X M)

/-- Over a field `F`, the space of `Bᵐᵒᵖ`-linear maps between two finite-dimensional modules is
finite-dimensional over `F`. -/
theorem finiteDimensional_linearMap_right (F B M Y : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M] [FiniteDimensional F M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [FiniteDimensional F Y] :
    have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
    FiniteDimensional F (M →ₗ[Bᵐᵒᵖ] Y) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  let emb : (M →ₗ[Bᵐᵒᵖ] Y) →ₗ[F] (M →ₗ[F] Y) :=
    { toFun := fun f ↦ f.restrictScalars F
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective emb fun f g h ↦ LinearMap.ext fun m ↦ LinearMap.congr_fun h m

/-- If `B` is finite-dimensional over `F` and `M` and `Y` are finitely generated over `Bᵐᵒᵖ`, then
`RightHom F B M Y` ($\mathrm{Hom}_B(M, Y)$) is finite-dimensional over `F` and hence finitely
generated over `Aᵐᵒᵖ`. -/
instance instFiniteRightHom (F A B M Y : Type u) [Field F]
    [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] :
    Module.Finite Aᵐᵒᵖ (RightHom F B M Y) := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F M := Module.Finite.trans Bᵐᵒᵖ M
  have : FiniteDimensional F Y := Module.Finite.trans Bᵐᵒᵖ Y
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  have : FiniteDimensional F (M →ₗ[Bᵐᵒᵖ] Y) := finiteDimensional_linearMap_right F B M Y
  have : FiniteDimensional F (RightHom F B M Y) :=
    LinearEquiv.finiteDimensional (RightHom.equivLinearMap F B M Y).symm
  exact Module.Finite.of_restrictScalars_finite F Aᵐᵒᵖ (RightHom F B M Y)

/-- Artinian instance on `RightTensor F A X M` over `Bᵐᵒᵖ`. -/
instance instIsArtinianRightTensor (F A B X M : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    IsArtinian Bᵐᵒᵖ (RightTensor F A X M) := isArtinian_right_of_finite F B _

/-- Noetherian instance on `RightTensor F A X M` over `Bᵐᵒᵖ`. -/
instance instIsNoetherianRightTensor (F A B X M : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    IsNoetherian Bᵐᵒᵖ (RightTensor F A X M) := isNoetherian_right_of_finite F B _

/-- Artinian instance on `RightHom F B M Y` over `Aᵐᵒᵖ`. -/
instance instIsArtinianRightHom (F A B M Y : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower F A M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] :
    IsArtinian Aᵐᵒᵖ (RightHom F B M Y) := isArtinian_right_of_finite F A _

/-- Noetherian instance on `RightHom F B M Y` over `Aᵐᵒᵖ`. -/
instance instIsNoetherianRightHom (F A B M Y : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower F A M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] :
    IsNoetherian Aᵐᵒᵖ (RightHom F B M Y) := isNoetherian_right_of_finite F A _

/-- Right `A`-finiteness of `StandardDual F M` when `M` is finite-dimensional over `F`. -/
instance instFiniteStandardDualRight (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M] [FiniteDimensional F M] :
    Module.Finite Aᵐᵒᵖ (StandardDual F M) := Module.Finite.of_restrictScalars_finite F Aᵐᵒᵖ _

/-- Right `A`-finiteness of $T \otimes_B M^*$ for finitely generated `T` and `M`. -/
instance instFiniteRightTensorStandardDual (F A B T M : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [Module.Finite Bᵐᵒᵖ T]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower F A M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    Module.Finite Aᵐᵒᵖ (RightTensor F B T (StandardDual F M)) := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F M := Module.Finite.trans Bᵐᵒᵖ M
  exact inferInstance

/-- Artinian instance on $T \otimes_B M^*$ over `Aᵐᵒᵖ`. -/
instance instIsArtinianRightTensorStandardDual (F A B T M : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [Module.Finite Bᵐᵒᵖ T]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower F A M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    IsArtinian Aᵐᵒᵖ (RightTensor F B T (StandardDual F M)) := isArtinian_right_of_finite F A _

/-- Noetherian instance on $T \otimes_B M^*$ over `Aᵐᵒᵖ`. -/
instance instIsNoetherianRightTensorStandardDual (F A B T M : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [Module.Finite Bᵐᵒᵖ T]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower F A M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    IsNoetherian Aᵐᵒᵖ (RightTensor F B T (StandardDual F M)) := isNoetherian_right_of_finite F A _

/-- Left `A`-Artinian instance on `StandardDual F M` when `M` is finite-dimensional over `F`. -/
instance instIsArtinianStandardDualLeft (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [FiniteDimensional F M] : IsArtinian A (StandardDual F M) := isArtinian_of_tower F inferInstance

/-- Left `A`-Noetherian instance on `StandardDual F M` when `M` is finite-dimensional over `F`. -/
instance instIsNoetherianStandardDualLeft (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [FiniteDimensional F M] : IsNoetherian A (StandardDual F M) :=
  isNoetherian_of_tower F inferInstance

@[simp] theorem StandardDual.mapLeft_apply {F A M N : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [AddCommGroup N] [Module F N] [Module A N] [IsScalarTower F A N]
    (g : M →ₗ[A] N) (φ : StandardDual F N) (m : M) :
    StandardDual.equivDual F M (StandardDual.mapLeft g φ) m = StandardDual.equivDual F N φ (g m) :=
  MatlisDual.map_apply g φ m

@[simp] theorem StandardDual.mapRight_apply {F A M N : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    (g : M →ₗ[Aᵐᵒᵖ] N) (φ : StandardDual F N) (m : M) :
    StandardDual.equivDual F M (StandardDual.mapRight g φ) m = StandardDual.equivDual F N φ (g m) :=
  MatlisDual.mapOp_apply g φ m

@[simp] theorem StandardDual.congrLeft_apply {F A M N : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [AddCommGroup N] [Module F N] [Module A N] [IsScalarTower F A N]
    (e : M ≃ₗ[A] N) (φ : StandardDual F N) (m : M) :
    StandardDual.equivDual F M (StandardDual.congrLeft e φ) m =
      StandardDual.equivDual F N φ (e m) := MatlisDual.congr_apply e φ m

@[simp] theorem StandardDual.congrRight_apply {F A M N : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    (e : M ≃ₗ[Aᵐᵒᵖ] N) (φ : StandardDual F N) (m : M) :
    StandardDual.equivDual F M (StandardDual.congrRight e φ) m =
      StandardDual.equivDual F N φ (e m) := MatlisDual.congrOp_apply e φ m

end AuxInstancesAndLemmas

/-! ### Theorem B: Stable–costable tensor–Hom adjunction -/

section StableCostableAdjunction

/-- Forward inclusion for Theorem B: for a skew `(A, B)`-bimodule `M`, `tensorHomEquiv` carries
morphisms $X \otimes_A M \to_B Y$ factoring through projective right `B`-modules to morphisms
$X \to_A \mathrm{Hom}_B(M, Y)$ factoring through injective right `A`-modules. -/
theorem tensorHomEquiv_mem_injFactorSubmodule {F A B X M Y : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (hM : IsSkewBimodule F A B M) {f : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y}
    (hf : f ∈ projFactorSubmodule F B (RightTensor F A X M) Y) :
    tensorHomEquiv F A B X M Y f ∈ injFactorSubmodule F A X (RightHom F B M Y) := by
  obtain ⟨n, g, h, rfl⟩ := exists_fin_factor_of_mem_projFactorSubmodule hf
  have hInj : Module.Injective Aᵐᵒᵖ (RightHom F B M (Fin n → Bᵐᵒᵖ)) :=
    injective_rightHom_of_projective hM
  refine ⟨RightHom F B M (Fin n → Bᵐᵒᵖ), inferInstance, inferInstance, hInj,
    tensorHomEquiv F A B X M (Fin n → Bᵐᵒᵖ) g, RightHom.mapRight A h, ?_⟩
  ext x m
  simp

/-- Inverse inclusion for Theorem B: for a skew `(A, B)`-bimodule `M`, `(tensorHomEquiv).symm`
carries morphisms $X \to_A \mathrm{Hom}_B(M, Y)$ factoring through injective right `A`-modules to
morphisms $X \otimes_A M \to_B Y$ factoring through projective right `B`-modules. -/
theorem tensorHomEquiv_symm_mem_projFactorSubmodule {F A B X M Y : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (hM : IsSkewBimodule F A B M) {ξ : X →ₗ[Aᵐᵒᵖ] RightHom F B M Y}
    (hξ : ξ ∈ injFactorSubmodule F A X (RightHom F B M Y)) :
    (tensorHomEquiv F A B X M Y).symm ξ ∈ projFactorSubmodule F B (RightTensor F A X M) Y := by
  obtain ⟨ζ, rfl⟩ := factors_through_injectiveHull_of_mem_injFactorSubmodule hξ
  let J := injectiveHull F A X
  have hProj : Module.Projective Bᵐᵒᵖ (RightTensor F A J M) :=
    projective_rightTensor_of_injective hM
  let g : RightTensor F A X M →ₗ[Bᵐᵒᵖ] RightTensor F A J M :=
    RightTensor.map (injectiveHullι F A X) (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)
  let k : RightTensor F A J M →ₗ[Bᵐᵒᵖ] Y := (tensorHomEquiv F A B J M Y).symm ζ
  refine ⟨RightTensor F A J M, inferInstance, inferInstance, hProj, g, k, ?_⟩
  apply (tensorHomEquiv F A B X M Y).injective
  rw [LinearEquiv.apply_symm_apply]
  ext x m
  simp [g, k]

/-- Exact subspace correspondence under `tensorHomEquiv`:
$\Phi_{X, Y}(\mathrm{PHom}_B(X \otimes_A M, Y)) = \mathrm{IHom}_A(X, \mathrm{Hom}_B(M, Y))$. -/
theorem map_projFactorSubmodule_tensorHomEquiv {F A B X M Y : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (hM : IsSkewBimodule F A B M) :
    have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
    have : SMulCommClass Aᵐᵒᵖ F (RightHom F B M Y) := SMulCommClass.symm F Aᵐᵒᵖ _
    (projFactorSubmodule F B (RightTensor F A X M) Y).map
      (tensorHomEquiv F A B X M Y).toLinearMap =
      injFactorSubmodule F A X (RightHom F B M Y) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  have : SMulCommClass Aᵐᵒᵖ F (RightHom F B M Y) := SMulCommClass.symm F Aᵐᵒᵖ _
  ext ξ
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ tensorHomEquiv_mem_injFactorSubmodule hM hf, fun hξ ↦
    ⟨(tensorHomEquiv F A B X M Y).symm ξ, tensorHomEquiv_symm_mem_projFactorSubmodule hM hξ,
      (tensorHomEquiv F A B X M Y).apply_symm_apply ξ⟩⟩

/-- **Theorem B (Stable–Costable Tensor–Hom Adjunction)**: over finite-dimensional `F`-algebras
`A` and `B`, if `M` is a finitely generated skew `(A, B)`-bimodule, `X` is a finitely generated
right `A`-module, and `Y` is a right `B`-module, there is a canonical `F`-linear isomorphism
$\underline{\mathrm{Hom}}_B(X \otimes_A M, Y) \simeq_F
\overline{\mathrm{Hom}}_A(X, \mathrm{Hom}_B(M, Y))$. -/
noncomputable def stableCostableTensorHomEquiv (F A B X M Y : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (hM : IsSkewBimodule F A B M) :
    StableHom F B (RightTensor F A X M) Y ≃ₗ[F] CostableHom F A X (RightHom F B M Y) := by
  let _ : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  let _ : SMulCommClass Aᵐᵒᵖ F (RightHom F B M Y) := SMulCommClass.symm F Aᵐᵒᵖ _
  let p := projFactorSubmodule F B (RightTensor F A X M) Y
  let q := injFactorSubmodule F A X (RightHom F B M Y)
  let e := tensorHomEquiv F A B X M Y
  let fwd : StableHom F B (RightTensor F A X M) Y →ₗ[F] CostableHom F A X (RightHom F B M Y) :=
    Submodule.mapQ p q e.toLinearMap fun _ hf ↦ tensorHomEquiv_mem_injFactorSubmodule hM hf
  let bwd : CostableHom F A X (RightHom F B M Y) →ₗ[F] StableHom F B (RightTensor F A X M) Y :=
    Submodule.mapQ q p e.symm.toLinearMap
      fun _ hξ ↦ tensorHomEquiv_symm_mem_projFactorSubmodule hM hξ
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on q z fun ξ ↦
      congrArg Submodule.Quotient.mk (e.apply_symm_apply ξ))
    (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on p z fun f ↦
      congrArg Submodule.Quotient.mk (e.symm_apply_apply f))

@[simp]
theorem stableCostableTensorHomEquiv_mkQ {F A B X M Y : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (hM : IsSkewBimodule F A B M) (f : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y) :
    stableCostableTensorHomEquiv F A B X M Y hM
        (StableHom.mkQ F B (RightTensor F A X M) Y f) =
      CostableHom.mkQ F A X (RightHom F B M Y) (tensorHomEquiv F A B X M Y f) :=
  (rfl)

/-- **Naturality of Theorem B**: `stableCostableTensorHomEquiv` is natural contravariantly in
finitely generated right `A`-modules `X` and covariantly in right `B`-modules `Y`. -/
theorem stableCostableTensorHomEquiv_naturality {F A B X X' M Y Y' : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [Module.Finite Aᵐᵒᵖ X']
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y'] [IsScalarTower F Bᵐᵒᵖ Y']
    (hM : IsSkewBimodule F A B M) (u : X' →ₗ[Aᵐᵒᵖ] X) (v : Y →ₗ[Bᵐᵒᵖ] Y')
    (z : StableHom F B (RightTensor F A X M) Y) :
    stableCostableTensorHomEquiv F A B X' M Y' hM
        (StableHom.map (RightTensor.map u (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)) v z) =
      CostableHom.map u (RightHom.mapRight A v)
        (stableCostableTensorHomEquiv F A B X M Y hM z) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  refine Submodule.Quotient.induction_on
    (projFactorSubmodule F B (RightTensor F A X M) Y) z fun f ↦ ?_
  change stableCostableTensorHomEquiv F A B X' M Y' hM
      (StableHom.map (RightTensor.map u (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)) v
        (StableHom.mkQ F B (RightTensor F A X M) Y f)) =
    CostableHom.map u (RightHom.mapRight A v)
      (stableCostableTensorHomEquiv F A B X M Y hM
        (StableHom.mkQ F B (RightTensor F A X M) Y f))
  rw [StableHom.map_mkQ, stableCostableTensorHomEquiv_mkQ, stableCostableTensorHomEquiv_mkQ,
    CostableHom.map_mkQ, tensorHomEquiv_naturality]

end StableCostableAdjunction

/-! ### Injective-hull Hom-dimension multiplicity via `StandardDual` -/

section InjectiveHomMultiplicity

/-- Right-annihilator submodule $\{x \in N \mid \forall \varphi \in U, \varphi(x) = 0\}$ of a
left `A`-submodule $U \le N^*$. -/
def annRight (F A N : Type u) [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    (U : Submodule A (StandardDual F N)) : Submodule Aᵐᵒᵖ N where
  carrier := {x : N | ∀ φ ∈ U, StandardDual.equivDual F N φ x = 0}
  zero_mem' φ _ := map_zero _
  add_mem' {x y} hx hy φ hφ := by rw [map_add, hx φ hφ, hy φ hφ, add_zero]
  smul_mem' a {x} hx φ hφ := by
    rw [← op_unop a, ← StandardDual.smul_left_apply]
    exact hx (a.unop • φ) (U.smul_mem a.unop hφ)

/-- Dual-annihilator submodule $\{\varphi \in N^* \mid \forall x \in W, \varphi(x) = 0\}$ of a
right `A`-submodule $W \le N$. -/
def annDual (F A N : Type u) [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    (W : Submodule Aᵐᵒᵖ N) : Submodule A (StandardDual F N) where
  carrier := {φ : StandardDual F N | ∀ x ∈ W, StandardDual.equivDual F N φ x = 0}
  zero_mem' _ _ := by simp
  add_mem' {φ ψ} hφ hψ x hx := by simp [hφ x hx, hψ x hx]
  smul_mem' a {φ} hφ x hx := by
    rw [StandardDual.smul_left_apply]
    exact hφ (op a • x) (W.smul_mem (op a) hx)

/-- Double-annihilator identity $\mathrm{annRight}(\mathrm{annDual}(W)) = W$ for any right
`A`-submodule $W \le N$ over a field `F`. -/
theorem annRight_annDual (F A N : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    (W : Submodule Aᵐᵒᵖ N) :
    annRight F A N (annDual F A N W) = W := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx φ hφ ↦ hφ x hx⟩
  let WF : Submodule F N := W.restrictScalars F
  have hmk0 : WF.mkQ x = 0 := (Module.forall_dual_apply_eq_zero_iff F (WF.mkQ x)).mp fun f ↦ by
    let φ : StandardDual F N := (StandardDual.equivDual F N).symm (f ∘ₗ WF.mkQ)
    have hφ : φ ∈ annDual F A N W := fun w hw ↦ by
      have hw0 : WF.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero WF).mpr hw
      simp [φ, hw0]
    simpa [φ] using hx φ hφ
  exact (Submodule.Quotient.mk_eq_zero WF).mp hmk0

/-- Double-annihilator identity $\mathrm{annDual}(\mathrm{annRight}(U)) = U$ for any left
`A`-submodule $U \le N^*$ when `N` is finite-dimensional over `F`. -/
theorem annDual_annRight (F A N : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    [FiniteDimensional F N] (U : Submodule A (StandardDual F N)) :
    annDual F A N (annRight F A N U) = U := by
  ext φ
  refine ⟨fun hφ ↦ ?_, fun hφ x hx ↦ hx φ hφ⟩
  let UF : Submodule F (StandardDual F N) := U.restrictScalars F
  have hmk0 : UF.mkQ φ = 0 := (Module.forall_dual_apply_eq_zero_iff F (UF.mkQ φ)).mp fun f ↦ by
    let Ψ : StandardDual F (StandardDual F N) :=
      (StandardDual.equivDual F (StandardDual F N)).symm (f ∘ₗ UF.mkQ)
    let x : N := (StandardDual.bidualEquivRight F A N).symm Ψ
    have hx_eval : ∀ ψ : StandardDual F N, StandardDual.equivDual F N ψ x = f (UF.mkQ ψ) :=
      fun ψ ↦ by
        rw [← StandardDual.bidualEquivRight_apply F A N x ψ]
        simp [x, Ψ]
    have hx : x ∈ annRight F A N U := fun ψ hψ ↦ by
      have hψ0 : UF.mkQ ψ = 0 := (Submodule.Quotient.mk_eq_zero UF).mpr hψ
      rw [hx_eval ψ, hψ0, map_zero]
    rw [← hx_eval φ]
    exact hφ x hx
  exact (Submodule.Quotient.mk_eq_zero UF).mp hmk0

/-- Order-reversing isomorphism between left `A`-submodules of $N^*$ and right `A`-submodules of a
finite-dimensional right `A`-module `N`. -/
noncomputable def submoduleStandardDualOrderIso (F A N : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N]
    [FiniteDimensional F N] :
    Submodule A (StandardDual F N) ≃o (Submodule Aᵐᵒᵖ N)ᵒᵈ where
  toFun U := OrderDual.toDual (annRight F A N U)
  invFun W := annDual F A N (OrderDual.ofDual W)
  left_inv := annDual_annRight F A N
  right_inv W := congrArg OrderDual.toDual (annRight_annDual F A N (OrderDual.ofDual W))
  map_rel_iff' {U₁ U₂} :=
    ⟨fun h φ hφ ↦ by
      rw [← annDual_annRight F A N U₂]
      exact fun x hx ↦ (annDual_annRight F A N U₁ ▸ hφ) x (h hx),
     fun h x hx φ hφ ↦ hx φ (h hφ)⟩

/-- Over a finite-dimensional `F`-algebra `A`, the standard dual $S^*$ of a simple right `A`-module
`S` is a simple left `A`-module. -/
theorem isSimpleModule_standardDual_of_isSimple (F A S : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
    [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] :
    IsSimpleModule A (StandardDual F S) := by
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  let e := submoduleStandardDualOrderIso F A S
  have hne : (⊥ : Submodule A (StandardDual F S)) ≠ ⊤ :=
    fun h ↦ bot_ne_top (by simpa only [e.map_bot, e.map_top] using congrArg e h)
  exact {
    exists_pair_ne := ⟨⊥, ⊤, hne⟩
    eq_bot_or_eq_top := fun U ↦ by
      rcases eq_bot_or_eq_top (e U) with h | h
      · exact Or.inl (e.injective (h.trans e.map_bot.symm))
      · exact Or.inr (e.injective (h.trans e.map_top.symm))
  }

/-- Over a finite-dimensional `F`-algebra `A`, the standard dual of `injectiveHullι F A S` is a
projective cover of the simple left `A`-module `StandardDual F S`. -/
theorem isProjectiveCover_mapRight_injectiveHullι (F A S : Type u) [Field F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
    [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] :
    IsProjectiveCover (StandardDual.mapRight (F := F) (injectiveHullι F A S)) := by
  let I := injectiveHull F A S
  let ι := injectiveHullι F A S
  have henv := isInjectiveEnvelope_injectiveHullι F A S
  have hProj : Module.Projective A (StandardDual F I) :=
    (StandardDual.equivDual F I).moduleProjective_of_dual_injective StandardDual.smul_left_apply
  have hSurj : Function.Surjective (StandardDual.mapRight (F := F) ι) := fun ψ ↦ by
    obtain ⟨g, hg⟩ := Module.Injective.extension_property F F S I (ι.restrictScalars F)
      henv.injective (StandardDual.equivDual F S ψ)
    refine ⟨(StandardDual.equivDual F I).symm g, StandardDual.ext fun s ↦ ?_⟩
    rw [StandardDual.mapRight_apply]
    change StandardDual.equivDual F I ((StandardDual.equivDual F I).symm g) (ι s) =
      StandardDual.equivDual F S ψ s
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hg s
  have hSup : IsSuperfluous (LinearMap.ker (StandardDual.mapRight (F := F) ι)) := by
    rw [isSuperfluous_iff]
    intro K hK
    have hdisj : LinearMap.range ι ⊓ annRight F A I K = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      rintro y ⟨⟨s, rfl⟩, hyK⟩
      refine (Module.forall_dual_apply_eq_zero_iff F (ι s)).mp fun f ↦ ?_
      let ψ : StandardDual F I := (StandardDual.equivDual F I).symm f
      have hψ : ψ ∈ LinearMap.ker (StandardDual.mapRight (F := F) ι) ⊔ K :=
        hK ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hψ with ⟨φ₁, hφ₁, φ₂, hφ₂, hsum⟩
      have h1 : StandardDual.equivDual F I φ₁ (ι s) = 0 := by
        rw [← StandardDual.mapRight_apply, LinearMap.mem_ker.mp hφ₁, map_zero,
          LinearMap.zero_apply]
      have h2 : StandardDual.equivDual F I φ₂ (ι s) = 0 := hyK φ₂ hφ₂
      have hf : f (ι s) = StandardDual.equivDual F I ψ (ι s) := by simp [ψ]
      rw [hf, ← hsum, map_add, LinearMap.add_apply, h1, h2, add_zero]
    have hannK : annRight F A I K = ⊥ := isEssential_iff.mp henv.isEssential_range _ hdisj
    have hannTop : annRight F A I ⊤ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy ↦
      (Module.forall_dual_apply_eq_zero_iff F y).mp fun f ↦ by
        simpa using hy ((StandardDual.equivDual F I).symm f) Submodule.mem_top
    exact (submoduleStandardDualOrderIso F A I).injective
      (congrArg OrderDual.toDual (hannK.trans hannTop.symm))
  exact { projective := hProj, surjective := hSurj, isSuperfluous_ker := hSup }

/-- Contravariant `F`-linear isomorphism $\mathrm{Hom}_A(M, N) \simeq_F \mathrm{Hom}_A(N^*, M^*)$
for finite-dimensional right `A`-modules `M` and `N`. -/
noncomputable def standardDualHomEquivRight (F A M N : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ N] [IsScalarTower F Aᵐᵒᵖ N] [FiniteDimensional F N] :
    have : SMulCommClass Aᵐᵒᵖ F N := SMulCommClass.symm F Aᵐᵒᵖ N
    have : SMulCommClass A F (StandardDual F M) := SMulCommClass.symm F A _
    (M →ₗ[Aᵐᵒᵖ] N) ≃ₗ[F] (StandardDual F N →ₗ[A] StandardDual F M) := by
  let _ : SMulCommClass Aᵐᵒᵖ F N := SMulCommClass.symm F Aᵐᵒᵖ N
  let _ : SMulCommClass A F (StandardDual F M) := SMulCommClass.symm F A _
  let evM := StandardDual.bidualEquivRight F A M
  let evN := StandardDual.bidualEquivRight F A N
  refine LinearEquiv.ofLinearMap
    { toFun := fun g ↦ StandardDual.mapRight g
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun φ ↦ StandardDual.ext fun m ↦ by simp
      map_smul' := fun c g ↦ LinearMap.ext fun φ ↦ StandardDual.ext fun m ↦ by simp }
    { toFun := fun ψ ↦ evN.symm.toLinearMap ∘ₗ StandardDual.mapLeft ψ ∘ₗ evM.toLinearMap
      map_add' := fun ψ₁ ψ₂ ↦ LinearMap.ext fun m ↦ evN.injective (by ext φ; simp [evN])
      map_smul' := fun c ψ ↦ LinearMap.ext fun m ↦ evN.injective <| StandardDual.ext fun φ ↦ by
        dsimp only [evN, evM]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
          LinearEquiv.apply_symm_apply, RingHom.id_apply, StandardDual.mapLeft_apply,
          StandardDual.bidualEquivRight_apply, map_smul, smul_eq_mul]
        rw [← StandardDual.bidualEquivRight_apply F A N]
        simp }
    (LinearMap.ext fun ψ ↦ LinearMap.ext fun φ ↦ StandardDual.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, StandardDual.mapRight_apply,
        LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [← StandardDual.bidualEquivRight_apply F A N]
      change StandardDual.equivDual F _ (evN (evN.symm (StandardDual.mapLeft ψ (evM m)))) φ = _
      rw [LinearEquiv.apply_symm_apply, StandardDual.mapLeft_apply]
      exact StandardDual.bidualEquivRight_apply F A M m (ψ φ))
    (LinearMap.ext fun g ↦ LinearMap.ext fun m ↦ evN.injective (by ext φ; simp [evN, evM]))

/-- Compatibility of `StandardDual` with binary products of right `A`-modules. -/
noncomputable def prodStandardDualEquivLeft (F A M₁ M₂ : Type u) [CommRing F] [Ring A]
    [Algebra F A] [AddCommGroup M₁] [Module F M₁] [Module Aᵐᵒᵖ M₁] [IsScalarTower F Aᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module F M₂] [Module Aᵐᵒᵖ M₂] [IsScalarTower F Aᵐᵒᵖ M₂] :
    StandardDual F (M₁ × M₂) ≃ₗ[A] (StandardDual F M₁ × StandardDual F M₂) :=
  LinearEquiv.ofLinearMap
    { toFun := fun φ ↦
        (StandardDual.mapRight (LinearMap.inl Aᵐᵒᵖ M₁ M₂) φ,
         StandardDual.mapRight (LinearMap.inr Aᵐᵒᵖ M₁ M₂) φ)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp) }
    { toFun := fun p ↦
        StandardDual.mapRight (LinearMap.fst Aᵐᵒᵖ M₁ M₂) p.1 +
          StandardDual.mapRight (LinearMap.snd Aᵐᵒᵖ M₁ M₂) p.2
      map_add' := fun _ _ ↦ by simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by simp [smul_add] }
    (LinearMap.ext fun ⟨φ₁, φ₂⟩ ↦ Prod.ext
      (StandardDual.ext fun m₁ ↦ by simp)
      (StandardDual.ext fun m₂ ↦ by simp))
    (LinearMap.ext fun φ ↦ StandardDual.ext fun ⟨m₁, m₂⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        LinearMap.add_apply, StandardDual.mapRight_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.id_apply]
      rw [← map_add]
      congr 1
      ext <;> simp)

/-- Indecomposability of a finite-dimensional right `A`-module transfers to its standard dual. -/
theorem isIndecomposableModule_standardDual {F A M : Type u} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M] [FiniteDimensional F M]
    (hM : IsIndecomposableModule Aᵐᵒᵖ M) :
    IsIndecomposableModule A (StandardDual F M) := by
  have : Nontrivial M := hM.nontrivial
  have : Nontrivial (StandardDual F M) :=
    not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
      have : Subsingleton (StandardDual F (StandardDual F M)) :=
        (StandardDual.equivDual F (StandardDual F M)).toEquiv.subsingleton
      have : Subsingleton M := (StandardDual.bidualEquivRight F A M).toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton M
  let e := submoduleStandardDualOrderIso F A M
  refine isIndecomposableModule_of_forall_isCompl fun U V hUV ↦ ?_
  have hUV' : IsCompl (OrderDual.ofDual (e V)) (OrderDual.ofDual (e U)) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · have hsup := congrArg e hUV.sup_eq_top
      rw [e.map_sup, e.map_top] at hsup
      have h1 : OrderDual.ofDual (e U ⊔ e V) = OrderDual.ofDual (⊤ : (Submodule Aᵐᵒᵖ M)ᵒᵈ) :=
        congrArg OrderDual.ofDual hsup
      simpa [inf_comm] using h1
    · have hinf := congrArg e hUV.inf_eq_bot
      rw [e.map_inf, e.map_bot] at hinf
      have h1 : OrderDual.ofDual (e U ⊓ e V) = OrderDual.ofDual (⊥ : (Submodule Aᵐᵒᵖ M)ᵒᵈ) :=
        congrArg OrderDual.ofDual hinf
      simpa [sup_comm] using h1
  have hannTop : annRight F A M ⊤ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy ↦
    (Module.forall_dual_apply_eq_zero_iff F y).mp fun f ↦ by
      simpa using hy ((StandardDual.equivDual F M).symm f) Submodule.mem_top
  rcases hM.eq_bot_or_eq_bot hUV' with hVbot | hUbot
  · have hVtop : V = ⊤ :=
      e.injective (congrArg OrderDual.toDual (hVbot.trans hannTop.symm))
    exact Or.inl (by simpa [hVtop] using hUV.inf_eq_bot)
  · have hUtop : U = ⊤ :=
      e.injective (congrArg OrderDual.toDual (hUbot.trans hannTop.symm))
    exact Or.inr (by simpa [hUtop] using hUV.inf_eq_bot)

/-- `StandardDual` preserves Krull–Schmidt multiplicities across finite-dimensional right
`A`-modules. -/
theorem indecomposableMultiplicity_standardDual (F A M K : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M] [FiniteDimensional F M]
    [AddCommGroup K] [Module F K] [Module Aᵐᵒᵖ K] [IsScalarTower F Aᵐᵒᵖ K] [FiniteDimensional F K]
    [IsArtinian Aᵐᵒᵖ M] :
    indecomposableMultiplicity A (StandardDual F M) (StandardDual F K) =
      indecomposableMultiplicity Aᵐᵒᵖ M K := by
  have h1 : ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M]
      [IsScalarTower F Aᵐᵒᵖ M] [FiniteDimensional F M] [IsArtinian Aᵐᵒᵖ M],
      Module.finrank F M = n →
      indecomposableMultiplicity A (StandardDual F M) (StandardDual F K) =
        indecomposableMultiplicity Aᵐᵒᵖ M K := by
    intro n
    refine Nat.strongRecOn n fun n ih M _ _ _ _ _ _ hn ↦ ?_
    let _ : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower F inferInstance
    by_cases hsub : Subsingleton M
    · have : Subsingleton (StandardDual F M) :=
        (StandardDual.equivDual F M).toEquiv.subsingleton
      simp
    · have hNontriv : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hind : IsIndecomposableModule Aᵐᵒᵖ M
      · have hindD : IsIndecomposableModule A (StandardDual F M) :=
          isIndecomposableModule_standardDual hind
        by_cases hMK : Nonempty (M ≃ₗ[Aᵐᵒᵖ] K)
        · obtain ⟨eMK⟩ := hMK
          rw [indecomposableMultiplicity_self hind eMK,
            indecomposableMultiplicity_self hindD (StandardDual.congrRight eMK.symm)]
        · have hEmpty : IsEmpty (M ≃ₗ[Aᵐᵒᵖ] K) := not_nonempty_iff.mp hMK
          have hEmptyD : IsEmpty (StandardDual F M ≃ₗ[A] StandardDual F K) :=
            ⟨fun eD ↦ hEmpty.false ((StandardDual.bidualEquivRight F A M).trans
              ((StandardDual.congrLeft eD).symm.trans
                (StandardDual.bidualEquivRight F A K).symm))⟩
          rw [indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hind hEmpty,
            indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hindD hEmptyD]
      · have hnot : ¬ ∀ U V : Submodule Aᵐᵒᵖ M, IsCompl U V → U = ⊥ ∨ V = ⊥ := fun hall ↦
          hind (isIndecomposableModule_iff_nontrivial_and_forall_isCompl.mpr ⟨hNontriv, hall⟩)
        simp only [not_forall, not_or] at hnot
        obtain ⟨U, V, hUV, hU0, hV0⟩ := hnot
        have : FiniteDimensional F U :=
          Module.Finite.of_injective (U.subtype.restrictScalars F) U.injective_subtype
        have : FiniteDimensional F V :=
          Module.Finite.of_injective (V.subtype.restrictScalars F) V.injective_subtype
        have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
        have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
        have hUpos : 0 < Module.finrank F U := Module.finrank_pos
        have hVpos : 0 < Module.finrank F V := Module.finrank_pos
        let eM : M ≃ₗ[Aᵐᵒᵖ] (U × V) := (Submodule.prodEquivOfIsCompl U V hUV).symm
        let eMF : M ≃ₗ[F] (U × V) := LinearEquiv.ofBijective
          { toFun := eM, map_add' := eM.map_add, map_smul' := fun c x ↦ by
              rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c x, eM.map_smul]
              exact Prod.ext (Subtype.ext (IsScalarTower.algebraMap_smul Aᵐᵒᵖ c _))
                (Subtype.ext (IsScalarTower.algebraMap_smul Aᵐᵒᵖ c _)) } eM.bijective
        have hsum := hn ▸ eMF.finrank_eq.trans (Module.finrank_prod (R := F) (M := U) (M' := V))
        have hUlt : Module.finrank F U < n := by omega
        have hVlt : Module.finrank F V < n := by omega
        let _ : IsArtinian Aᵐᵒᵖ U := isArtinian_of_tower F inferInstance
        let _ : IsNoetherian Aᵐᵒᵖ U := isNoetherian_of_tower F inferInstance
        let _ : IsArtinian Aᵐᵒᵖ V := isArtinian_of_tower F inferInstance
        let _ : IsNoetherian Aᵐᵒᵖ V := isNoetherian_of_tower F inferInstance
        let eDM : StandardDual F M ≃ₗ[A] (StandardDual F U × StandardDual F V) :=
          (StandardDual.congrRight eM.symm).trans (prodStandardDualEquivLeft F A U V)
        rw [indecomposableMultiplicity_eq_of_linearEquiv (N := StandardDual F K) eDM,
          indecomposableMultiplicity_prod,
          indecomposableMultiplicity_eq_of_linearEquiv (N := K) eM,
          indecomposableMultiplicity_prod,
          ih (Module.finrank F U) hUlt U rfl,
          ih (Module.finrank F V) hVlt V rfl]
  exact h1 (Module.finrank F M) M rfl

/-- **Injective-Hull Hom-Dimension Multiplicity Formula**: over a finite-dimensional `F`-algebra
`A`, for every simple right `A`-module `S` and finitely generated injective right `A`-module `J`,
$\dim_F \mathrm{Hom}_A(S, J) = [I(S) \mid J] \cdot \dim_F \mathrm{End}_A(S)$. -/
theorem finrank_linearMap_eq_multiplicity_injectiveHull_mul_finrank_end (F A S J : Type u)
    [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup J] [Module F J] [Module Aᵐᵒᵖ J] [IsScalarTower F Aᵐᵒᵖ J]
    [Module.Finite Aᵐᵒᵖ J] [Module.Injective Aᵐᵒᵖ J] [SMulCommClass Aᵐᵒᵖ F J]
    [IsArtinian Aᵐᵒᵖ J] :
    Module.finrank F (S →ₗ[Aᵐᵒᵖ] J) =
      indecomposableMultiplicity Aᵐᵒᵖ J (injectiveHull F A S) *
        Module.finrank F (Module.End Aᵐᵒᵖ S) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  have : FiniteDimensional F J := Module.Finite.trans Aᵐᵒᵖ J
  let _ : SMulCommClass Aᵐᵒᵖ F S := SMulCommClass.symm F Aᵐᵒᵖ S
  let _ : SMulCommClass A F (StandardDual F S) := SMulCommClass.symm F A _
  let _ : IsArtinianRing A := isArtinian_of_tower F inferInstance
  let _ : IsSimpleModule A (StandardDual F S) := isSimpleModule_standardDual_of_isSimple F A S
  let _ : Module.Finite A (StandardDual F J) :=
    Module.Finite.of_restrictScalars_finite F A (StandardDual F J)
  let _ : Module.Projective A (StandardDual F J) :=
    (StandardDual.equivDual F J).moduleProjective_of_dual_injective StandardDual.smul_left_apply
  let eEnd : Module.End Aᵐᵒᵖ S ≃ₗ[F] Module.End A (StandardDual F S) :=
    standardDualHomEquivRight F A S S
  have : FiniteDimensional F (Module.End Aᵐᵒᵖ S) := finiteDimensional_linearMap_right F A S S
  have : FiniteDimensional F (Module.End A (StandardDual F S)) :=
    LinearEquiv.finiteDimensional eEnd
  have hcov := isProjectiveCover_mapRight_injectiveHullι F A S
  have h1 := (standardDualHomEquivRight F A S J).finrank_eq
  have h2 := hcov.finrank_linearMap_eq_multiplicity_mul_finrank_end F (Q := StandardDual F J)
  have h3 := indecomposableMultiplicity_standardDual F A J (injectiveHull F A S)
  have h4 := eEnd.finrank_eq.symm
  exact h1.trans (h2.trans (by rw [h3, h4]))

end InjectiveHomMultiplicity

/-! ### Theorem A and general-field reciprocity (Section 3, Remark 3.2 and Theorem A) -/

section Reciprocity

/-- **General-Field Reciprocity Formula**: over an arbitrary field `F`, if `A` and `B` are
finite-dimensional `F`-algebras, `M` is a finitely generated skew `(A, B)`-bimodule, `S` is a
simple right `A`-module, and `T` is a simple right `B`-module, then
$[P(T) \mid S \otimes_A M] \cdot \dim_F \mathrm{End}_B(T) =
[I(S) \mid \mathrm{Hom}_B(M, T)] \cdot \dim_F \mathrm{End}_A(S)$. -/
theorem reciprocity_mul_finrank_end {F A B M S T : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hM : IsSkewBimodule F A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) (projectiveCover F B T) *
        Module.finrank F (Module.End Bᵐᵒᵖ T) =
      indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B M T) (injectiveHull F A S) *
        Module.finrank F (Module.End Aᵐᵒᵖ S) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  have : FiniteDimensional F T := finiteDimensional_of_isSimpleModule F B T
  let _ : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  let _ : SMulCommClass Aᵐᵒᵖ F S := SMulCommClass.symm F Aᵐᵒᵖ S
  let X₀ := RightTensor F A S M
  let Y₀ := RightHom F B M T
  let _ : SMulCommClass Aᵐᵒᵖ F Y₀ := SMulCommClass.symm F Aᵐᵒᵖ Y₀
  let _ : SMulCommClass Aᵐᵒᵖ F (injFree F A Y₀) := SMulCommClass.symm F Aᵐᵒᵖ _
  let _ : SMulCommClass Aᵐᵒᵖ F (injPart F A Y₀) := SMulCommClass.symm F Aᵐᵒᵖ _
  let _ : IsArtinianRing Bᵐᵒᵖ := isArtinian_of_tower F inferInstance
  let _ : IsArtinian Bᵐᵒᵖ (projFree F B X₀) := isArtinian_right_of_finite F B (projFree F B X₀)
  let _ : IsNoetherian Bᵐᵒᵖ (projFree F B X₀) := isNoetherian_right_of_finite F B (projFree F B X₀)
  let _ : IsArtinian Bᵐᵒᵖ (projPart F B X₀) := isArtinian_right_of_finite F B (projPart F B X₀)
  let _ : IsNoetherian Bᵐᵒᵖ (projPart F B X₀) := isNoetherian_right_of_finite F B (projPart F B X₀)
  let _ : IsArtinian Aᵐᵒᵖ (injFree F A Y₀) := isArtinian_right_of_finite F A (injFree F A Y₀)
  let _ : IsNoetherian Aᵐᵒᵖ (injFree F A Y₀) := isNoetherian_right_of_finite F A (injFree F A Y₀)
  let _ : IsArtinian Aᵐᵒᵖ (injPart F A Y₀) := isArtinian_right_of_finite F A (injPart F A Y₀)
  let _ : IsNoetherian Aᵐᵒᵖ (injPart F A Y₀) := isNoetherian_right_of_finite F A (injPart F A Y₀)
  have : FiniteDimensional F (Module.End Bᵐᵒᵖ T) := finiteDimensional_linearMap_right F B T T
  have : FiniteDimensional F (projFree F B X₀) := Module.Finite.trans Bᵐᵒᵖ (projFree F B X₀)
  have : FiniteDimensional F (projPart F B X₀) := Module.Finite.trans Bᵐᵒᵖ (projPart F B X₀)
  have : FiniteDimensional F (projFree F B X₀ →ₗ[Bᵐᵒᵖ] T) :=
    finiteDimensional_linearMap_right F B (projFree F B X₀) T
  have : FiniteDimensional F (projPart F B X₀ →ₗ[Bᵐᵒᵖ] T) :=
    finiteDimensional_linearMap_right F B (projPart F B X₀) T
  have : FiniteDimensional F (injFree F A Y₀) := Module.Finite.trans Aᵐᵒᵖ (injFree F A Y₀)
  have : FiniteDimensional F (injPart F A Y₀) := Module.Finite.trans Aᵐᵒᵖ (injPart F A Y₀)
  have : FiniteDimensional F (S →ₗ[Aᵐᵒᵖ] injFree F A Y₀) :=
    finiteDimensional_linearMap_right F A S (injFree F A Y₀)
  have : FiniteDimensional F (S →ₗ[Aᵐᵒᵖ] injPart F A Y₀) :=
    finiteDimensional_linearMap_right F A S (injPart F A Y₀)
  let eX₀ := projFreeProdEquiv F B X₀
  let eHomB : (X₀ →ₗ[Bᵐᵒᵖ] T) ≃ₗ[F]
      ((projFree F B X₀ →ₗ[Bᵐᵒᵖ] T) × (projPart F B X₀ →ₗ[Bᵐᵒᵖ] T)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun f ↦
          (f ∘ₗ eX₀.symm.toLinearMap ∘ₗ LinearMap.inl Bᵐᵒᵖ _ _,
           f ∘ₗ eX₀.symm.toLinearMap ∘ₗ LinearMap.inr Bᵐᵒᵖ _ _)
        map_add' := fun _ _ ↦ Prod.ext (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ Prod.ext (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) }
      { toFun := fun p ↦ (p.1.coprod p.2) ∘ₗ eX₀.toLinearMap
        map_add' := fun _ _ ↦ LinearMap.ext fun x ↦ by simp [add_add_add_comm]
        map_smul' := fun _ _ ↦ LinearMap.ext fun x ↦ by simp [smul_add] }
      (LinearMap.ext fun ⟨g₁, g₂⟩ ↦ Prod.ext
        (LinearMap.ext fun u ↦ by simp) (LinearMap.ext fun v ↦ by simp))
      (LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coprod_apply,
          LinearEquiv.coe_coe, LinearMap.id_apply]
        rw [← map_add, ← map_add]
        congr 1
        apply eX₀.injective
        ext <;> simp)
  let eY₀ := injFreeProdEquiv F A Y₀
  let eHomA : (S →ₗ[Aᵐᵒᵖ] Y₀) ≃ₗ[F]
      ((S →ₗ[Aᵐᵒᵖ] injFree F A Y₀) × (S →ₗ[Aᵐᵒᵖ] injPart F A Y₀)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun f ↦
          (LinearMap.fst Aᵐᵒᵖ _ _ ∘ₗ eY₀.toLinearMap ∘ₗ f,
           LinearMap.snd Aᵐᵒᵖ _ _ ∘ₗ eY₀.toLinearMap ∘ₗ f)
        map_add' := fun _ _ ↦ Prod.ext (LinearMap.ext fun _ ↦ by simp)
          (LinearMap.ext fun _ ↦ by simp)
        map_smul' := fun c f ↦ Prod.ext
          (LinearMap.ext fun s ↦ by
            change LinearMap.fst Aᵐᵒᵖ _ _ (eY₀ (c • f s)) = c • LinearMap.fst Aᵐᵒᵖ _ _ (eY₀ (f s))
            rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (f s), eY₀.map_smul,
              LinearMap.map_smul, IsScalarTower.algebraMap_smul])
          (LinearMap.ext fun s ↦ by
            change LinearMap.snd Aᵐᵒᵖ _ _ (eY₀ (c • f s)) = c • LinearMap.snd Aᵐᵒᵖ _ _ (eY₀ (f s))
            rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (f s), eY₀.map_smul,
              LinearMap.map_smul, IsScalarTower.algebraMap_smul]) }
      { toFun := fun p ↦
          eY₀.symm.toLinearMap ∘ₗ
            (LinearMap.inl Aᵐᵒᵖ (injFree F A Y₀) (injPart F A Y₀) ∘ₗ p.1 +
              LinearMap.inr Aᵐᵒᵖ (injFree F A Y₀) (injPart F A Y₀) ∘ₗ p.2)
        map_add' := fun p₁ p₂ ↦ LinearMap.ext fun s ↦ by
          simp only [LinearMap.comp_apply, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, map_add]
          abel
        map_smul' := fun c p ↦ LinearMap.ext fun s ↦ by
          change eY₀.symm ((c • p.1 s, 0) + (0, c • p.2 s)) =
            c • eY₀.symm ((p.1 s, 0) + (0, p.2 s))
          have h1 : ((c • p.1 s, (0 : injPart F A Y₀)) + (0, c • p.2 s)) =
              c • ((p.1 s, (0 : injPart F A Y₀)) + (0, p.2 s)) := by simp
          rw [h1, ← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c, eY₀.symm.map_smul,
            IsScalarTower.algebraMap_smul] }
      (LinearMap.ext fun ⟨g₁, g₂⟩ ↦ Prod.ext
        (LinearMap.ext fun s ↦ by simp) (LinearMap.ext fun s ↦ by simp))
      (LinearMap.ext fun f ↦ LinearMap.ext fun s ↦ by
        apply eY₀.injective
        ext <;> simp)
  have hcovT := isProjectiveCover_projectiveCoverπ F B T
  have hPT_zero : indecomposableMultiplicity Bᵐᵒᵖ (projFree F B X₀) (projectiveCover F B T) = 0 :=
    (indecomposableMultiplicity_eq_zero_iff_not_exists_split hcovT.isIndecomposableModule).mpr
      fun ⟨i, r, hri⟩ ↦ by
        have : Subsingleton (projectiveCover F B T) :=
          (isProjectiveFree_projFree F B X₀).subsingleton_of_split hri
        have : Nontrivial (projectiveCover F B T) := hcovT.isIndecomposableModule.nontrivial
        exact false_of_nontrivial_of_subsingleton (projectiveCover F B T)
  have hmultB : indecomposableMultiplicity Bᵐᵒᵖ X₀ (projectiveCover F B T) =
      indecomposableMultiplicity Bᵐᵒᵖ (projPart F B X₀) (projectiveCover F B T) := by
    rw [indecomposableMultiplicity_eq_of_linearEquiv (N := projectiveCover F B T) eX₀,
      indecomposableMultiplicity_prod, hPT_zero, zero_add]
  have hmultA : indecomposableMultiplicity Aᵐᵒᵖ Y₀ (injectiveHull F A S) =
      indecomposableMultiplicity Aᵐᵒᵖ (injPart F A Y₀) (injectiveHull F A S) :=
    indecomposableMultiplicity_eq_of_isInjectiveFree_prod (isInjectiveFree_injFree F A Y₀) eY₀
  have hWhole : Module.finrank F (X₀ →ₗ[Bᵐᵒᵖ] T) = Module.finrank F (S →ₗ[Aᵐᵒᵖ] Y₀) :=
    (tensorHomEquiv F A B S M T).finrank_eq
  have hPart : Module.finrank F (projFree F B X₀ →ₗ[Bᵐᵒᵖ] T) =
      Module.finrank F (S →ₗ[Aᵐᵒᵖ] injFree F A Y₀) :=
    ((stableHomEquivProjFreeHom F B X₀ T).symm.trans
      ((stableCostableTensorHomEquiv F A B S M T hM).trans
        (costableHomEquivInjFreeHom F A S Y₀))).finrank_eq
  have hSplitB : Module.finrank F (X₀ →ₗ[Bᵐᵒᵖ] T) =
      Module.finrank F (projFree F B X₀ →ₗ[Bᵐᵒᵖ] T) +
        indecomposableMultiplicity Bᵐᵒᵖ X₀ (projectiveCover F B T) *
          Module.finrank F (Module.End Bᵐᵒᵖ T) := by
    rw [eHomB.finrank_eq, Module.finrank_prod, hmultB,
      hcovT.finrank_linearMap_eq_multiplicity_mul_finrank_end F (Q := projPart F B X₀)]
  have hSplitA : Module.finrank F (S →ₗ[Aᵐᵒᵖ] Y₀) =
      Module.finrank F (S →ₗ[Aᵐᵒᵖ] injFree F A Y₀) +
        indecomposableMultiplicity Aᵐᵒᵖ Y₀ (injectiveHull F A S) *
          Module.finrank F (Module.End Aᵐᵒᵖ S) := by
    rw [eHomA.finrank_eq, Module.finrank_prod, hmultA,
      finrank_linearMap_eq_multiplicity_injectiveHull_mul_finrank_end F A S (injPart F A Y₀)]
  have hCombined := (hSplitB.symm.trans hWhole).trans hSplitA
  rw [hPart] at hCombined
  exact Nat.add_left_cancel hCombined

/-- **Theorem A (Reciprocity for Projective and Injective Direct Summands)**: over a splitting
field `F` for finite-dimensional algebras `A` and `B`, if `M` is a finitely generated skew
`(A, B)`-bimodule, `S` is a simple right `A`-module, and `T` is a simple right `B`-module, then
$[P(T) \mid S \otimes_A M] = [I(S) \mid \mathrm{Hom}_B(M, T)]$. -/
theorem reciprocity_projective_injective {F A B M S T : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hM : IsSkewBimodule F A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) (projectiveCover F B T) =
      indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B M T) (injectiveHull F A S) := by
  have h := reciprocity_mul_finrank_end (S := S) (T := T) hM
  simpa only [finrank_end_eq_one_of_isSplitAlgebra, mul_one] using h

/-- Choice-free cover/envelope formulation of Theorem A for arbitrary projective cover
`πT : P_T →ₗ[Bᵐᵒᵖ] T` and injective hull `ιS : S →ₗ[Aᵐᵒᵖ] I_S`. -/
theorem reciprocity_of_isProjectiveCover_isInjectiveEnvelope {F A B M S T P_T I_S : Type u}
    [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    [AddCommGroup P_T] [Module Bᵐᵒᵖ P_T] [AddCommGroup I_S] [Module Aᵐᵒᵖ I_S]
    {πT : P_T →ₗ[Bᵐᵒᵖ] T} (hπT : IsProjectiveCover πT)
    {ιS : S →ₗ[Aᵐᵒᵖ] I_S} (hιS : IsInjectiveEnvelope ιS)
    (hM : IsSkewBimodule F A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) P_T =
      indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B M T) I_S := by
  obtain ⟨eP, -⟩ := hπT.exists_linearEquiv (isProjectiveCover_projectiveCoverπ F B T)
  obtain ⟨eI, -⟩ := hιS.exists_linearEquiv (isInjectiveEnvelope_injectiveHullι F A S)
  rw [indecomposableMultiplicity_congr eP, indecomposableMultiplicity_congr eI]
  exact reciprocity_projective_injective hM

/-- Algebraically closed specialization of Theorem A (`[IsAlgClosed F]`). -/
theorem reciprocity_of_isAlgClosed {F A B M S T : Type u} [Field F] [IsAlgClosed F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hM : IsSkewBimodule F A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) (projectiveCover F B T) =
      indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B M T) (injectiveHull F A S) :=
  reciprocity_projective_injective hM

end Reciprocity

/-! ### Corollaries for Frobenius and symmetric algebras (Section 3, Corollaries 3.2 and 3.3) -/

section FrobeniusAndSymmetricCorollaries

/-- Over a finite-dimensional `F`-algebra `B`, `RightDual F B M` is finitely generated over `Aᵐᵒᵖ`
whenever `M` is finitely generated over `Bᵐᵒᵖ`. -/
instance instFiniteRightDual (F A B M : Type u) [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M] :
    Module.Finite Aᵐᵒᵖ (RightDual F B M) := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : Module.Finite Bᵐᵒᵖ B := Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ B
  exact Module.Finite.equiv (RightDual.equivRightHom F A B M).symm

/-- Over a finite-dimensional Frobenius algebra `B`, `B` is isomorphic as a left `B`-module to its
standard dual `StandardDual F B`. -/
noncomputable def frobeniusStandardDualEquivLeft (F B : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [IsFrobeniusAlgebra F B] :
    B ≃ₗ[B] StandardDual F B := by
  let φB := (IsFrobeniusAlgebra.exists_isFrobeniusFunctional (F := F) (A := B)).choose
  have hφB := (IsFrobeniusAlgebra.exists_isFrobeniusFunctional (F := F) (A := B)).choose_spec
  let eF : B ≃ₗ[F] StandardDual F B :=
    (LinearEquiv.ofBijective ((LinearMap.mul F B).compr₂ φB).flip
      hφB.isPerfPair.bijective_right).trans (StandardDual.equivDual F B).symm
  exact LinearEquiv.ofBijective
    { toFun := eF
      map_add' := eF.map_add
      map_smul' := fun b' b ↦ StandardDual.ext fun x ↦ by
        simp [eF, StandardDual.smul_left_apply, LinearEquiv.ofBijective_apply, mul_assoc] }
    eF.bijective

/-- Over a finite-dimensional Frobenius algebra `A`, `A` is isomorphic as a right `A`-module to its
standard dual `StandardDual F A`. -/
noncomputable def frobeniusStandardDualEquivRight (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsFrobeniusAlgebra F A] :
    A ≃ₗ[Aᵐᵒᵖ] StandardDual F A := by
  let hφA := (IsFrobeniusAlgebra.exists_isFrobeniusFunctional (F := F) (A := A)).choose_spec
  let eF : A ≃ₗ[F] StandardDual F A :=
    hφA.toDualEquiv.trans (StandardDual.equivDual F A).symm
  exact LinearEquiv.ofBijective
    { toFun := eF
      map_add' := eF.map_add
      map_smul' := fun c a ↦ StandardDual.ext fun x ↦ by
        simp [eF, StandardDual.smul_op_apply, MulOpposite.smul_eq_mul_unop, mul_assoc] }
    eF.bijective

/-- Over finite-dimensional Frobenius algebras `A` and `B`, every perfect `(A, B)`-bimodule is
skew. -/
theorem isSkewBimodule_of_isPerfectBimodule {F A B M : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsFrobeniusAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsFrobeniusAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (hM : IsPerfectBimodule A B M) :
    IsSkewBimodule F A B M := by
  have _ : Module.Projective A M := hM.1
  have _ : Module.Projective Bᵐᵒᵖ M := hM.2
  have : SMulCommClass A F M := SMulCommClass.symm F A M
  have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
  let fwdRMap : M →ₗ[F] B →ₗ[F] M :=
    { toFun := fun m ↦
        { toFun := fun b ↦ op b • m
          map_add' := fun b₁ b₂ ↦ by simp [op_add, add_smul]
          map_smul' := fun c b ↦ by
            simp only [RingHom.id_apply]
            rw [Algebra.smul_def, op_mul, mul_smul, ← MulOpposite.algebraMap_apply,
              IsScalarTower.algebraMap_smul, smul_comm (op b) c m] }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun b ↦ by simp [smul_add]
      map_smul' := fun c m ↦ LinearMap.ext fun b ↦ smul_comm (op b) c m }
  have hfwdR : ∀ (b₀ : B) (m : M) (b : B), fwdRMap (op b₀ • m) b = fwdRMap m (b₀ • b) :=
    fun b₀ m b ↦ by simp [fwdRMap, op_mul, mul_smul]
  let fwdR : LeftTensor F B M B →ₗ[A] M :=
    { toFun := BalancedTensorProduct.lift fwdRMap hfwdR
      map_add' := map_add _
      map_smul' := fun a z ↦ BalancedTensorProduct.lift_smul_left A fwdRMap hfwdR
        (fun a' m b ↦ (smul_comm a' (op b) m).symm) a z }
  let eRid : LeftTensor F B M B ≃ₗ[A] M :=
    LinearEquiv.ofLinearMap fwdR
      { toFun := fun m ↦ LeftTensor.tmul F B m 1
        map_add' := fun m₁ m₂ ↦ BalancedTensorProduct.add_tmul F B m₁ m₂ 1
        map_smul' := fun a m ↦ (LeftTensor.smul_tmul a m (1 : B)).symm }
      (LinearMap.ext fun m ↦ by
        change BalancedTensorProduct.lift fwdRMap hfwdR (BalancedTensorProduct.tmul F B m 1) = m
        simp [fwdRMap])
      (LeftTensor.hom_ext fun m b ↦ by
        change LeftTensor.tmul F B
            (BalancedTensorProduct.lift fwdRMap hfwdR (BalancedTensorProduct.tmul F B m b)) 1 =
          LeftTensor.tmul F B m b
        simp only [BalancedTensorProduct.lift_tmul, fwdRMap, LinearMap.coe_mk, AddHom.coe_mk]
        simpa using LeftTensor.balance b m (1 : B))
  let fwdL : RightTensor F A A M →ₗ[Bᵐᵒᵖ] M :=
    RightTensor.lift
      { toFun := fun a ↦
          { toFun := fun m ↦ a • m
            map_add' := fun m₁ m₂ ↦ smul_add a m₁ m₂
            map_smul' := fun b m ↦ smul_comm a b m }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun m ↦ add_smul a₁ a₂ m
        map_smul' := fun c a ↦ LinearMap.ext fun m ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul] }
      (fun a₀ a m ↦ by simp [MulOpposite.smul_eq_mul_unop, mul_smul])
  let eLid : RightTensor F A A M ≃ₗ[Bᵐᵒᵖ] M :=
    LinearEquiv.ofLinearMap fwdL
      { toFun := fun m ↦ RightTensor.tmul F A (1 : A) m
        map_add' := fun m₁ m₂ ↦ RightTensor.tmul_add (1 : A) m₁ m₂
        map_smul' := fun b m ↦ (RightTensor.smul_tmul b (1 : A) m).symm }
      (LinearMap.ext fun m ↦ by simp [fwdL])
      (RightTensor.hom_ext fun a m ↦ by
        simp only [fwdL, LinearMap.comp_apply, RightTensor.lift_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.id_apply]
        simpa [MulOpposite.smul_eq_mul_unop] using (RightTensor.balance a (1 : A) m).symm)
  let eLeft : LeftTensor F B M (StandardDual F B) ≃ₗ[A] M :=
    (LeftTensor.congr (LinearEquiv.refl A M) (frobeniusStandardDualEquivLeft F B).symm
      (fun _ _ ↦ rfl)).trans eRid
  let eRight : RightTensor F A (StandardDual F A) M ≃ₗ[Bᵐᵒᵖ] M :=
    (RightTensor.congr (frobeniusStandardDualEquivRight F A).symm (LinearEquiv.refl Bᵐᵒᵖ M)
      (fun _ _ ↦ rfl)).trans eLid
  exact ⟨Module.Projective.of_equiv eLeft.symm, Module.Projective.of_equiv eRight.symm⟩

/-- Canonical right `A`-linear isomorphism $T \otimes_B M^\vee \simeq_A \mathrm{Hom}_B(M, T)$ for a
finitely generated projective right `B`-module `M` carrying a commuting left `A`-action. -/
noncomputable def rightTensorRightDualEquiv (F A B M T : Type u) [CommRing F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] :
    RightTensor F B T (RightDual F B M) ≃ₗ[Aᵐᵒᵖ] RightHom F B M T := by
  have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  let eOp : Bᵐᵒᵖ ≃ₗ[Bᵐᵒᵖ] B :=
    { toFun := MulOpposite.unop, invFun := MulOpposite.op, left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op, map_add' := fun _ _ ↦ rfl
      map_smul' := fun b x ↦ by simp [MulOpposite.smul_eq_mul_unop] }
  let hex := Module.Finite.exists_comp_eq_id_of_projective Bᵐᵒᵖ M
  let d : ℕ := hex.choose
  let p : (Fin d → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] M := hex.choose_spec.choose
  let s : M →ₗ[Bᵐᵒᵖ] (Fin d → Bᵐᵒᵖ) := hex.choose_spec.choose_spec.choose
  have hps : p ∘ₗ s = LinearMap.id := hex.choose_spec.choose_spec.choose_spec.2.2
  let b : Fin d → M := fun i ↦ p (Pi.single i (1 : Bᵐᵒᵖ))
  let φ : Fin d → RightDual F B M := fun i ↦
    (RightDual.equivLinearMap F B M).symm (eOp.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ s)
  have hsum_m : ∀ m : M, ∑ i : Fin d, op (RightDual.equivLinearMap F B M (φ i) m) • b i = m :=
    fun m ↦ by
      have h1 : ∑ i : Fin d, op ((s m i).unop) • p (Pi.single i (1 : Bᵐᵒᵖ)) = p (s m) := by
        simp only [op_unop, ← p.map_smul, ← map_sum]
        exact congrArg p (by ext j; simp [Finset.sum_apply, Pi.single_apply])
      simpa [b, φ, eOp] using h1.trans (LinearMap.congr_fun hps m)
  have hsum_f : ∀ f : RightDual F B M,
      ∑ i : Fin d, (RightDual.equivLinearMap F B M f (b i)) • φ i = f := fun f ↦
    RightDual.ext fun m ↦ by
      have hm := congrArg (RightDual.equivLinearMap F B M f) (hsum_m m)
      rw [map_sum] at hm
      simp only [LinearMap.map_smul, MulOpposite.smul_eq_mul_unop, unop_op] at hm
      simpa [φ, eOp, RightDual.smul_left_apply, map_sum] using hm
  let fwd : RightTensor F B T (RightDual F B M) →ₗ[Aᵐᵒᵖ] RightHom F B M T :=
    RightTensor.lift
      { toFun := fun t ↦
          { toFun := fun f ↦ (RightHom.equivLinearMap F B M T).symm
              { toFun := fun m ↦ op (RightDual.equivLinearMap F B M f m) • t
                map_add' := fun m₁ m₂ ↦ by simp [op_add, add_smul]
                map_smul' := fun c m ↦ by simp [MulOpposite.smul_eq_mul_unop, op_mul, mul_smul] }
            map_add' := fun f₁ f₂ ↦ RightHom.ext fun m ↦ by simp [op_add, add_smul]
            map_smul' := fun c f ↦ RightHom.ext fun m ↦ by
              rw [RightHom.smul_op_apply, LinearEquiv.apply_symm_apply,
                LinearEquiv.apply_symm_apply]
              simp [RightDual.smul_op_apply] }
        map_add' := fun t₁ t₂ ↦ LinearMap.ext fun f ↦ RightHom.ext fun m ↦ by simp [smul_add]
        map_smul' := fun c t ↦ LinearMap.ext fun f ↦ RightHom.ext fun m ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, LinearEquiv.apply_symm_apply]
          exact smul_comm (op (RightDual.equivLinearMap F B M f m)) c t }
      (fun b₀ t f ↦ RightHom.ext fun m ↦ by simp [RightDual.smul_left_apply, op_mul, mul_smul])
  let invFun (g : RightHom F B M T) : RightTensor F B T (RightDual F B M) :=
    ∑ i : Fin d, RightTensor.tmul F B (RightHom.equivLinearMap F B M T g (b i)) (φ i)
  let invF : RightHom F B M T →ₗ[F] RightTensor F B T (RightDual F B M) :=
    { toFun := invFun
      map_add' := fun g₁ g₂ ↦ by simp [invFun, RightTensor.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by simp [invFun, Finset.smul_sum] }
  have hleft_F : invF ∘ₗ fwd.restrictScalars F = LinearMap.id :=
    BalancedTensorProduct.hom_ext fun t f ↦ by
      change ∑ i : Fin d, RightTensor.tmul F B
          (RightHom.equivLinearMap F B M T (fwd (RightTensor.tmul F B t f)) (b i)) (φ i) =
        RightTensor.tmul F B t f
      simp only [fwd, RightTensor.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply]
      calc
        ∑ i : Fin d, RightTensor.tmul F B (op (RightDual.equivLinearMap F B M f (b i)) • t) (φ i)
            = ∑ i : Fin d,
                RightTensor.tmul F B t ((RightDual.equivLinearMap F B M f (b i)) • φ i) :=
              Finset.sum_congr rfl fun i _ ↦
                RightTensor.balance (RightDual.equivLinearMap F B M f (b i)) t (φ i)
        _ = RightTensor.tmul F B t
              (∑ i : Fin d, (RightDual.equivLinearMap F B M f (b i)) • φ i) := by
              have hadd : ∀ u : Finset (Fin d),
                  ∑ i ∈ u, RightTensor.tmul F B t ((RightDual.equivLinearMap F B M f (b i)) • φ i) =
                    RightTensor.tmul F B t
                      (∑ i ∈ u, (RightDual.equivLinearMap F B M f (b i)) • φ i) := fun u ↦ by
                induction u using Finset.cons_induction with
                | empty => simp
                | cons i u hi ih => rw [Finset.sum_cons, Finset.sum_cons, RightTensor.tmul_add, ih]
              exact hadd Finset.univ
        _ = RightTensor.tmul F B t f := by rw [hsum_f]
  have hleft : Function.LeftInverse invFun fwd := fun z ↦ LinearMap.congr_fun hleft_F z
  have hright : Function.RightInverse invFun fwd := fun g ↦ RightHom.ext fun m ↦ by
    rw [show fwd (invFun g) = ∑ i : Fin d,
      fwd (RightTensor.tmul F B (RightHom.equivLinearMap F B M T g (b i)) (φ i)) from
      map_sum fwd _ _, map_sum, LinearMap.sum_apply]
    have hterm : ∀ i : Fin d, RightHom.equivLinearMap F B M T
        (fwd (RightTensor.tmul F B (RightHom.equivLinearMap F B M T g (b i)) (φ i))) m =
        op (RightDual.equivLinearMap F B M (φ i) m) •
          RightHom.equivLinearMap F B M T g (b i) := fun i ↦ by simp [fwd]
    simp only [hterm, ← (RightHom.equivLinearMap F B M T g).map_smul, ← map_sum]
    exact congrArg (RightHom.equivLinearMap F B M T g) (hsum_m m)
  exact LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- **Frobenius Algebra Reciprocity**: over finite-dimensional split Frobenius algebras `A` and `B`,
if `M` is a finitely generated perfect `(A, B)`-bimodule, `S` is a simple right `A`-module, and `T`
is a simple right `B`-module, then
$[P(T) \mid S \otimes_A M] = [I(S) \mid T \otimes_B M^\vee]$. -/
theorem reciprocity_frobenius {F A B M S T : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A] [IsFrobeniusAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B] [IsFrobeniusAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hM : IsPerfectBimodule A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) (projectiveCover F B T) =
      indecomposableMultiplicity Aᵐᵒᵖ (RightTensor F B T (RightDual F B M))
        (injectiveHull F A S) := by
  let _ : Module.Projective Bᵐᵒᵖ M := hM.2
  rw [reciprocity_projective_injective (S := S) (T := T) (isSkewBimodule_of_isPerfectBimodule hM)]
  exact indecomposableMultiplicity_eq_of_linearEquiv (N := injectiveHull F A S)
    (rightTensorRightDualEquiv F A B M T).symm

/-- Over a finite-dimensional symmetric algebra `B` with symmetric Frobenius functional `φB`,
postcomposition with `φB` gives a left `B`-module isomorphism
$M^\vee = \mathrm{Hom}_B(M, B) \simeq \mathrm{Hom}_F(M, F) = M^*$. -/
noncomputable def rightDualEquivStandardDualOfFunctional {F B M : Type u} [Field F]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    {φB : B →ₗ[F] F} (hφB : φB.IsSymmetricFrobeniusFunctional)
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M] :
    RightDual F B M ≃ₗ[B] StandardDual F M :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ (StandardDual.equivDual F M).symm
        (φB ∘ₗ (RightDual.equivLinearMap F B M f).restrictScalars F)
      map_add' := fun f₁ f₂ ↦ StandardDual.ext fun m ↦ by simp
      map_smul' := fun b₀ f ↦ StandardDual.ext fun m ↦ by
        simp only [StandardDual.smul_left_apply, LinearEquiv.apply_symm_apply,
          LinearMap.comp_apply, LinearMap.coe_restrictScalars, RightDual.smul_left_apply]
        rw [(RightDual.equivLinearMap F B M f).map_smul, MulOpposite.smul_eq_mul_unop, unop_op]
        exact hφB.apply_mul_comm b₀ (RightDual.equivLinearMap F B M f m) }
    (by
      have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
      let eB := hφB.isFrobeniusFunctional.toDualEquiv
      let fwdFun (f : RightDual F B M) : StandardDual F M :=
        (StandardDual.equivDual F M).symm
          (φB ∘ₗ (RightDual.equivLinearMap F B M f).restrictScalars F)
      let invFun (ψ : StandardDual F M) : RightDual F B M :=
        (RightDual.equivLinearMap F B M).symm
          { toFun := fun m ↦ eB.symm
              { toFun := fun x ↦ StandardDual.equivDual F M ψ (op x • m)
                map_add' := fun x₁ x₂ ↦ by simp [op_add, add_smul]
                map_smul' := fun c x ↦ by
                  simp only [RingHom.id_apply, smul_eq_mul]
                  rw [Algebra.smul_def, op_mul, mul_smul, ← MulOpposite.algebraMap_apply,
                    IsScalarTower.algebraMap_smul, smul_comm (op x) c m, map_smul, smul_eq_mul] }
            map_add' := fun m₁ m₂ ↦ eB.injective (by ext x; simp [smul_add])
            map_smul' := fun c m ↦ eB.injective (by
              ext x
              simp only [eB, RingHom.id_apply, MulOpposite.smul_eq_mul_unop,
                hφB.isFrobeniusFunctional.toDualEquiv_mul, LinearEquiv.apply_symm_apply,
                DomMulAct.smul_linearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
                Equiv.symm_apply_apply, smul_eq_mul]
              rw [← mul_smul, ← op_unop c, ← op_mul, op_unop]) }
      have hleft : Function.LeftInverse invFun fwdFun := fun f ↦ RightDual.ext fun m ↦
        eB.injective (by
          ext x
          simp only [invFun, fwdFun, eB, LinearEquiv.apply_symm_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply]
          rw [(RightDual.equivLinearMap F B M f).map_smul, MulOpposite.smul_eq_mul_unop, unop_op])
      have hright : Function.RightInverse invFun fwdFun := fun ψ ↦ StandardDual.ext fun m ↦ by
        dsimp only [fwdFun, invFun]
        rw [LinearEquiv.apply_symm_apply]
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
        let L : Module.Dual F B :=
          { toFun := fun x ↦ StandardDual.equivDual F M ψ (op x • m)
            map_add' := fun x₁ x₂ ↦ by simp [op_add, add_smul]
            map_smul' := fun c x ↦ by
              simp only [RingHom.id_apply, smul_eq_mul]
              rw [Algebra.smul_def, op_mul, mul_smul, ← MulOpposite.algebraMap_apply,
                IsScalarTower.algebraMap_smul, smul_comm (op x) c m, map_smul, smul_eq_mul] }
        have h1 : eB (eB.symm L) 1 = L 1 :=
          congrArg (fun g : Module.Dual F B ↦ g 1) (eB.apply_symm_apply L)
        have h2 : eB (eB.symm L) 1 = φB (eB.symm L) := by
          rw [LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, mul_one]
        have h3 : L 1 = StandardDual.equivDual F M ψ m := by simp [L]
        exact h2.symm.trans (h1.trans h3)
      exact ⟨hleft.injective, hright.surjective⟩)

@[simp] theorem rightDualEquivStandardDualOfFunctional_apply {F B M : Type u} [Field F]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    {φB : B →ₗ[F] F} (hφB : φB.IsSymmetricFrobeniusFunctional)
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M]
    (f : RightDual F B M) (m : M) :
    StandardDual.equivDual F M (rightDualEquivStandardDualOfFunctional hφB f) m =
      φB (RightDual.equivLinearMap F B M f m) := by
  simp [rightDualEquivStandardDualOfFunctional]

/-- Right `A`-equivariance of `rightDualEquivStandardDualOfFunctional`. -/
theorem rightDualEquivStandardDualOfFunctional_smul_op {F A B M : Type u} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    {φB : B →ₗ[F] F} (hφB : φB.IsSymmetricFrobeniusFunctional)
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (a : Aᵐᵒᵖ) (f : RightDual F B M) :
    rightDualEquivStandardDualOfFunctional hφB (a • f) =
      a • rightDualEquivStandardDualOfFunctional hφB f :=
  StandardDual.ext fun m ↦ by simp [StandardDual.smul_op_apply, RightDual.smul_op_apply]

/-- Over a finite-dimensional symmetric algebra `B`, `RightDual F B M` is isomorphic as a
left `B`-module (and `(B, A)`-bimodule via `rightDualEquivStandardDual_smul_op`) to
`StandardDual F M`. -/
noncomputable def rightDualEquivStandardDual (F B M : Type u) [Field F]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSymmetricAlgebra F B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M] :
    RightDual F B M ≃ₗ[B] StandardDual F M :=
  rightDualEquivStandardDualOfFunctional
    (IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional (F := F) (A := B)).choose_spec

/-- Right `A`-equivariance of `rightDualEquivStandardDual`. -/
theorem rightDualEquivStandardDual_smul_op (F A B M : Type u) [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSymmetricAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (a : Aᵐᵒᵖ) (f : RightDual F B M) :
    rightDualEquivStandardDual F B M (a • f) = a • rightDualEquivStandardDual F B M f :=
  rightDualEquivStandardDualOfFunctional_smul_op
    (IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional (F := F) (A := B)).choose_spec a f

/-- Over a finite-dimensional symmetric `F`-algebra `A`, the injective hull $I(S)$ and projective
cover $P(S)$ of every simple right `A`-module `S` are isomorphic as right `A`-modules. -/
theorem nonempty_injectiveHull_linearEquiv_projectiveCover (F A S : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSymmetricAlgebra F A]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S] :
    Nonempty (injectiveHull F A S ≃ₗ[Aᵐᵒᵖ] projectiveCover F A S) := by
  obtain ⟨φA, hφA⟩ := IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional (F := F) (A := A)
  have hAop : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  let P := projectiveCover F A S
  let π := projectiveCoverπ F A S
  have hcov := isProjectiveCover_projectiveCoverπ F A S
  have hS_nontriv : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
  let eOp : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] A :=
    { toFun := MulOpposite.unop, invFun := MulOpposite.op, left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op, map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by simp [MulOpposite.smul_eq_mul_unop] }
  obtain ⟨d, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective Aᵐᵒᵖ P
  let ePi : (Fin d → Aᵐᵒᵖ) ≃ₗ[Aᵐᵒᵖ] (Fin d → A) := LinearEquiv.piCongrRight fun _ ↦ eOp
  let p' : (Fin d → A) →ₗ[Aᵐᵒᵖ] P := p ∘ₗ ePi.symm.toLinearMap
  let s' : P →ₗ[Aᵐᵒᵖ] (Fin d → A) := ePi.toLinearMap ∘ₗ s
  have hp's' : p' ∘ₗ s' = LinearMap.id := LinearMap.ext fun y ↦ by
    simpa [p', s'] using LinearMap.congr_fun hps y
  let E : (Fin d → A) →ₗ[Aᵐᵒᵖ] (Fin d → A) := s' ∘ₗ p'
  let α : (Fin d → A) →ₗ[Aᵐᵒᵖ] S := π ∘ₗ p'
  have hαE : α ∘ₗ E = α := by
    change π ∘ₗ (p' ∘ₗ s') ∘ₗ p' = π ∘ₗ p'
    rw [hp's', LinearMap.id_comp]
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : S)
  obtain ⟨y₀, hy₀⟩ := hcov.surjective x₁
  have hα_ne : α (s' y₀) ≠ 0 := by
    rw [show α (s' y₀) = x₁ by
      simpa [α] using (congrArg π (LinearMap.congr_fun hp's' y₀)).trans hy₀]
    exact hx₁
  have hk_ex : ∃ k : Fin d, α (Pi.single k (1 : A)) ≠ 0 := by
    by_contra! hall
    apply hα_ne
    have hsum : s' y₀ = ∑ k : Fin d, op (s' y₀ k) • Pi.single k (1 : A) := by
      ext j; simp [MulOpposite.smul_eq_mul_unop, Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [α.map_smul, hall k, smul_zero]
  obtain ⟨k₀, hk₀⟩ := hk_ex
  let x₀ : S := α (Pi.single k₀ (1 : A))
  obtain ⟨f₀, hf₀⟩ := Classical.not_forall.mp
    ((Module.forall_dual_apply_eq_zero_iff F x₀).not.mpr hk₀)
  let eDualS := rightDualEquivStandardDualOfFunctional hφA (M := S)
  let g₀ : S →ₗ[Aᵐᵒᵖ] A :=
    RightDual.equivLinearMap F A S (eDualS.symm ((StandardDual.equivDual F S).symm f₀))
  have hg₀ : φA (g₀ x₀) = f₀ x₀ := by
    rw [← rightDualEquivStandardDualOfFunctional_apply hφA,
      eDualS.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let β : S →ₗ[Aᵐᵒᵖ] (Fin d → A) := LinearMap.single Aᵐᵒᵖ (fun _ : Fin d ↦ A) k₀ ∘ₗ g₀
  let ι₀ : S →ₗ[Aᵐᵒᵖ] P := p' ∘ₗ β
  have hι₀_ne : ι₀ ≠ 0 := fun hzero ↦ by
    have hEβ : E ∘ₗ β = 0 := by change s' ∘ₗ ι₀ = 0; rw [hzero, LinearMap.comp_zero]
    have htrace0 : ∑ k : Fin d, φA ((E (β (α (Pi.single k 1)))) k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [show E (β (α (Pi.single k 1))) = 0 from LinearMap.congr_fun hEβ _]
    have hEv : ∀ (v : Fin d → A) (k : Fin d), E v k = ∑ j : Fin d, E (Pi.single j 1) k * v j :=
      fun v k ↦ by
        have hv : v = ∑ j : Fin d, op (v j) • Pi.single j (1 : A) := by
          ext i; simp [MulOpposite.smul_eq_mul_unop, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv, map_sum]
        simp [Finset.sum_apply, MulOpposite.smul_eq_mul_unop]
    have htrace_eq : ∑ k : Fin d, φA ((E (β (α (Pi.single k 1)))) k) = φA (g₀ x₀) := by
      calc
        ∑ k : Fin d, φA ((E (β (α (Pi.single k 1)))) k)
            = ∑ k : Fin d, ∑ j : Fin d, φA (E (Pi.single j 1) k * (β (α (Pi.single k 1)) j)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hEv, map_sum]
        _ = ∑ j : Fin d, ∑ k : Fin d, φA ((β (α (Pi.single k 1)) j) * E (Pi.single j 1) k) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                hφA.apply_mul_comm _ _
        _ = ∑ j : Fin d, ∑ k : Fin d, φA ((β (α (op (E (Pi.single j 1) k) • Pi.single k 1))) j) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
                rw [α.map_smul, β.map_smul]; rfl
        _ = ∑ j : Fin d, φA ((β (α (E (Pi.single j 1)))) j) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← map_sum]
                congr 1
                have hsumE : ∑ k : Fin d, op (E (Pi.single j 1) k) • Pi.single k (1 : A) =
                    E (Pi.single j 1) := by
                  ext i; simp [MulOpposite.smul_eq_mul_unop, Finset.sum_apply, Pi.single_apply]
                rw [← Finset.sum_apply, ← map_sum, ← map_sum, hsumE]
        _ = ∑ j : Fin d, φA ((β (α (Pi.single j 1))) j) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hj := LinearMap.congr_fun hαE (Pi.single j 1)
                rw [LinearMap.comp_apply] at hj; rw [hj]
        _ = φA (g₀ x₀) := by
              rw [Finset.sum_eq_single k₀ (fun j _ hjk ↦ by simp [β, Pi.single_eq_of_ne hjk])
                (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
              simp [β, x₀]
    exact hf₀ (hg₀ ▸ htrace_eq.symm.trans htrace0)
  have hι₀_inj : Function.Injective ι₀ := LinearMap.ker_eq_bot.mp
    ((eq_bot_or_eq_top (a := LinearMap.ker ι₀)).resolve_right
      fun htop ↦ hι₀_ne (LinearMap.ker_eq_top.mp htop))
  have hP_inj : Module.Injective Aᵐᵒᵖ P :=
    hφA.isFrobeniusFunctional.op.moduleInjective_of_projective P
  obtain ⟨E_sub, hE_le, hE_env⟩ := ι₀.exists_isInjectiveEnvelope_submodule hι₀_inj
  have hE_inj : Module.Injective Aᵐᵒᵖ E_sub := hE_env.moduleInjective
  obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property Aᵐᵒᵖ E_sub E_sub P E_sub.subtype
    E_sub.injective_subtype LinearMap.id
  have hcompl : IsCompl E_sub (LinearMap.ker ρ) :=
    LinearMap.isCompl_of_proj fun x ↦ LinearMap.congr_fun hρ x
  have hE_ne_bot : E_sub ≠ ⊥ := fun hbot ↦ hx₁ <| hι₀_inj <|
    ((Submodule.mem_bot Aᵐᵒᵖ).mp (hbot ▸ hE_le ⟨x₁, rfl⟩)).trans ι₀.map_zero.symm
  have hker_bot : LinearMap.ker ρ = ⊥ :=
    (hcov.isIndecomposableModule.eq_bot_or_eq_bot hcompl).resolve_left hE_ne_bot
  obtain ⟨eIE, -⟩ := (isInjectiveEnvelope_injectiveHullι F A S).exists_linearEquiv hE_env
  exact ⟨eIE.trans (LinearEquiv.ofTop E_sub (eq_top_of_isCompl_bot (hker_bot ▸ hcompl)))⟩

/-- **Symmetric Algebra Reciprocity (Koshitani Reciprocity)**: over finite-dimensional split
symmetric algebras `A` and `B`, if `M` is a finitely generated perfect `(A, B)`-bimodule, `S` is a
simple right `A`-module, and `T` is a simple right `B`-module, then
$[P(T) \mid S \otimes_A M] = [P(S) \mid T \otimes_B M^*]$. -/
theorem reciprocity_symmetric {F A B M S T : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A] [IsSymmetricAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B] [IsSymmetricAlgebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hM : IsPerfectBimodule A B M) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S M) (projectiveCover F B T) =
      indecomposableMultiplicity Aᵐᵒᵖ (RightTensor F B T (StandardDual F M))
        (projectiveCover F A S) := by
  let _ : Module.Projective Bᵐᵒᵖ M := hM.2
  let eDual : RightDual F B M ≃ₗ[B] StandardDual F M := rightDualEquivStandardDual F B M
  let eDualR : RightDual F B M ≃ₗ[Aᵐᵒᵖ] StandardDual F M :=
    LinearEquiv.ofBijective
      { toFun := eDual, map_add' := eDual.map_add
        map_smul' := fun a f ↦ rightDualEquivStandardDual_smul_op F A B M a f } eDual.bijective
  let eTensor : RightTensor F B T (RightDual F B M) ≃ₗ[Aᵐᵒᵖ] RightTensor F B T (StandardDual F M) :=
    RightTensor.congr (LinearEquiv.refl Bᵐᵒᵖ T) eDualR fun b f ↦ eDual.map_smul b f
  obtain ⟨eIP⟩ := nonempty_injectiveHull_linearEquiv_projectiveCover F A S
  rw [reciprocity_frobenius (S := S) (T := T) hM,
    indecomposableMultiplicity_eq_of_linearEquiv (N := injectiveHull F A S) eTensor,
    indecomposableMultiplicity_congr eIP]

end FrobeniusAndSymmetricCorollaries

end Papers.arxiv_2610_11276

end
