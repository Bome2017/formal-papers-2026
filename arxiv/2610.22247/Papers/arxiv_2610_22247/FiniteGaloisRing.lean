module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Etale.GaloisNormalBasis
public import Papers.arxiv_2610_22247.AlgebraUnits
public import Papers.arxiv_2610_22247.ZariskiOpen

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Finite Galois Ring Extensions and Completely Normal Bases

This module formalizes Section 3 (`\label{sec:finitegaloisring}`, lines 725--998) of
Patrik Lundstr\"om's paper *"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`,
2026-11-20). Throughout, `K` is a field, `G` is a finite group, `R` is a finite-dimensional
commutative `K`-algebra, and `S` is a commutative `K`- and `R`-algebra (`[IsScalarTower K R S]`)
that is `G`-Galois over `R` (`TauCeti.Algebra.IsFiniteEtaleTorsor G R S`).

## Main declarations

* `isFiniteEtaleTorsor_iff_chr`, `finiteDimensional_of_isFiniteEtaleTorsor`: equivalence with the
  Chase--Harrison--Rosenberg definition and finite-dimensionality of `S` over `K`.
* `normalBasisSet`, `exists_normalBasisGenerator`, `resolventLinearMap`,
  `mem_normalBasisSet_iff_isUnit_resolvent`: `G`-normal basis generators `N_G(S/R)`, semilocal
  existence, `K`-linearity of the Mazur resolvent, and the unit-resolvent criterion.
* `fixedPointsSubalgebraAlgEquiv`, `subgroupTrace`, `subgroupTraceLinearMap`, `groupTrace`:
  canonical `K`-algebra identification of `H`-fixed points, the `S^H`-linear subgroup trace
  `Tr_H : S → S^H`, coset/tower transitivity, and the `R`-valued full-group trace `Tr_G : S → R`.
* `subgroupTrace_surjective`, `image_subgroupTrace_normalBasisSet`,
  `image_groupTrace_normalBasisSet_eq_units`, `normalBasisSet_nonempty_and_isOpen_zariski`:
  surjectivity of `Tr_H : S → S^H` for any `H ≤ G`, surjectivity on normal basis generator loci
  (`Tr_H(N_G(S/R)) = N_{G/H}(S^H/R)`, `Tr_G(N_G(S/R)) = Rˣ`), and Zariski openness.
* `IsCompletelyNormalBasisGenerator`, `completelyNormalBasisSet`,
  `completelyNormalBasisSet_nonempty_and_isOpen_zariski`, `prodSwap_smul_zmod3`,
  `completelyNormalBasisSet_zmod3_prod_empty`: completely normal basis generators `CN_G(S/R)`,
  existence and Zariski openness over infinite fields, and the `𝔽_3` counterexample.
* `image_subgroupTrace_completelyNormalBasisSet_subset`, `fixedPointsQuotientSupAlgEquiv`,
  `exists_lift_mem_normalBasisSet_of_nonempty_completelyNormal`,
  `image_subgroupTrace_completelyNormalBasisSet_eq`: preservation along `Tr_H`, fiberwise
  normality lifting (`(S^H)^{J/H} ≃ₐ[R] S^J` and `N_{J/H}(S^H/S^J)` to `N_U(S/S^U)`), and
  surjective lifting of completely normal basis generators along `Tr_H` (`H ⊴ G`).

## Source correspondence

Specification file (`arXiv:2610.22247v2`, 2026-11-20):
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`:
* `\label{sec:finitegaloisring}` (lines 727--741, 787--798): `isFiniteEtaleTorsor_iff_chr`,
  `smulCommClass_of_isScalarTower`.
* `\label{prop:galois-finite-dimensional}` (lines 742--750):
  `finiteDimensional_of_isFiniteEtaleTorsor`, `finiteDimensional_fixedPoints_subalgebra`.
* `\label{thm:normalbasissemilocal}` (lines 759--769): `normalBasisSet`,
  `exists_normalBasisGenerator`.
* `\label{lem:Mazur-resolvent}` (lines 776--785): `resolventLinearMap`,
  `mem_normalBasisSet_iff_isUnit_resolvent`.
* `\label{prop:normal-trace-lift}` (lines 800--848): `subgroupTrace`, `groupTrace`,
  `subgroupTrace_surjective`, `image_subgroupTrace_normalBasisSet`,
  `image_groupTrace_normalBasisSet_eq_units`, `setOf_exists_mem_normalBasisSet_sum_smul_eq`.
* `\label{lem:nonemptyzariskinb}` (lines 850--866): `normalBasisSet_isOpen_zariski`,
  `normalBasisSet_nonempty_and_isOpen_zariski`.
* `\label{thm:completenormalbasis}` (lines 878--897): `IsCompletelyNormalBasisGenerator`,
  `completelyNormalBasisSet`, `completelyNormalBasisSet_nonempty_and_isOpen_zariski`,
  `exists_completelyNormalBasisGenerator`.
* `\label{ex:finite-field-no-complete-normal-basis}` (lines 899--913): `prodSwap_smul_zmod3`,
  `completelyNormalBasisSet_zmod3_prod_empty`.
* `\label{lem:trace-preserves-complete-normality}` (lines 915--931):
  `image_subgroupTrace_completelyNormalBasisSet_subset`.
* `\label{lem:normality-in-trace-fiber}` (lines 933--963): `fixedPointsQuotientSupAlgEquiv`,
  `exists_lift_mem_normalBasisSet_of_nonempty_completelyNormal`.
* `\label{thm:complete-normal-trace-lift}` (lines 965--998):
  `image_subgroupTrace_completelyNormalBasisSet_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set

/-! ### 1. Scalar-Tower Compatibility, Galois Definition Match, and Finite-Dimensionality -/

section ScalarTowerAndGaloisDefs

/-- In a scalar tower `K → R → S`, an `R`-linear action of `G` on `S` automatically commutes with
scalar multiplication by `K`, avoiding redundant `[SMulCommClass G K S]` hypotheses. -/
theorem smulCommClass_of_isScalarTower (G K R S : Type*) [CommSemiring K] [CommSemiring R]
    [Semiring S] [Algebra K R] [Algebra K S] [Module R S] [IsScalarTower K R S]
    [SMul G S] [SMulCommClass G R S] :
    SMulCommClass G K S :=
  ⟨fun g c s ↦ by
    rw [← IsScalarTower.algebraMap_smul R c s, smul_comm, IsScalarTower.algebraMap_smul R c]⟩

/-- Equivalence (`\label{sec:finitegaloisring}`, lines 729--738) between the torsor predicate
`TauCeti.Algebra.IsFiniteEtaleTorsor G R S` and the Chase--Harrison--Rosenberg definition of a
`G`-Galois ring extension (`FaithfulSMul R S`, `Algebra.IsInvariant R S G`, and bijectivity of
`TauCeti.MulSemiringAction.tensorToPi R S G`). -/
theorem isFiniteEtaleTorsor_iff_chr {G R S : Type*} [Group G] [Finite G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] :
    TauCeti.Algebra.IsFiniteEtaleTorsor G R S ↔
      FaithfulSMul R S ∧ Algebra.IsInvariant R S G ∧
        Function.Bijective (TauCeti.MulSemiringAction.tensorToPi R S G) :=
  Algebra.isFiniteEtaleTorsor_iff_isInvariant_and_bijective_tensorToPi

/-- Proposition: If `S/R` is a finite `G`-Galois
extension of commutative `K`-algebras and `R` is finite-dimensional over `K`, then `S` is
finite-dimensional over `K`. -/
theorem finiteDimensional_of_isFiniteEtaleTorsor (K G R S : Type*) [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    FiniteDimensional K S := by
  have : Module.Projective R S := Algebra.projective_of_isFiniteEtaleTorsor (G := G)
  have : Module.Finite R S := h.finite
  exact Module.Finite.trans R S

/-- Every fixed-point subalgebra `FixedPoints.subalgebra R S H` of a finite-dimensional
commutative `K`-algebra `S` in a scalar tower `K → R → S` is finite-dimensional over `K`. -/
theorem finiteDimensional_fixedPoints_subalgebra (K R S : Type*) {G : Type*} [Field K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [FiniteDimensional K S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) :
    FiniteDimensional K (FixedPoints.subalgebra R S H) :=
  FiniteDimensional.of_injective
    ((FixedPoints.subalgebra R S H).val.restrictScalars K).toLinearMap Subtype.val_injective

/-- Canonical `K`-algebra isomorphism between `FixedPoints.subalgebra K S H` and
`FixedPoints.subalgebra R S H`, acting as the identity on underlying elements of `S`. -/
def fixedPointsSubalgebraAlgEquiv (K R S : Type*) {G : Type*} [CommRing K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) :
    have := smulCommClass_of_isScalarTower G K R S
    FixedPoints.subalgebra K S H ≃ₐ[K] FixedPoints.subalgebra R S H :=
  let _ : SMulCommClass G K S := smulCommClass_of_isScalarTower G K R S
  { toFun := fun a ↦ ⟨a.1, a.2⟩, invFun := fun a ↦ ⟨a.1, a.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
    commutes' := fun c ↦ Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one]) }

@[simp]
theorem coe_fixedPointsSubalgebraAlgEquiv (K R S : Type*) {G : Type*} [CommRing K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)
    (a : let _ := smulCommClass_of_isScalarTower G K R S; FixedPoints.subalgebra K S H) :
    ((fixedPointsSubalgebraAlgEquiv K R S H a : FixedPoints.subalgebra R S H) : S) = (a : S) := by
  rfl

@[simp]
theorem coe_fixedPointsSubalgebraAlgEquiv_symm (K R S : Type*) {G : Type*} [CommRing K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)
    (a : FixedPoints.subalgebra R S H) :
    (((fixedPointsSubalgebraAlgEquiv K R S H).symm a :
      let _ := smulCommClass_of_isScalarTower G K R S; FixedPoints.subalgebra K S H) : S) =
      (a : S) := by rfl

end ScalarTowerAndGaloisDefs

/-! ### 2. Normal Basis Generators, Semilocal Existence, and Mazur's Resolvent -/

section NormalBasisAndResolvent

/-- The set `\mathcal{N}_G(S/R)` of `G`-normal basis generators of `S` over `R`. -/
def normalBasisSet (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] : Set S :=
  {x : S | Algebra.IsNormalBasisGenerator G R S x}

theorem normalBasisSet_def (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] :
    normalBasisSet G R S = {x : S | Algebra.IsNormalBasisGenerator G R S x} := by rfl

@[simp]
theorem mem_normalBasisSet_iff {G R S : Type*} [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] {x : S} :
    x ∈ normalBasisSet G R S ↔ Algebra.IsNormalBasisGenerator G R S x := by exact Iff.rfl

private theorem isNormalBasisGenerator_of_equiv {G₁ R₁ S₁ G₂ R₂ S₂ : Type*}
    [Group G₁] [CommRing R₁] [CommRing S₁] [Algebra R₁ S₁] [MulSemiringAction G₁ S₁]
    [Group G₂] [CommRing R₂] [CommRing S₂] [Algebra R₂ S₂] [MulSemiringAction G₂ S₂]
    (eG : G₁ ≃* G₂) (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hR : ∀ (r : R₁) (s : S₁), eS (r • s) = eR r • eS s)
    (hG : ∀ (g : G₁) (s : S₁), eS (g • s) = eG g • eS s)
    {x : S₁} (hx : Algebra.IsNormalBasisGenerator G₁ R₁ S₁ x) :
    Algebra.IsNormalBasisGenerator G₂ R₂ S₂ (eS x) := by
  have hR_symm (r₂ : R₂) (s₂ : S₂) : eS.symm (r₂ • s₂) = eR.symm r₂ • eS.symm s₂ :=
    eS.injective (by simp [hR])
  have hG_symm (g₂ : G₂) (s₂ : S₂) : eS.symm (g₂ • s₂) = eG.symm g₂ • eS.symm s₂ :=
    eS.injective (by simp [hG])
  rw [Algebra.isNormalBasisGenerator_iff]
  refine ⟨linearIndependent_iff'.2 fun t f hf g₂ hg₂ ↦ ?_, Submodule.eq_top_iff'.2 fun y₂ ↦ ?_⟩
  · have hsum : ∑ g₁ ∈ t.map eG.symm.toEmbedding, eR.symm (f (eG g₁)) • (g₁ • x) = 0 := by
      rw [Finset.sum_map]
      calc
        ∑ g₂ ∈ t, eR.symm (f (eG (eG.symm g₂))) • (eG.symm g₂ • x)
            = ∑ g₂ ∈ t, eS.symm (f g₂ • (g₂ • eS x)) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [hR_symm, hG_symm]
        _ = eS.symm (∑ g₂ ∈ t, f g₂ • (g₂ • eS x)) := (map_sum eS.symm _ _).symm
        _ = 0 := by rw [hf, map_zero]
    have h0 := linearIndependent_iff'.1 hx.linearIndependent _ _ hsum _
      (Finset.mem_map_of_mem _ hg₂)
    exact eR.symm.injective (by simpa using h0)
  · have hy₁ : eS.symm y₂ ∈ Submodule.span R₁ (Set.range fun g₁ : G₁ ↦ g₁ • x) :=
      hx.span_eq_top ▸ Submodule.mem_top
    have himg : eS (eS.symm y₂) ∈ Submodule.span R₂ (Set.range fun g₂ : G₂ ↦ g₂ • eS x) :=
      Submodule.span_induction
        (fun _ ⟨g₁, hg₁⟩ ↦ hg₁ ▸ hG g₁ x ▸ Submodule.subset_span ⟨eG g₁, rfl⟩)
        (by simp) (fun u v _ _ hu hv ↦ map_add eS u v ▸ Submodule.add_mem _ hu hv)
        (fun r₁ u _ hu ↦ hR r₁ u ▸ Submodule.smul_mem _ (eR r₁) hu) hy₁
    simpa using himg

/-- Equivariant transport of normal basis generators along compatible group and ring isomorphisms
`eG : G₁ ≃* G₂`, `eR : R₁ ≃+* R₂`, and `eS : S₁ ≃+* S₂`. -/
theorem isNormalBasisGenerator_congr_equiv {G₁ R₁ S₁ G₂ R₂ S₂ : Type*}
    [Group G₁] [CommRing R₁] [CommRing S₁] [Algebra R₁ S₁] [MulSemiringAction G₁ S₁]
    [Group G₂] [CommRing R₂] [CommRing S₂] [Algebra R₂ S₂] [MulSemiringAction G₂ S₂]
    (eG : G₁ ≃* G₂) (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hR : ∀ (r : R₁) (s : S₁), eS (r • s) = eR r • eS s)
    (hG : ∀ (g : G₁) (s : S₁), eS (g • s) = eG g • eS s) (x : S₁) :
    Algebra.IsNormalBasisGenerator G₁ R₁ S₁ x ↔
      Algebra.IsNormalBasisGenerator G₂ R₂ S₂ (eS x) :=
  ⟨isNormalBasisGenerator_of_equiv eG eR eS hR hG, fun hx ↦ by
    simpa using isNormalBasisGenerator_of_equiv eG.symm eR.symm eS.symm
      (fun r₂ s₂ ↦ eS.injective (by simp [hR])) (fun g₂ s₂ ↦ eS.injective (by simp [hG])) hx⟩

/-- Scaling a `G`-normal basis generator by a unit `u : Rˣ` yields a `G`-normal basis generator. -/
theorem mem_normalBasisSet_units_smul {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (u : Rˣ) {x : S}
    (hx : x ∈ normalBasisSet G R S) :
    (u : R) • x ∈ normalBasisSet G R S := by
  rw [mem_normalBasisSet_iff, Algebra.isNormalBasisGenerator_iff_bijective_groupAlgebraEval] at hx ⊢
  have heq : Algebra.groupAlgebraEval G R S ((u : R) • x) =
      (DistribMulAction.toLinearEquiv R S u).toLinearMap.comp (Algebra.groupAlgebraEval G R S x) :=
    MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ by
      simp [Units.smul_def, smul_comm g (u : R) x, smul_comm r (u : R)]
  exact heq ▸ (DistribMulAction.toLinearEquiv R S u).bijective.comp hx

/-- Theorem: Every finite `G`-Galois extension `S/R` over a
finite-dimensional commutative `K`-algebra `R` admits a `G`-normal basis (`(normalBasisSet G R S)`
is nonempty). -/
theorem exists_normalBasisGenerator (K G R S : Type*) [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    (normalBasisSet G R S).Nonempty := by
  have : IsArtinianRing R := isArtinian_of_tower K inferInstance
  exact Algebra.exists_normalBasis_of_finite_maximals (G := G) (R := R) (S := S)

/-- The Mazur resolvent `\rho_G(x) = \sum_{\sigma \in G} \sigma(x) \sigma^{-1}` packaged as a
`K`-linear map `S →ₗ[K] MonoidAlgebra S G`. -/
noncomputable def resolventLinearMap (K G S : Type*) [CommSemiring K] [Group G] [Fintype G]
    [CommRing S] [Algebra K S] [MulSemiringAction G S] [SMulCommClass G K S] :
    S →ₗ[K] MonoidAlgebra S G where
  toFun := Algebra.resolvent G S
  map_add' x y := by
    simp only [Algebra.resolvent_def, smul_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Algebra.resolvent_def, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_comm g c x, MonoidAlgebra.smul_single]

theorem resolventLinearMap_def (K G S : Type*) [CommSemiring K] [Group G] [Fintype G]
    [CommRing S] [Algebra K S] [MulSemiringAction G S] [SMulCommClass G K S] (x : S) :
    resolventLinearMap K G S x = Algebra.resolvent G S x := by rfl

@[simp]
theorem resolventLinearMap_apply {K G S : Type*} [CommSemiring K] [Group G] [Fintype G]
    [CommRing S] [Algebra K S] [MulSemiringAction G S] [SMulCommClass G K S] (x : S) :
    resolventLinearMap K G S x = Algebra.resolvent G S x := by rfl

/-- Lemma: An element `x : S` belongs to `normalBasisSet G R S`
if and only if its resolvent `Algebra.resolvent G S x` is a unit in `MonoidAlgebra S G`. -/
theorem mem_normalBasisSet_iff_isUnit_resolvent {G R S : Type*} [Group G] [Fintype G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (x : S) :
    x ∈ normalBasisSet G R S ↔ IsUnit (Algebra.resolvent G S x) :=
  Algebra.isNormalBasisGenerator_iff_isUnit_resolvent x

end NormalBasisAndResolvent

/-! ### 3. Subgroup Trace, Coset Decomposition, and Full-Group Trace -/

section SubgroupTrace

/-- Left-coset product decomposition `(G ⧸ I) × I ≃ G` via `Quotient.out`, sending `(q, i)` to
`q.out * i.1`. -/
private noncomputable def cosetProdEquiv {G : Type*} [Group G] (I : Subgroup G) :
    (G ⧸ I) × I ≃ G where
  toFun p := p.1.out * p.2.1
  invFun g :=
    let q : G ⧸ I := QuotientGroup.mk g
    (q, ⟨q.out⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq' q))⟩)
  left_inv := fun ⟨q, i⟩ ↦ by
    have hmk : QuotientGroup.mk (s := I) (q.out * i.1) = q :=
      (QuotientGroup.eq.mpr (by simp)).trans (Quotient.out_eq' q)
    ext
    · exact hmk
    · dsimp only; simp [hmk]
  right_inv g := by simp

/-- Decomposition of a group sum `∑ g : G, g • m` over left cosets of any subgroup `I ≤ G`. -/
theorem sum_smul_eq_sum_quotient {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M]
    [DistribMulAction G M] (I : Subgroup G) [Fintype (G ⧸ I)] [Fintype I] (m : M) :
    ∑ g : G, g • m = ∑ q : G ⧸ I, q.out • ∑ i : I, (i : G) • m := by
  rw [← Fintype.sum_equiv (cosetProdEquiv I) (fun p : (G ⧸ I) × I ↦ (p.1.out * p.2.1) • m)
    (fun g : G ↦ g • m) fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul q.out i.1 m

/-- The subgroup trace `\mathrm{Tr}_H : S \to S^H` (`x ↦ ∑ h : H, h • x`), packaged as an
`S^H`-linear map `S →ₗ[FixedPoints.subalgebra R S H] FixedPoints.subalgebra R S H`. -/
noncomputable def subgroupTrace (R S : Type*) {G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Finite H] :
    S →ₗ[FixedPoints.subalgebra R S H] FixedPoints.subalgebra R S H :=
  let _ : Fintype H := Fintype.ofFinite H
  { toFun := fun x ↦ ⟨∑ h : H, (h : G) • x, fun k ↦ by
      simpa only [Subgroup.smul_def] using TauCeti.smul_sum_smul k x⟩
    map_add' := fun x y ↦ Subtype.ext (by simp [smul_add, Finset.sum_add_distrib])
    map_smul' := fun a x ↦ Subtype.ext <| by
      simp only [RingHom.id_apply]
      change ∑ h : H, h • (a • x) = a • ∑ h : H, h • x
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ smul_comm h a x }

theorem coe_subgroupTrace (R S : Type*) {G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [inst : Fintype H]
    (x : S) :
    (subgroupTrace R S H x : S) = ∑ h : H, (h : G) • x := by
  change @Finset.sum H S _ (@Finset.univ H (Fintype.ofFinite H)) (fun h ↦ (h : G) • x) =
    @Finset.sum H S _ (@Finset.univ H inst) (fun h ↦ (h : G) • x)
  rw [Subsingleton.elim (Fintype.ofFinite H) inst]

/-- `K`-linear packaging of `subgroupTrace R S H` in a scalar tower `K → R → S`. -/
noncomputable def subgroupTraceLinearMap (K R S : Type*) {G : Type*} [CommRing K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Finite H] :
    S →ₗ[K] FixedPoints.subalgebra R S H :=
  (subgroupTrace R S H).restrictScalars K

@[simp]
theorem subgroupTraceLinearMap_apply {K R S G : Type*} [CommRing K] [Group G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Finite H] (x : S) :
    subgroupTraceLinearMap K R S H x = subgroupTrace R S H x := by rfl

/-- `R`-linear composition of `subgroupTrace R S H` with the inclusion `S^H ↪ S`. -/
noncomputable def subgroupTraceVal (R S : Type*) {G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Finite H] :
    S →ₗ[R] S :=
  (FixedPoints.subalgebra R S H).val.toLinearMap.comp ((subgroupTrace R S H).restrictScalars R)

@[simp]
theorem subgroupTraceVal_apply {R S G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [Finite H]
    (x : S) :
    subgroupTraceVal R S H x = (subgroupTrace R S H x : S) := by rfl

/-- Tower transitivity of `subgroupTrace`: for `I ≤ H ≤ G` with `I ⊴ G` and `[Finite H]`, tracing
along `I` followed by `H / I ≤ G / I` agrees in `S` with tracing directly along `H`. -/
theorem coe_subgroupTrace_quotient (R S : Type*) {G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] {I H : Subgroup G} (hIH : I ≤ H)
    [I.Normal] [Finite H] (x : S) :
    have : Finite I := Finite.of_injective (Subgroup.inclusion hIH) (Subgroup.inclusion_injective _)
    have : Finite (H.map (QuotientGroup.mk' I)) :=
      Finite.of_surjective ((QuotientGroup.mk' I).subgroupMap H)
        ((QuotientGroup.mk' I).subgroupMap_surjective H)
    ((subgroupTrace R (FixedPoints.subalgebra R S I) (H.map (QuotientGroup.mk' I))
        (subgroupTrace R S I x) :
        FixedPoints.subalgebra R (FixedPoints.subalgebra R S I) (H.map (QuotientGroup.mk' I))) :
      S) = (subgroupTrace R S H x : S) := by
  classical
  dsimp only
  have : Finite I := Finite.of_injective (Subgroup.inclusion hIH) (Subgroup.inclusion_injective _)
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype I := Fintype.ofFinite I
  let Q : Subgroup (G ⧸ I) := H.map (QuotientGroup.mk' I)
  have : Finite Q := Finite.of_surjective ((QuotientGroup.mk' I).subgroupMap H)
    ((QuotientGroup.mk' I).subgroupMap_surjective H)
  let _ : Fintype Q := Fintype.ofFinite Q
  let π : H →* G ⧸ I := (QuotientGroup.mk' I).comp H.subtype
  have hrange : π.range = Q := by ext q; simp [π, Q]
  have hker : π.ker = I.subgroupOf H := by ext h; simp [π, Subgroup.mem_subgroupOf]
  let eQ : H ⧸ I.subgroupOf H ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange π).trans (MulEquiv.subgroupCongr hrange))
  let _ : Fintype (H ⧸ I.subgroupOf H) := Fintype.ofFinite _
  let _ : Fintype (I.subgroupOf H) := Fintype.ofFinite _
  let eI : I.subgroupOf H ≃ I :=
    { toFun := fun k ↦ ⟨k.1.1, k.2⟩, invFun := fun i ↦ ⟨⟨i.1, hIH i.2⟩, i.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hLHS :
      ((subgroupTrace R (FixedPoints.subalgebra R S I) Q (subgroupTrace R S I x) :
          FixedPoints.subalgebra R (FixedPoints.subalgebra R S I) Q) : S) =
        ∑ q : Q, ((q : G ⧸ I) • subgroupTrace R S I x : FixedPoints.subalgebra R S I).1 := by
    rw [coe_subgroupTrace]; exact map_sum (FixedPoints.subalgebra R S I).val _ _
  have hH_decomp : ∑ h : H, (h : G) • x =
      ∑ w : H ⧸ I.subgroupOf H, ((w.out : H) : G) • ∑ k : I.subgroupOf H, ((k : H) : G) • x :=
    sum_smul_eq_sum_quotient (G := H) (M := S) (I.subgroupOf H) x
  change ((subgroupTrace R (FixedPoints.subalgebra R S I) Q (subgroupTrace R S I x) :
      FixedPoints.subalgebra R (FixedPoints.subalgebra R S I) Q) : S) = _
  rw [hLHS, coe_subgroupTrace, hH_decomp,
    ← Fintype.sum_equiv eQ.toEquiv
      (fun w ↦ ((eQ w : G ⧸ I) • subgroupTrace R S I x : FixedPoints.subalgebra R S I).1)
      (fun q ↦ ((q : G ⧸ I) • subgroupTrace R S I x : FixedPoints.subalgebra R S I).1) fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_mk : (eQ w : G ⧸ I) = QuotientGroup.mk (s := I) ((w.out : H) : G) := by
    nth_rw 1 [← Quotient.out_eq' w]; rfl
  have hsmul : (((eQ w : G ⧸ I) • subgroupTrace R S I x : FixedPoints.subalgebra R S I) : S) =
      ((w.out : H) : G) • (subgroupTrace R S I x : S) := by rw [hw_mk]; rfl
  rw [hsmul, coe_subgroupTrace]
  exact congrArg (((w.out : H) : G) • ·)
    (Fintype.sum_equiv eI (fun k : I.subgroupOf H ↦ ((k : H) : G) • x)
      (fun i : I ↦ (i : G) • x) fun _ ↦ rfl).symm

/-- Canonical `R`-algebra isomorphism `R ≃ₐ[R] FixedPoints.subalgebra R S ⊤` when `R` is the
`G`-invariant subring of `S` (`[Algebra.IsInvariant R S G] [FaithfulSMul R S]`). -/
noncomputable def fixedPointsTopAlgEquiv (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] [Algebra.IsInvariant R S G]
    [FaithfulSMul R S] :
    R ≃ₐ[R] FixedPoints.subalgebra R S (⊤ : Subgroup G) :=
  AlgEquiv.ofBijective (Algebra.ofId R (FixedPoints.subalgebra R S (⊤ : Subgroup G)))
    ⟨fun _ _ hr ↦ FaithfulSMul.algebraMap_injective R S (congrArg Subtype.val hr),
     fun z ↦ by
       obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G) z.1
         fun g ↦ z.2 ⟨g, Subgroup.mem_top g⟩
       exact ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem coe_fixedPointsTopAlgEquiv_apply (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] [Algebra.IsInvariant R S G]
    [FaithfulSMul R S] (r : R) :
    (fixedPointsTopAlgEquiv G R S r : S) = algebraMap R S r := by rfl

/-- The `R`-valued full-group trace `\mathrm{Tr}_G : S →ₗ[R] R` sending `x` to the unique `r : R`
with `algebraMap R S r = ∑ g : G, g • x`. -/
noncomputable def groupTrace (G R S : Type*) [Group G] [Finite G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] [Algebra.IsInvariant R S G]
    [FaithfulSMul R S] :
    S →ₗ[R] R :=
  (fixedPointsTopAlgEquiv G R S).symm.toLinearMap.comp
    ((subgroupTrace R S (⊤ : Subgroup G)).restrictScalars R)

@[simp]
theorem fixedPointsTopAlgEquiv_groupTrace (G R S : Type*) [Group G] [Finite G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [Algebra.IsInvariant R S G] [FaithfulSMul R S] (x : S) :
    fixedPointsTopAlgEquiv G R S (groupTrace G R S x) = subgroupTrace R S (⊤ : Subgroup G) x := by
  simp [groupTrace]

theorem algebraMap_groupTrace (G R S : Type*) [Group G] [Fintype G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] [Algebra.IsInvariant R S G]
    [FaithfulSMul R S] (x : S) :
    algebraMap R S (groupTrace G R S x) = ∑ g : G, g • x := by
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  rw [← coe_fixedPointsTopAlgEquiv_apply G R S, fixedPointsTopAlgEquiv_groupTrace,
    coe_subgroupTrace]
  exact Fintype.sum_equiv (@Subgroup.topEquiv G _).toEquiv (fun h : (⊤ : Subgroup G) ↦ (h : G) • x)
    (fun g : G ↦ g • x) fun _ ↦ rfl

end SubgroupTrace

/-! ### 4. Lifting Normal Basis Generators along Subgroup Trace -/

section NormalTraceLift

private theorem groupAlgebraEval_one {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] (x : S) :
    Algebra.groupAlgebraEval G R S x 1 = x := by
  change Algebra.groupAlgebraEval G R S x (MonoidAlgebra.single 1 1) = x; simp

private theorem groupAlgebraEval_mul {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (x : S)
    (a b : MonoidAlgebra R G) :
    Algebra.groupAlgebraEval G R S x (a * b) =
      Algebra.groupAlgebraEval G R S (Algebra.groupAlgebraEval G R S x b) a := by
  have hl : (Algebra.groupAlgebraEval G R S x).comp (LinearMap.mulRight R b) =
      Algebra.groupAlgebraEval G R S (Algebra.groupAlgebraEval G R S x b) := by
    refine MonoidAlgebra.lhom_ext' fun g₁ ↦ LinearMap.ext fun r₁ ↦ ?_
    have hb : ((Algebra.groupAlgebraEval G R S x).comp
        (LinearMap.mulLeft R (MonoidAlgebra.single g₁ r₁))) b =
        (r₁ • (MulSemiringAction.toAlgHom R S g₁).toLinearMap.comp
          (Algebra.groupAlgebraEval G R S x)) b := by
      congr 1
      exact MonoidAlgebra.lhom_ext' fun g₂ ↦ LinearMap.ext fun r₂ ↦ by
        simp [MonoidAlgebra.single_mul_single, mul_smul]
    simpa [LinearMap.comp_apply] using hb
  exact DFunLike.congr_fun hl a

/-- Compatibility of `subgroupTrace` with the group-algebra action `Algebra.groupAlgebraEval` when
`H ⊴ G`. -/
theorem subgroupTrace_groupAlgebraEval {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [H.Normal]
    [Finite H] (x : S) (a : MonoidAlgebra R G) :
    subgroupTrace R S H (Algebra.groupAlgebraEval G R S x a) =
      Algebra.groupAlgebraEval (G ⧸ H) R (FixedPoints.subalgebra R S H) (subgroupTrace R S H x)
        (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' H) a) := by
  let _ : Fintype H := Fintype.ofFinite H
  have hl : ((subgroupTrace R S H).restrictScalars R).comp (Algebra.groupAlgebraEval G R S x) =
      (Algebra.groupAlgebraEval (G ⧸ H) R (FixedPoints.subalgebra R S H)
        (subgroupTrace R S H x)).comp
        (MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.mk' H)).toLinearMap := by
    refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, MonoidAlgebra.lsingle_apply,
      Algebra.groupAlgebraEval_single, AlgHom.toLinearMap_apply,
      MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, QuotientGroup.mk'_apply,
      Subalgebra.coe_smul]
    change (subgroupTrace R S H (r • g • x) : S) =
      r • ((QuotientGroup.mk (s := H) g • subgroupTrace R S H x : FixedPoints.subalgebra R S H) : S)
    have hsmul :
        ((QuotientGroup.mk (s := H) g • subgroupTrace R S H x : FixedPoints.subalgebra R S H) : S) =
          g • (subgroupTrace R S H x : S) := rfl
    rw [coe_subgroupTrace, hsmul, coe_subgroupTrace, Finset.smul_sum]
    have hpull : ∑ h : H, (h : G) • (r • (g • x)) = r • ∑ h : H, ((h : G) * g) • x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [smul_comm (h : G) r, mul_smul]
    rw [hpull]
    refine congrArg (r • ·) ?_
    let econj : H ≃ H :=
      { toFun := fun h ↦ ⟨g⁻¹ * h.1 * g, ‹H.Normal›.conj_mem' h.1 h.2 g⟩
        invFun := fun h ↦ ⟨g * h.1 * g⁻¹, ‹H.Normal›.conj_mem h.1 h.2 g⟩
        left_inv := fun h ↦ Subtype.ext (by group)
        right_inv := fun h ↦ Subtype.ext (by group) }
    refine Fintype.sum_equiv econj (fun h : H ↦ ((h : G) * g) • x)
      (fun h' : H ↦ g • ((h' : G) • x)) fun h ↦ ?_
    rw [← mul_smul, show g * (econj h : G) = (h : G) * g by simp [econj, mul_assoc]]
  exact DFunLike.congr_fun hl a

/-- Forward inclusion of Proposition `\label{prop:normal-trace-lift}`: if `s` is a `G`-normal basis
generator of `S/R` and `H ⊴ G`, then `subgroupTrace R S H s` is a `(G ⧸ H)`-normal basis generator
of `S^H / R`. -/
theorem subgroupTrace_mem_normalBasisSet {G R S : Type*} [Group G] [Finite G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)
    [H.Normal] {s : S} (hs : s ∈ normalBasisSet G R S) :
    subgroupTrace R S H s ∈ normalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let t : FixedPoints.subalgebra R S H := subgroupTrace R S H s
  rw [mem_normalBasisSet_iff, Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval] at hs ⊢
  have heval (c : (G ⧸ H) → R) :
      ((Algebra.groupFunEval (G ⧸ H) R (FixedPoints.subalgebra R S H) t c :
          FixedPoints.subalgebra R S H) : S) =
        Algebra.groupFunEval G R S s (fun k ↦ c (QuotientGroup.mk k)) := by
    rw [Algebra.groupFunEval_apply, Algebra.groupFunEval_apply]
    change (FixedPoints.subalgebra R S H).val (∑ q : G ⧸ H, c q • (q • t)) = _
    rw [map_sum, ← Fintype.sum_equiv (cosetProdEquiv H)
      (fun p : (G ⧸ H) × H ↦ c (QuotientGroup.mk (p.1.out * p.2.1)) • ((p.1.out * p.2.1) • s))
      (fun k : G ↦ c (QuotientGroup.mk k) • (k • s)) fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq_smul : ((q • t : FixedPoints.subalgebra R S H) : S) = q.out • (t : S) := by
      nth_rw 1 [← Quotient.out_eq' q]; rfl
    change c q • ((q • t : FixedPoints.subalgebra R S H) : S) = _
    rw [hq_smul, show (t : S) = ∑ h : H, (h : G) • s from coe_subgroupTrace R S H s,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hmk : QuotientGroup.mk (s := H) (q.out * h.1) = q :=
      (QuotientGroup.eq.mpr (by simp)).trans (Quotient.out_eq' q)
    rw [hmk, mul_smul]
  refine ⟨fun c₁ c₂ hc ↦ funext fun q ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have hc' : Algebra.groupFunEval G R S s (fun g ↦ c₁ (QuotientGroup.mk g)) =
        Algebra.groupFunEval G R S s (fun g ↦ c₂ (QuotientGroup.mk g)) := by
      rw [← heval c₁, ← heval c₂, hc]
    exact congr_fun (hs.1 hc') k
  · obtain ⟨f, hf⟩ := hs.2 (z : S)
    have hf_inv (h : H) (k : G) : f ((h : G)⁻¹ * k) = f k := by
      have hz_fix : (h : G) • Algebra.groupFunEval G R S s f = Algebra.groupFunEval G R S s f :=
        hf.symm ▸ z.2 h
      have hreind : (h : G) • Algebra.groupFunEval G R S s f =
          Algebra.groupFunEval G R S s (fun g ↦ f ((h : G)⁻¹ * g)) := by
        rw [Algebra.groupFunEval_apply, Algebra.groupFunEval_apply, Finset.smul_sum,
          ← Fintype.sum_equiv (Equiv.mulLeft (h : G))
            (fun g : G ↦ (h : G) • (f g • (g • s)))
            (fun g' : G ↦ f ((h : G)⁻¹ * g') • (g' • s)) fun g ↦ by
              simp [smul_comm (h : G) (f g), mul_smul]]
      exact congr_fun (hs.1 (hreind.symm.trans hz_fix)) k
    let c : (G ⧸ H) → R := fun q ↦ Quotient.liftOn q f fun k₁ k₂ hrel ↦ by
      have hconj : k₂ * k₁⁻¹ ∈ H := by
        simpa [mul_assoc] using ‹H.Normal›.conj_mem (k₁⁻¹ * k₂)
          (QuotientGroup.leftRel_apply.mp hrel) k₁
      simpa [mul_assoc] using hf_inv ⟨k₂ * k₁⁻¹, hconj⟩ k₂
    exact ⟨c, Subtype.ext ((heval c).trans hf)⟩

/-- Proposition (`\label{prop:normal-trace-lift}`, second assertion): For any finite `G`-Galois
extension `S/R` of commutative `K`-algebras with `R` finite-dimensional over `K` and any normal
subgroup `H ⊴ G`, `subgroupTrace R S H '' normalBasisSet G R S =
normalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H)`. -/
theorem image_subgroupTrace_normalBasisSet (K : Type*) {G R S : Type*} [Field K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) [H.Normal] :
    subgroupTrace R S H '' normalBasisSet G R S =
      normalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H) := by
  refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact subgroupTrace_mem_normalBasisSet H hs)
    fun x hx ↦ ?_
  obtain ⟨s, hs⟩ := exists_normalBasisGenerator K G R S
  let Q := G ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  let S_H := FixedPoints.subalgebra R S H
  let t : S_H := subgroupTrace R S H s
  have ht_bij : Function.Bijective (Algebra.groupAlgebraEval Q R S_H t) :=
    (Algebra.isNormalBasisGenerator_iff_bijective_groupAlgebraEval Q R S_H t).mp
      (subgroupTrace_mem_normalBasisSet H hs)
  have hx_bij : Function.Bijective (Algebra.groupAlgebraEval Q R S_H x) :=
    (Algebra.isNormalBasisGenerator_iff_bijective_groupAlgebraEval Q R S_H x).mp hx
  obtain ⟨v, hv⟩ := ht_bij.2 x
  obtain ⟨w, hw⟩ := hx_bij.2 t
  have hwv : w * v = 1 := ht_bij.1 (by rw [groupAlgebraEval_mul, hv, hw, groupAlgebraEval_one])
  have hvw : v * w = 1 := hx_bij.1 (by rw [groupAlgebraEval_mul, hw, hv, groupAlgebraEval_one])
  have hv_unit : IsUnit v := ⟨⟨v, w, hvw, hwv⟩, rfl⟩
  let πAlg : MonoidAlgebra R G →ₐ[K] MonoidAlgebra R Q :=
    MonoidAlgebra.mapDomainAlgHom K R (QuotientGroup.mk' H)
  have hπ_surj : Function.Surjective πAlg := fun a ↦ by
    refine ⟨∑ q : Q, MonoidAlgebra.single q.out (a.coeff q), ?_⟩
    rw [map_sum, show ∑ q' : Q, πAlg (MonoidAlgebra.single q'.out (a.coeff q')) =
        ∑ q' : Q, MonoidAlgebra.single q' (a.coeff q') from
      Finset.sum_congr rfl fun q' _ ↦ by
        rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          QuotientGroup.mk'_apply, QuotientGroup.out_eq']]
    ext q
    let cq : MonoidAlgebra R Q →ₗ[R] R :=
      (Finsupp.lapply q).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
    change cq (∑ q' : Q, MonoidAlgebra.single q' (a.coeff q')) = a.coeff q
    rw [map_sum, Finset.sum_eq_single q]
    · simp [cq]
    · intro q' _ hne; simp [cq, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · simp
  have : Module.Finite R (MonoidAlgebra R G) := Module.Finite.of_basis (MonoidAlgebra.basis G R)
  have : FiniteDimensional K (MonoidAlgebra R G) := Module.Finite.trans R (MonoidAlgebra R G)
  have : Module.Finite R (MonoidAlgebra R Q) := Module.Finite.of_basis (MonoidAlgebra.basis Q R)
  have : FiniteDimensional K (MonoidAlgebra R Q) := Module.Finite.trans R (MonoidAlgebra R Q)
  have hv_mem : v ∈ πAlg '' {a : MonoidAlgebra R G | IsUnit a} := by
    rw [image_isUnit_eq hπ_surj]; exact hv_unit
  obtain ⟨_, ⟨u₀, rfl⟩, hπu⟩ := hv_mem
  let y : S := Algebra.groupAlgebraEval G R S s (u₀ : MonoidAlgebra R G)
  have hy_nb : y ∈ normalBasisSet G R S := by
    rw [mem_normalBasisSet_iff,
      Algebra.isNormalBasisGenerator_iff_bijective_groupAlgebraEval] at hs ⊢
    let mulRightU : MonoidAlgebra R G ≃ₗ[R] MonoidAlgebra R G :=
      { toLinearMap := LinearMap.mulRight R (u₀ : MonoidAlgebra R G)
        invFun := LinearMap.mulRight R (↑u₀⁻¹ : MonoidAlgebra R G)
        left_inv := fun a ↦ by simp [mul_assoc]
        right_inv := fun a ↦ by simp [mul_assoc] }
    have heval_y : Algebra.groupAlgebraEval G R S y =
        (Algebra.groupAlgebraEval G R S s).comp mulRightU.toLinearMap :=
      LinearMap.ext fun a ↦ (groupAlgebraEval_mul s a (u₀ : MonoidAlgebra R G)).symm
    exact heval_y ▸ hs.comp mulRightU.bijective
  refine ⟨y, hy_nb, ?_⟩
  have hπu' : MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' H)
      (u₀ : MonoidAlgebra R G) = v := hπu
  rw [subgroupTrace_groupAlgebraEval H s (u₀ : MonoidAlgebra R G), hπu', hv]

/-- Over a subsingleton group `P` (`|P| = 1`), an element `x` of an `R`-algebra `S'` with
`[Algebra.IsInvariant R S' P] [FaithfulSMul R S']` is a `P`-normal basis generator over `R` if and
only if `x` is a unit of `S'`. -/
theorem mem_normalBasisSet_iff_isUnit_of_subsingleton {P R S' : Type*} [Group P] [Subsingleton P]
    [CommRing R] [CommRing S'] [Algebra R S'] [MulSemiringAction P S']
    [Algebra.IsInvariant R S' P] [FaithfulSMul R S'] (x : S') :
    x ∈ normalBasisSet P R S' ↔ IsUnit x := by
  let _ : Fintype P := @Fintype.ofSubsingleton P 1 _
  have h1 : ∀ p : P, p = 1 := fun p ↦ Subsingleton.elim p 1
  let eRS' : R ≃ₐ[R] S' :=
    AlgEquiv.ofBijective (Algebra.ofId R S')
      ⟨FaithfulSMul.algebraMap_injective R S',
       fun y ↦ Algebra.IsInvariant.isInvariant (A := R) (G := P) y fun p ↦ by rw [h1 p, one_smul]⟩
  obtain ⟨r, rfl⟩ : ∃ r : R, eRS' r = x := eRS'.surjective x
  have hunit_R : IsUnit (eRS' r) ↔ IsUnit r :=
    ⟨fun hx ↦ by simpa using hx.map eRS'.symm, fun hr ↦ hr.map eRS'⟩
  rw [hunit_R, mem_normalBasisSet_iff, Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval]
  let eFun : (P → R) ≃ₗ[R] R :=
    { toFun := fun f ↦ f 1, invFun := fun a _ ↦ a
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun p ↦ by rw [h1 p], right_inv := fun _ ↦ rfl }
  have hcomp : eRS'.symm.toLinearMap.comp
      ((Algebra.groupFunEval P R S' (eRS' r)).comp eFun.symm.toLinearMap) =
      LinearMap.mulRight R r := LinearMap.ext fun c ↦ by
    have huniv : (Finset.univ : Finset P) = {1} := by ext p; simp [h1 p]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply, eFun,
      LinearEquiv.coe_symm_mk, Algebra.groupFunEval_apply, huniv, Finset.sum_singleton, one_smul,
      LinearMap.mulRight_apply]
    rw [show c • eRS' r = eRS' (c * r) by rw [← smul_eq_mul, map_smul], eRS'.symm_apply_apply]
  rw [← Function.Bijective.of_comp_iff _ eFun.symm.bijective,
    ← Function.Bijective.of_comp_iff' eRS'.symm.bijective]
  change Function.Bijective (eRS'.symm.toLinearMap.comp
    ((Algebra.groupFunEval P R S' (eRS' r)).comp eFun.symm.toLinearMap)) ↔ IsUnit r
  rw [hcomp]
  refine ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hbij.2 1
    exact ⟨⟨r, b, mul_comm b r ▸ hb, hb⟩, rfl⟩
  · subst hu
    exact ⟨fun a b hab ↦ by simpa [mul_assoc] using congrArg (· * (↑u⁻¹ : R)) hab,
      fun a ↦ ⟨a * (↑u⁻¹ : R), by simp [mul_assoc]⟩⟩

/-- Proposition (`\label{prop:normal-trace-lift}`, `H = ⊤` fixed-point form): The full-group trace
`subgroupTrace R S ⊤` maps `normalBasisSet G R S` onto the units of
`FixedPoints.subalgebra R S ⊤`. -/
theorem image_subgroupTrace_top_normalBasisSet (K : Type*) {G R S : Type*} [Field K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    subgroupTrace R S (⊤ : Subgroup G) '' normalBasisSet G R S =
      {z : FixedPoints.subalgebra R S (⊤ : Subgroup G) | IsUnit z} := by
  rw [image_subgroupTrace_normalBasisSet K (⊤ : Subgroup G)]
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨by rintro ⟨a⟩ ⟨b⟩; exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  obtain ⟨hfaith, hinv, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp
    (Algebra.isFiniteEtaleTorsor_quotient_fixedPoints (G := G) (R := R) (S := S) (⊤ : Subgroup G))
  exact Set.ext fun z ↦ mem_normalBasisSet_iff_isUnit_of_subsingleton z

/-- Proposition (`\label{prop:normal-trace-lift}`, third assertion): The `R`-valued full-group
trace `groupTrace G R S : S →ₗ[R] R` maps `normalBasisSet G R S` onto `{r : R | IsUnit r}`
($\mathrm{Tr}_G(\mathcal{N}_G(S/R)) = R^\times$). -/
theorem image_groupTrace_normalBasisSet_eq_units (K : Type*) {G R S : Type*} [Field K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    (have := (TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h).1
     groupTrace G R S '' normalBasisSet G R S) = {r : R | IsUnit r} := by
  obtain ⟨hfaith, _, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
  dsimp only
  have hcomp : ⇑(groupTrace G R S) =
      ⇑(fixedPointsTopAlgEquiv G R S).symm ∘ ⇑(subgroupTrace R S (⊤ : Subgroup G)) := rfl
  rw [hcomp, Set.image_comp, image_subgroupTrace_top_normalBasisSet K]
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, hr⟩ ↦ hr ▸ hz.map (fixedPointsTopAlgEquiv G R S).symm,
    fun hr ↦ ⟨fixedPointsTopAlgEquiv G R S r, hr.map (fixedPointsTopAlgEquiv G R S),
      (fixedPointsTopAlgEquiv G R S).symm_apply_apply r⟩⟩

/-- Explicit sum formulation of $\mathrm{Tr}_G(\mathcal{N}_G(S/R)) = R^\times$ when
`[Fintype G]`. -/
theorem setOf_exists_mem_normalBasisSet_sum_smul_eq (K : Type*) {G R S : Type*} [Field K] [Group G]
    [Fintype G] [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    {r : R | ∃ x ∈ normalBasisSet G R S, algebraMap R S r = ∑ g : G, g • x} =
      {r : R | IsUnit r} := by
  obtain ⟨hfaith, _, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
  rw [← image_groupTrace_normalBasisSet_eq_units K (G := G) (R := R) (S := S)]
  dsimp only
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, FaithfulSMul.algebraMap_injective R S
    ((algebraMap_groupTrace G R S x).trans hr.symm)⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, hr ▸ algebraMap_groupTrace G R S x⟩⟩

/-- For any subgroup `U ≤ G`, if `s` is a `U`-normal basis generator of `S` over `S^U`, then its
`U`-trace `subgroupTrace R S U s` is a unit in `FixedPoints.subalgebra R S U`. -/
theorem isUnit_subgroupTrace_of_mem_normalBasisSet (K : Type*) {G R S : Type*} [Field K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (U : Subgroup G) {s : S}
    (hs : s ∈ normalBasisSet U (FixedPoints.subalgebra R S U) S) :
    IsUnit (subgroupTrace R S U s) := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (⊤ : Subgroup U) := Fintype.ofFinite _
  let R_U := FixedPoints.subalgebra R S U
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  have : FiniteDimensional K R_U := finiteDimensional_fixedPoints_subalgebra K R S U
  have hU_tor : TauCeti.Algebra.IsFiniteEtaleTorsor U R_U S :=
    Algebra.isFiniteEtaleTorsor_fixedPoints U
  obtain ⟨hfaithU, _, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp hU_tor
  have hmem : groupTrace U R_U S s ∈ {a : R_U | IsUnit a} := by
    rw [← image_groupTrace_normalBasisSet_eq_units K (G := U) (R := R_U) (S := S)]
    exact ⟨s, hs, rfl⟩
  have heq : subgroupTrace R S U s = groupTrace U R_U S s := Subtype.ext <| by
    change (subgroupTrace R S U s : S) = algebraMap R_U S (groupTrace U R_U S s)
    rw [coe_subgroupTrace, algebraMap_groupTrace U R_U S s]; rfl
  rwa [heq]

/-- Proposition (`\label{prop:normal-trace-lift}`, first assertion): For any finite `G`-Galois
extension `S/R` of commutative `K`-algebras with `R` finite-dimensional over `K` and any subgroup
`H ≤ G`, the trace map `subgroupTrace R S H : S → S^H` is surjective. -/
theorem subgroupTrace_surjective (K : Type*) {G R S : Type*} [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) :
    Function.Surjective (subgroupTrace R S H) := by
  let _ : Algebra K S := Algebra.compHom S (algebraMap K R)
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Fintype H := Fintype.ofFinite H
  let R_H := FixedPoints.subalgebra R S H
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  have : FiniteDimensional K R_H := finiteDimensional_fixedPoints_subalgebra K R S H
  have hH_tor : TauCeti.Algebra.IsFiniteEtaleTorsor H R_H S :=
    Algebra.isFiniteEtaleTorsor_fixedPoints H
  obtain ⟨hfaithH, _, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp hH_tor
  have h1 : (1 : R_H) ∈ groupTrace H R_H S '' normalBasisSet H R_H S := by
    rw [image_groupTrace_normalBasisSet_eq_units K (G := H) (R := R_H) (S := S)]
    exact isUnit_one
  obtain ⟨y, _, hy⟩ := h1
  have hy_tr : subgroupTrace R S H y = 1 := by
    have heq : subgroupTrace R S H y = groupTrace H R_H S y := Subtype.ext <| by
      change (subgroupTrace R S H y : S) = algebraMap R_H S (groupTrace H R_H S y)
      rw [coe_subgroupTrace, algebraMap_groupTrace H R_H S y]; rfl
    rw [heq, hy]
  exact fun z ↦ ⟨z • y, by rw [LinearMap.map_smul, hy_tr, smul_eq_mul, mul_one]⟩

end NormalTraceLift

/-! ### 5. Zariski Openness of Normal Basis Generators -/

section ZariskiOpenNormalBasis

/-- Lemma (`\label{lem:nonemptyzariskinb}`, openness): The set `normalBasisSet G R S` is Zariski
open in the finite-dimensional affine `K`-space `S`. -/
theorem normalBasisSet_isOpen_zariski (K G R S : Type*) [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    have := finiteDimensional_of_isFiniteEtaleTorsor K G R S
    @IsOpen S (affineSpaceZariskiTopology K S S) (normalBasisSet G R S) := by
  dsimp only
  let _ : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  have : SMulCommClass G K S := smulCommClass_of_isScalarTower G K R S
  have : Module.Finite S (MonoidAlgebra S G) := Module.Finite.of_basis (MonoidAlgebra.basis G S)
  have : FiniteDimensional K (MonoidAlgebra S G) := Module.Finite.trans S (MonoidAlgebra S G)
  have hpre : normalBasisSet G R S =
      resolventLinearMap K G S ⁻¹' {a : MonoidAlgebra S G | IsUnit a} :=
    Set.ext fun x ↦ mem_normalBasisSet_iff_isUnit_resolvent x
  let _ : TopologicalSpace S := affineSpaceZariskiTopology K S S
  let _ : TopologicalSpace (MonoidAlgebra S G) :=
    affineSpaceZariskiTopology K (MonoidAlgebra S G) (MonoidAlgebra S G)
  rw [hpre]
  exact (units_isOpen_zariski K (MonoidAlgebra S G)).preimage
    (linearMap_continuous_zariski (resolventLinearMap K G S))

/-- Lemma: `normalBasisSet G R S` is a nonempty Zariski-open
subset of the affine `K`-space `S`. -/
theorem normalBasisSet_nonempty_and_isOpen_zariski (K G R S : Type*) [Field K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    have := finiteDimensional_of_isFiniteEtaleTorsor K G R S
    (normalBasisSet G R S).Nonempty ∧
      @IsOpen S (affineSpaceZariskiTopology K S S) (normalBasisSet G R S) :=
  ⟨exists_normalBasisGenerator K G R S, normalBasisSet_isOpen_zariski K G R S⟩

end ZariskiOpenNormalBasis

/-! ### 6. Completely Normal Basis Generators, Zariski Openness, and Finite-Field Counterexample -/

section CompletelyNormalBasis

/-- An element `x : S` is a `G`-completely normal basis generator for `S/R` if `x` is an `H`-normal
basis generator of `S` over `FixedPoints.subalgebra R S H` for every subgroup `H ≤ G`. -/
def IsCompletelyNormalBasisGenerator (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (x : S) : Prop :=
  ∀ H : Subgroup G, Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R S H) S x

theorem isCompletelyNormalBasisGenerator_def (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (x : S) :
    IsCompletelyNormalBasisGenerator G R S x =
      ∀ H : Subgroup G, Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R S H) S x := by
  rfl

@[simp]
theorem isCompletelyNormalBasisGenerator_iff {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] {x : S} :
    IsCompletelyNormalBasisGenerator G R S x ↔
      ∀ H : Subgroup G, Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R S H) S x := by
  exact Iff.rfl

/-- The set `\mathcal{CN}_G(S/R)` of `G`-completely normal basis generators for `S/R`. -/
def completelyNormalBasisSet (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] : Set S :=
  {x : S | IsCompletelyNormalBasisGenerator G R S x}

theorem completelyNormalBasisSet_def (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] :
    completelyNormalBasisSet G R S = {x : S | IsCompletelyNormalBasisGenerator G R S x} := by
  rfl

@[simp]
theorem mem_completelyNormalBasisSet_iff {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] {x : S} :
    x ∈ completelyNormalBasisSet G R S ↔ IsCompletelyNormalBasisGenerator G R S x := by
  exact Iff.rfl

/-- Intersection formula $\mathcal{CN}_G(S/R) = \bigcap_{H \le G} \mathcal{N}_H(S/S^H)$. -/
theorem completelyNormalBasisSet_eq_iInter (G R S : Type*) [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] :
    completelyNormalBasisSet G R S =
      ⋂ H : Subgroup G, normalBasisSet H (FixedPoints.subalgebra R S H) S := by
  ext x; simp

/-- Base-ring independence of `Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R S H) S x`,
since the underlying carrier `{s : S | ∀ h : H, h • s = s}` and its multiplication action on `S`
depend only on `H` and `S`. -/
theorem isNormalBasisGenerator_fixedPoints_iff_of_baseRing (R₁ R₂ : Type*) {G S : Type*}
    [Group G] [CommRing R₁] [CommRing R₂] [CommRing S] [Algebra R₁ S] [Algebra R₂ S]
    [MulSemiringAction G S] [SMulCommClass G R₁ S] [SMulCommClass G R₂ S]
    (H : Subgroup G) (x : S) :
    Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R₁ S H) S x ↔
      Algebra.IsNormalBasisGenerator H (FixedPoints.subalgebra R₂ S H) S x := by
  let eR : FixedPoints.subalgebra R₁ S H ≃+* FixedPoints.subalgebra R₂ S H :=
    { toFun := fun a ↦ ⟨a.1, a.2⟩, invFun := fun a ↦ ⟨a.1, a.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact isNormalBasisGenerator_congr_equiv (MulEquiv.refl H) eR (RingEquiv.refl S)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x

/-- Invariance of `IsCompletelyNormalBasisGenerator G R S x` under changing the base ring `R`. -/
theorem isCompletelyNormalBasisGenerator_iff_of_baseRing (R₁ R₂ : Type*) {G S : Type*} [Group G]
    [CommRing R₁] [CommRing R₂] [CommRing S] [Algebra R₁ S] [Algebra R₂ S] [MulSemiringAction G S]
    [SMulCommClass G R₁ S] [SMulCommClass G R₂ S] (x : S) :
    IsCompletelyNormalBasisGenerator G R₁ S x ↔ IsCompletelyNormalBasisGenerator G R₂ S x :=
  forall_congr' fun H ↦ isNormalBasisGenerator_fixedPoints_iff_of_baseRing R₁ R₂ H x

/-- Invariance of `completelyNormalBasisSet G R S` under changing the base ring `R`. -/
theorem completelyNormalBasisSet_eq_of_baseRing (G R₁ R₂ S : Type*) [Group G] [CommRing R₁]
    [CommRing R₂] [CommRing S] [Algebra R₁ S] [Algebra R₂ S] [MulSemiringAction G S]
    [SMulCommClass G R₁ S] [SMulCommClass G R₂ S] :
    completelyNormalBasisSet G R₁ S = completelyNormalBasisSet G R₂ S :=
  Set.ext fun x ↦ isCompletelyNormalBasisGenerator_iff_of_baseRing R₁ R₂ x

/-- Every `G`-completely normal basis generator of `S/R` (when `S^G = R`) is in particular a
`G`-normal basis generator of `S/R` (the condition at `H = ⊤`). -/
theorem IsCompletelyNormalBasisGenerator.isNormalBasisGenerator {G R S : Type*} [Group G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [Algebra.IsInvariant R S G] [FaithfulSMul R S] {x : S}
    (hx : IsCompletelyNormalBasisGenerator G R S x) :
    Algebra.IsNormalBasisGenerator G R S x :=
  (isNormalBasisGenerator_congr_equiv (@Subgroup.topEquiv G _)
    (fixedPointsTopAlgEquiv G R S).symm.toRingEquiv (RingEquiv.refl S)
    (fun a s ↦ by
      change a.1 * s = ((fixedPointsTopAlgEquiv G R S).symm a) • s
      rw [Algebra.smul_def, ← coe_fixedPointsTopAlgEquiv_apply G R S, AlgEquiv.apply_symm_apply])
    (fun _ _ ↦ rfl) x).mp (hx (⊤ : Subgroup G))

/-- `completelyNormalBasisSet G R S ⊆ normalBasisSet G R S` whenever `S^G = R`. -/
theorem completelyNormalBasisSet_subset_normalBasisSet (G R S : Type*) [Group G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [Algebra.IsInvariant R S G] [FaithfulSMul R S] :
    completelyNormalBasisSet G R S ⊆ normalBasisSet G R S :=
  fun _ hx ↦ hx.isNormalBasisGenerator

/-- Zariski openness of `completelyNormalBasisSet G R S` in `S` (valid over any field `K`, finite
or infinite, as a finite intersection of Zariski-open subsets). -/
theorem completelyNormalBasisSet_isOpen_zariski (K G R S : Type*) [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    have := finiteDimensional_of_isFiniteEtaleTorsor K G R S
    @IsOpen S (affineSpaceZariskiTopology K S S) (completelyNormalBasisSet G R S) := by
  dsimp only
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  let _ : TopologicalSpace S := affineSpaceZariskiTopology K S S
  rw [completelyNormalBasisSet_eq_iInter]
  refine isOpen_iInter_of_finite fun H ↦ ?_
  have : FiniteDimensional K (FixedPoints.subalgebra R S H) :=
    finiteDimensional_fixedPoints_subalgebra K R S H
  have : TauCeti.Algebra.IsFiniteEtaleTorsor H (FixedPoints.subalgebra R S H) S :=
    Algebra.isFiniteEtaleTorsor_fixedPoints H
  exact normalBasisSet_isOpen_zariski K H (FixedPoints.subalgebra R S H) S

/-- Theorem: Over an infinite field `K`, the set
`completelyNormalBasisSet G R S` is a nonempty Zariski-open subset of the affine `K`-space `S`. -/
theorem completelyNormalBasisSet_nonempty_and_isOpen_zariski (K G R S : Type*) [Field K]
    [Infinite K] [Group G] [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S]
    [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    have := finiteDimensional_of_isFiniteEtaleTorsor K G R S
    (completelyNormalBasisSet G R S).Nonempty ∧
      @IsOpen S (affineSpaceZariskiTopology K S S) (completelyNormalBasisSet G R S) := by
  dsimp only
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  have hopen_H (H : Subgroup G) :
      (normalBasisSet H (FixedPoints.subalgebra R S H) S).Nonempty ∧
        @IsOpen S (affineSpaceZariskiTopology K S S)
          (normalBasisSet H (FixedPoints.subalgebra R S H) S) := by
    have : FiniteDimensional K (FixedPoints.subalgebra R S H) :=
      finiteDimensional_fixedPoints_subalgebra K R S H
    have : TauCeti.Algebra.IsFiniteEtaleTorsor H (FixedPoints.subalgebra R S H) S :=
      Algebra.isFiniteEtaleTorsor_fixedPoints H
    exact normalBasisSet_nonempty_and_isOpen_zariski K H (FixedPoints.subalgebra R S H) S
  refine ⟨?_, completelyNormalBasisSet_isOpen_zariski K G R S⟩
  rw [completelyNormalBasisSet_eq_iInter]
  exact nonempty_iInter_zariskiOpen_of_finite (K := K) (V := S)
    (fun H ↦ (hopen_H H).2) (fun H ↦ (hopen_H H).1)

/-- Theorem (`\label{thm:completenormalbasis}`, existence corollary): Over an infinite field `K`,
every finite `G`-Galois extension `S/R` with `R` finite-dimensional over `K` admits a
`G`-completely normal basis generator. -/
theorem exists_completelyNormalBasisGenerator (K G R S : Type*) [Field K] [Infinite K] [Group G]
    [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    ∃ x : S, IsCompletelyNormalBasisGenerator G R S x :=
  (completelyNormalBasisSet_nonempty_and_isOpen_zariski K G R S).1

end CompletelyNormalBasis

section SwapExample

attribute [local instance] Algebra.prodSwapMulSemiringAction Algebra.prodSwapSMulCommClass

/-- On `ZMod 3 × ZMod 3` with the coordinate-swap `Multiplicative (ZMod 2)`-action
(`Algebra.prodSwapMulSemiringAction`), the nontrivial element `Multiplicative.ofAdd 1` swaps
coordinates: `Multiplicative.ofAdd 1 • (a, b) = (b, a)`. -/
theorem prodSwap_smul_zmod3 (a b : ZMod 3) :
    Multiplicative.ofAdd (1 : ZMod 2) • (a, b) = (b, a) := by
  let τ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  obtain ⟨_, hinv, _⟩ :=
    TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp (Algebra.isFiniteEtaleTorsor_prodSwap (ZMod 3))
  let e : ZMod 3 × ZMod 3 := (1, 0)
  have he_idem : (τ • e) * (τ • e) = τ • e := by rw [← smul_mul', show e * e = e by decide]
  have he_ne0 : τ • e ≠ (0, 0) := fun h0 ↦ by
    have h0' : τ • (τ • e) = τ • (0 : ZMod 3 × ZMod 3) := congrArg (τ • ·) h0
    rw [← mul_smul, show τ * τ = 1 by decide, one_smul, smul_zero] at h0'
    revert h0'; decide
  have he_ne1 : τ • e ≠ (1, 1) := fun h1 ↦ by
    have h1' : τ • (τ • e) = τ • (1 : ZMod 3 × ZMod 3) := congrArg (τ • ·) h1
    rw [← mul_smul, show τ * τ = 1 by decide, one_smul, smul_one] at h1'
    revert h1'; decide
  have he_ne_e : τ • e ≠ (1, 0) := fun hfix ↦ by
    obtain ⟨c, hc⟩ := hinv.isInvariant e fun g ↦ by
      fin_cases g
      · exact one_smul _ e
      · exact hfix
    revert c hc; decide
  have hτe : τ • e = (0, 1) := by
    rcases hp : τ • e with ⟨x, y⟩
    rw [hp] at he_idem he_ne0 he_ne1 he_ne_e
    fin_cases x <;> fin_cases y <;> revert he_idem he_ne0 he_ne1 he_ne_e <;> decide
  have hτe' : τ • ((0, 1) : ZMod 3 × ZMod 3) = (1, 0) := by
    rw [show ((0, 1) : ZMod 3 × ZMod 3) = 1 - e by decide, smul_sub, smul_one, hτe]; decide
  rw [show (a, b) = a • e + b • ((0, 1) : ZMod 3 × ZMod 3) by ext <;> simp [e],
    smul_add, smul_comm τ a, smul_comm τ b, hτe, hτe']
  ext <;> simp

/-- Example: For `K = ZMod 3`,
`S = ZMod 3 × ZMod 3`, and `G = Multiplicative (ZMod 2)` acting by coordinate swap
(`Algebra.prodSwapMulSemiringAction`), `S/K` is `G`-Galois yet admits no `G`-completely normal
basis generator (`completelyNormalBasisSet G (ZMod 3) (ZMod 3 × ZMod 3) = ∅`), showing that the
infinite-field hypothesis in Theorem `\label{thm:completenormalbasis}` cannot be omitted. -/
theorem completelyNormalBasisSet_zmod3_prod_empty :
    TauCeti.Algebra.IsFiniteEtaleTorsor (Multiplicative (ZMod 2)) (ZMod 3) (ZMod 3 × ZMod 3) ∧
      completelyNormalBasisSet (Multiplicative (ZMod 2)) (ZMod 3) (ZMod 3 × ZMod 3) = ∅ := by
  let G := Multiplicative (ZMod 2)
  let S := ZMod 3 × ZMod 3
  have htor : TauCeti.Algebra.IsFiniteEtaleTorsor G (ZMod 3) S :=
    Algebra.isFiniteEtaleTorsor_prodSwap (ZMod 3)
  obtain ⟨hfaith, hinv, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp htor
  refine ⟨htor, Set.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hx ↦ ?_⟩
  obtain ⟨hfaith_bot, hinv_bot, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp
    (Algebra.isFiniteEtaleTorsor_fixedPoints (G := G) (R := ZMod 3) (S := S) (⊥ : Subgroup G))
  have hx_unit : IsUnit ((a, b) : S) :=
    (mem_normalBasisSet_iff_isUnit_of_subsingleton
      (R := FixedPoints.subalgebra (ZMod 3) S (⊥ : Subgroup G)) ((a, b) : S)).mp
      (hx (⊥ : Subgroup G))
  have ha_ne : a ≠ 0 := (Prod.isUnit_iff.mp hx_unit).1.ne_zero
  have hb_ne : b ≠ 0 := (Prod.isUnit_iff.mp hx_unit).2.ne_zero
  have hx_nb : Algebra.IsNormalBasisGenerator G (ZMod 3) S (a, b) :=
    completelyNormalBasisSet_subset_normalBasisSet G (ZMod 3) S hx
  let c : G → ZMod 3 := fun g ↦ if g = 1 then a else -b
  have hrel : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 →
      x • ((x, y) : S) + (-y) • ((y, x) : S) = 0 := by decide
  have hsum : (∑ g : G, c g • (g • ((a, b) : S))) = 0 := by
    rw [show (Finset.univ : Finset G) = {1, Multiplicative.ofAdd 1} by decide,
      Finset.sum_pair (by decide)]
    have hc1 : c 1 = a := rfl
    have hcτ : c (Multiplicative.ofAdd 1) = -b := ite_eq_right (by decide)
    rw [hc1, hcτ, one_smul, prodSwap_smul_zmod3]
    exact hrel a b ha_ne hb_ne
  exact ha_ne ((Fintype.linearIndependent_iff.mp hx_nb.linearIndependent) c hsum 1)

end SwapExample

/-! ### 7. Lifting Completely Normal Basis Generators along Subgroup Trace -/

section CompletelyNormalTraceLift

/-- Lemma: For any finite `G`-Galois extension
`S/R` over a finite-dimensional `K`-algebra `R` (`K` an arbitrary field, finite or infinite) and
any normal subgroup `H ⊴ G`, `subgroupTrace R S H` carries `completelyNormalBasisSet G R S` into
`completelyNormalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H)`. -/
theorem image_subgroupTrace_completelyNormalBasisSet_subset (K : Type*) {G R S : Type*} [Field K]
    [Group G] [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (H : Subgroup G) [H.Normal] :
    subgroupTrace R S H '' completelyNormalBasisSet G R S ⊆
      completelyNormalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H) := by
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  rintro _ ⟨x, hx, rfl⟩ Q
  let V : Subgroup G := Q.comap (QuotientGroup.mk' H)
  have hHV : H ≤ V := QuotientGroup.ker_mk' H ▸ Subgroup.ker_le_comap (QuotientGroup.mk' H) Q
  let R_V := FixedPoints.subalgebra R S V
  let H_V : Subgroup V := H.subgroupOf V
  have : H_V.Normal := Subgroup.Normal.subgroupOf ‹H.Normal› V
  have : FiniteDimensional K R_V := finiteDimensional_fixedPoints_subalgebra K R S V
  have : TauCeti.Algebra.IsFiniteEtaleTorsor V R_V S := Algebra.isFiniteEtaleTorsor_fixedPoints V
  have hyV : subgroupTrace R_V S H_V x ∈
      normalBasisSet (V ⧸ H_V) R_V (FixedPoints.subalgebra R_V S H_V) := by
    rw [← image_subgroupTrace_normalBasisSet K (G := V) (R := R_V) (S := S) H_V]
    exact ⟨x, hx V, rfl⟩
  let π : V →* G ⧸ H := (QuotientGroup.mk' H).comp V.subtype
  have hrange : π.range = Q := by
    ext q
    simp only [π, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨_, hgV, hq⟩ ↦ hq ▸ hgV, fun hq ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, hq, rfl⟩
  have hker : π.ker = H_V := by ext v; simp [π, H_V, Subgroup.mem_subgroupOf]
  let eG : V ⧸ H_V ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange π).trans (MulEquiv.subgroupCongr hrange))
  let eR : R_V ≃+* FixedPoints.subalgebra R (FixedPoints.subalgebra R S H) Q :=
    { toFun := fun a ↦ ⟨⟨a.1, fun h ↦ a.2 ⟨h.1, hHV h.2⟩⟩, fun q ↦ Subtype.ext <| by
        have hq_mem : (q : G ⧸ H) ∈ π.range := by rw [hrange]; exact q.2
        obtain ⟨v, hv⟩ := hq_mem
        change ((q : G ⧸ H) • (⟨a.1, _⟩ : FixedPoints.subalgebra R S H)).1 = a.1
        rw [← hv]; exact a.2 v⟩
      invFun := fun b ↦ ⟨b.1.1, fun v ↦ congrArg Subtype.val (b.2 ⟨QuotientGroup.mk v.1, v.2⟩)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eS : FixedPoints.subalgebra R_V S H_V ≃+* FixedPoints.subalgebra R S H :=
    { toFun := fun z ↦ ⟨z.1, fun h ↦ z.2 ⟨⟨h.1, hHV h.2⟩, h.2⟩⟩
      invFun := fun z ↦ ⟨z.1, fun h ↦ z.2 ⟨h.1.1, h.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hG_compat (w : V ⧸ H_V) (z : FixedPoints.subalgebra R_V S H_V) :
      eS (w • z) = eG w • eS z := by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective w; exact Subtype.ext rfl
  have heS_trace : eS (subgroupTrace R_V S H_V x) = subgroupTrace R S H x := by
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype H_V := Fintype.ofFinite H_V
    apply Subtype.ext
    change (subgroupTrace R_V S H_V x : S) = (subgroupTrace R S H x : S)
    rw [coe_subgroupTrace, coe_subgroupTrace]
    let eH : H_V ≃ H :=
      { toFun := fun k ↦ ⟨k.1.1, k.2⟩, invFun := fun h ↦ ⟨⟨h.1, hHV h.2⟩, h.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv eH (fun k : H_V ↦ ((k : V) : G) • x)
      (fun h : H ↦ (h : G) • x) fun _ ↦ rfl
  rw [← heS_trace]
  exact (isNormalBasisGenerator_congr_equiv eG eR eS (fun _ _ ↦ rfl) hG_compat
    (subgroupTrace R_V S H_V x)).mp hyV

private theorem exists_mul_of_mem_sup_normal {G : Type*} [Group G] (U H : Subgroup G) [H.Normal]
    {g : G} (hg : g ∈ U ⊔ H) :
    ∃ h ∈ H, ∃ u ∈ U, g = h * u := by
  let P : Subgroup G :=
    { carrier := {k : G | ∃ h ∈ H, ∃ u ∈ U, k = h * u}
      one_mem' := ⟨1, H.one_mem, 1, U.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, u₁, hu₁, rfl⟩ ⟨h₂, hh₂, u₂, hu₂, rfl⟩
        exact ⟨h₁ * (u₁ * h₂ * u₁⁻¹), H.mul_mem hh₁ (‹H.Normal›.conj_mem h₂ hh₂ u₁),
          u₁ * u₂, U.mul_mem hu₁ hu₂, by group⟩
      inv_mem' := by
        rintro _ ⟨h, hh, u, hu, rfl⟩
        exact ⟨u⁻¹ * h⁻¹ * u, ‹H.Normal›.conj_mem' h⁻¹ (H.inv_mem hh) u, u⁻¹, U.inv_mem hu,
          by group⟩ }
  have hle : U ⊔ H ≤ P := sup_le
    (fun u hu ↦ ⟨1, H.one_mem, u, hu, (one_mul u).symm⟩)
    (fun h hh ↦ ⟨h, hh, 1, U.one_mem, (mul_one h).symm⟩)
  exact hle hg

/-- Resolvent-transport step (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 940--947): if `x ∈ N_{(UH)/H}(S^H/S^{UH})` and `U ≤ G`, mapping `\rho_{(UH)/H}(x)`
along `S^H[(UH)/H] → S^{U ∩ H}[U/(U ∩ H)]` shows that `x` (viewed in `S^{U ∩ H}`) belongs to
`N_{U/(U ∩ H)}(S^{U ∩ H}/S^U)`. -/
private theorem resolvent_transport_mem_normalBasisSet {G R S : Type*} [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (H : Subgroup G) [H.Normal] (U : Subgroup G)
    {x : FixedPoints.subalgebra R S H}
    (hx : x ∈ normalBasisSet ((U ⊔ H).map (QuotientGroup.mk' H))
      (FixedPoints.subalgebra R (FixedPoints.subalgebra R S H)
        ((U ⊔ H).map (QuotientGroup.mk' H)))
      (FixedPoints.subalgebra R S H)) :
    have : (H.subgroupOf U).Normal := Subgroup.Normal.subgroupOf ‹H.Normal› U
    (⟨x.1, fun i ↦ x.2 ⟨(i : G), i.2⟩⟩ :
        FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U)) ∈
      normalBasisSet (U ⧸ H.subgroupOf U) (FixedPoints.subalgebra R S U)
        (FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U)) := by
  dsimp only
  have : (H.subgroupOf U).Normal := Subgroup.Normal.subgroupOf ‹H.Normal› U
  have hSH_tor : TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ H) R (FixedPoints.subalgebra R S H) :=
    Algebra.isFiniteEtaleTorsor_quotient_fixedPoints H
  let Q_J : Subgroup (G ⧸ H) := (U ⊔ H).map (QuotientGroup.mk' H)
  let _ : Fintype Q_J := Fintype.ofFinite Q_J
  let _ : Fintype (U ⧸ H.subgroupOf U) := Fintype.ofFinite (U ⧸ H.subgroupOf U)
  have hQJ_tor : TauCeti.Algebra.IsFiniteEtaleTorsor Q_J
      (FixedPoints.subalgebra R (FixedPoints.subalgebra R S H) Q_J)
      (FixedPoints.subalgebra R S H) :=
    Algebra.isFiniteEtaleTorsor_fixedPoints Q_J
  have hρ_QJ : IsUnit (Algebra.resolvent Q_J (FixedPoints.subalgebra R S H) x) :=
    (mem_normalBasisSet_iff_isUnit_resolvent
      (R := FixedPoints.subalgebra R (FixedPoints.subalgebra R S H) Q_J) x).mp hx
  have hU_tor : TauCeti.Algebra.IsFiniteEtaleTorsor U (FixedPoints.subalgebra R S U) S :=
    Algebra.isFiniteEtaleTorsor_fixedPoints U
  have hUI_tor : TauCeti.Algebra.IsFiniteEtaleTorsor (U ⧸ H.subgroupOf U)
      (FixedPoints.subalgebra R S U)
      (FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U)) :=
    Algebra.isFiniteEtaleTorsor_quotient_fixedPoints (H.subgroupOf U)
  let π : U →* G ⧸ H := (QuotientGroup.mk' H).comp U.subtype
  have hker : π.ker = H.subgroupOf U := by ext u; simp [π, Subgroup.mem_subgroupOf]
  have hrange : π.range = Q_J := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    change Subgroup.map (QuotientGroup.mk' H) U = Subgroup.map (QuotientGroup.mk' H) (U ⊔ H)
    have hmapH : Subgroup.map (QuotientGroup.mk' H) H = ⊥ := by ext q; simp
    rw [Subgroup.map_sup, hmapH, sup_bot_eq]
  let ψ : U ⧸ H.subgroupOf U ≃* Q_J :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange π).trans (MulEquiv.subgroupCongr hrange))
  let ιHI : FixedPoints.subalgebra R S H →+*
      FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U) :=
    { toFun := fun z ↦ ⟨z.1, fun i ↦ z.2 ⟨(i : G), i.2⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hι_smul (w : U ⧸ H.subgroupOf U) (z : FixedPoints.subalgebra R S H) :
      ιHI (ψ w • z) = w • ιHI z := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w; exact Subtype.ext rfl
  let Φ : MonoidAlgebra (FixedPoints.subalgebra R S H) Q_J →+*
      MonoidAlgebra (FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U))
        (U ⧸ H.subgroupOf U) :=
    (MonoidAlgebra.mapDomainRingHom _ ψ.symm.toMonoidHom).comp (MonoidAlgebra.mapRingHom Q_J ιHI)
  have hΦ_res :
      Φ (Algebra.resolvent Q_J (FixedPoints.subalgebra R S H) x) =
        Algebra.resolvent (U ⧸ H.subgroupOf U)
          (FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U)) (ιHI x) := by
    rw [Algebra.resolvent_def, Algebra.resolvent_def, map_sum,
      ← Fintype.sum_equiv ψ.toEquiv
        (fun w : U ⧸ H.subgroupOf U ↦ Φ (MonoidAlgebra.single (ψ w)⁻¹ (ψ w • x)))
        (fun q : Q_J ↦ Φ (MonoidAlgebra.single q⁻¹ (q • x))) fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Φ, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, hι_smul]
  exact (mem_normalBasisSet_iff_isUnit_resolvent (R := FixedPoints.subalgebra R S U)
    (ιHI x)).mpr (hΦ_res ▸ hρ_QJ.map Φ)

/-- Coset-trace calculation (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 957--963): if `\mathrm{Tr}_{U ∩ H}(y_U) = \mathrm{Tr}_{UH}(s)^{-1} \mathrm{Tr}_U(s) x`,
summing along common left-coset representatives of `U ∩ H` in `H` and of `U` in `UH` yields
`\mathrm{Tr}_H(y_U) = x`. -/
private theorem coset_trace_eq_of_subgroupTrace_inf {G R S : Type*} [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (U H : Subgroup G) [H.Normal] (s yU : S) (x : FixedPoints.subalgebra R S H)
    (uJ : (FixedPoints.subalgebra R S (U ⊔ H : Subgroup G))ˣ)
    (huJ : (uJ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) = subgroupTrace R S (U ⊔ H) s)
    (hyU : (subgroupTrace (FixedPoints.subalgebra R S U) S (H.subgroupOf U) yU : S) =
      ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
        (subgroupTrace R S U s : S) * x.1) :
    subgroupTrace R S H yU = x := by
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (U ⊔ H : Subgroup G) := Fintype.ofFinite _
  let _ : Fintype (H.subgroupOf U) := Fintype.ofFinite _
  let I_H : Subgroup H := U.subgroupOf H
  let U_J : Subgroup (U ⊔ H : Subgroup G) := U.subgroupOf (U ⊔ H)
  let _ : Fintype I_H := Fintype.ofFinite I_H
  let _ : Fintype U_J := Fintype.ofFinite U_J
  let _ : Fintype (H ⧸ I_H) := Fintype.ofFinite _
  let _ : Fintype ((U ⊔ H : Subgroup G) ⧸ U_J) := Fintype.ofFinite _
  apply Subtype.ext
  rw [coe_subgroupTrace]
  simp_rw [← Subgroup.smul_def (S := H)]
  rw [sum_smul_eq_sum_quotient (G := H) (M := S) I_H yU]
  have hIH_sum : ∑ i : I_H, ((i : H) : G) • yU =
      ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
        (subgroupTrace R S U s : S) * x.1 := by
    let eIH : I_H ≃ H.subgroupOf U :=
      { toFun := fun i ↦ ⟨⟨i.1.1, i.2⟩, i.1.2⟩, invFun := fun k ↦ ⟨⟨k.1.1, k.2⟩, k.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv eIH (fun i : I_H ↦ ((i : H) : G) • yU)
      (fun k : H.subgroupOf U ↦ (k : U) • yU) fun _ ↦ rfl,
      ← coe_subgroupTrace (FixedPoints.subalgebra R S U) S (H.subgroupOf U) yU]
    exact hyU
  let α : H ⧸ I_H → (U ⊔ H : Subgroup G) ⧸ U_J := fun q ↦
    Quotient.liftOn' q
      (fun h : H ↦ QuotientGroup.mk (s := U_J) ⟨h.1, (le_sup_right : H ≤ U ⊔ H) h.2⟩)
      fun a b hrel ↦ by
        have hmem : ((a⁻¹ * b : H) : G) ∈ U :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
        exact (QuotientGroup.eq (s := U_J)).mpr (Subgroup.mem_subgroupOf.mpr hmem)
  have hα_bij : Function.Bijective α := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun q' ↦ ?_⟩
    · obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change QuotientGroup.mk (s := U_J) ⟨h₁.1, _⟩ = QuotientGroup.mk (s := U_J) ⟨h₂.1, _⟩ at hq
      exact QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <|
        Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq (s := U_J)).mp hq)
    · obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective q'
      obtain ⟨h, hh, u, hu, hju⟩ := exists_mul_of_mem_sup_normal U H j.2
      exact ⟨QuotientGroup.mk ⟨h, hh⟩, (QuotientGroup.eq (s := U_J)).mpr <|
        Subgroup.mem_subgroupOf.mpr
          (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, hju, inv_mul_cancel_left, hu])⟩
  let eCoset : H ⧸ I_H ≃ (U ⊔ H : Subgroup G) ⧸ U_J := Equiv.ofBijective α hα_bij
  have hcoset_sum :
      ∑ q : H ⧸ I_H, ((q.out : H) : G) • (subgroupTrace R S U s : S) =
        (subgroupTrace R S (U ⊔ H) s : S) := by
    have hJ_sum : (subgroupTrace R S (U ⊔ H) s : S) =
        ∑ q' : (U ⊔ H : Subgroup G) ⧸ U_J,
          ((q'.out : (U ⊔ H : Subgroup G)) : G) • (subgroupTrace R S U s : S) := by
      rw [coe_subgroupTrace]
      simp_rw [← Subgroup.smul_def (S := (U ⊔ H : Subgroup G))]
      rw [sum_smul_eq_sum_quotient (G := (U ⊔ H : Subgroup G)) (M := S) U_J s]
      refine Finset.sum_congr rfl fun q' _ ↦
        congrArg (fun z : S ↦ (q'.out : (U ⊔ H : Subgroup G)) • z) ?_
      rw [coe_subgroupTrace]
      let eUJ : U_J ≃ U :=
        { toFun := fun k ↦ ⟨k.1.1, k.2⟩
          invFun := fun u ↦ ⟨⟨u.1, (le_sup_left : U ≤ U ⊔ H) u.2⟩, u.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv eUJ (fun k : U_J ↦ ((k : (U ⊔ H : Subgroup G)) : G) • s)
        (fun u : U ↦ (u : G) • s) fun _ ↦ rfl
    rw [hJ_sum]
    refine Fintype.sum_equiv eCoset
      (fun q : H ⧸ I_H ↦ ((q.out : H) : G) • (subgroupTrace R S U s : S))
      (fun q' : (U ⊔ H : Subgroup G) ⧸ U_J ↦
        ((q'.out : (U ⊔ H : Subgroup G)) : G) • (subgroupTrace R S U s : S)) fun q ↦ ?_
    have hmk_eq : QuotientGroup.mk (s := U_J) ((eCoset q).out) =
        QuotientGroup.mk (s := U_J) ⟨(q.out : G), (le_sup_right : H ≤ U ⊔ H) q.out.2⟩ := by
      rw [QuotientGroup.out_eq']
      change α q = _
      nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
    have hu_mem : (((eCoset q).out : (U ⊔ H : Subgroup G)) : G)⁻¹ * (q.out : G) ∈ U :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq (s := U_J)).mp hmk_eq)
    let u₀ : U := ⟨(((eCoset q).out : (U ⊔ H : Subgroup G)) : G)⁻¹ * (q.out : G), hu_mem⟩
    have hmul_u₀ : ((q.out : H) : G) =
        (((eCoset q).out : (U ⊔ H : Subgroup G)) : G) * (u₀ : G) := by simp [u₀]
    have hu₀_fix : (u₀ : G) • (subgroupTrace R S U s : S) = (subgroupTrace R S U s : S) :=
      (subgroupTrace R S U s).2 u₀
    rw [hmul_u₀, mul_smul, hu₀_fix]
  have hterm (q : H ⧸ I_H) :
      ((q.out : H) : G) •
        (((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
          (subgroupTrace R S U s : S) * x.1) =
        x.1 * ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
          (((q.out : H) : G) • (subgroupTrace R S U s : S)) := by
    have hx_fix : ((q.out : H) : G) • x.1 = x.1 := x.2 q.out
    have huJ_fix : ((q.out : H) : G) •
        ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) =
        ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) :=
      (↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)).2
        ⟨(q.out : G), (le_sup_right : H ≤ U ⊔ H) q.out.2⟩
    rw [smul_mul', smul_mul', hx_fix, huJ_fix]; ring
  simp_rw [Subgroup.smul_def, hIH_sum, hterm, ← Finset.mul_sum, hcoset_sum]
  have huJ_val : (subgroupTrace R S (U ⊔ H) s : S) =
      ((uJ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) := congrArg Subtype.val huJ.symm
  have hinv_mul : ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
      ((uJ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) = 1 :=
    congrArg Subtype.val (Units.inv_mul uJ)
  rw [huJ_val, mul_assoc, hinv_mul, mul_one]

/-- Canonical `R`-algebra isomorphism `(S^H)^{J/H} ≃ₐ[R] S^J` for `H ⊴ G`, `U ≤ G`, and
`J = U ⊔ H` (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, line 989). -/
def fixedPointsQuotientSupAlgEquiv (R S : Type*) {G : Type*} [Group G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) [H.Normal]
    (U : Subgroup G) :
    FixedPoints.subalgebra R (FixedPoints.subalgebra R S H)
        ((U ⊔ H : Subgroup G).map (QuotientGroup.mk' H)) ≃ₐ[R]
      FixedPoints.subalgebra R S (U ⊔ H : Subgroup G) where
  toFun a := ⟨a.1.1, fun j ↦ congrArg Subtype.val
    (a.2 ⟨QuotientGroup.mk j.1, ⟨j.1, j.2, rfl⟩⟩)⟩
  invFun a := ⟨⟨a.1, fun h ↦ a.2 ⟨h.1, (le_sup_right : H ≤ U ⊔ H) h.2⟩⟩, fun q ↦ Subtype.ext <| by
    obtain ⟨j, hj, hqj⟩ := q.2
    change ((q : G ⧸ H) • (⟨a.1, _⟩ : FixedPoints.subalgebra R S H)).1 = a.1
    rw [← hqj]; exact a.2 ⟨j, hj⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' _ := Subtype.ext rfl

@[simp]
theorem coe_fixedPointsQuotientSupAlgEquiv (R S : Type*) {G : Type*} [Group G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)
    [H.Normal] (U : Subgroup G)
    (a : FixedPoints.subalgebra R (FixedPoints.subalgebra R S H)
      ((U ⊔ H : Subgroup G).map (QuotientGroup.mk' H))) :
    ((fixedPointsQuotientSupAlgEquiv R S H U a :
        FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) =
      ((a : FixedPoints.subalgebra R S H) : S) := by rfl

@[simp]
theorem coe_fixedPointsQuotientSupAlgEquiv_symm (R S : Type*) {G : Type*} [Group G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)
    [H.Normal] (U : Subgroup G) (a : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) :
    ((((fixedPointsQuotientSupAlgEquiv R S H U).symm a :
        FixedPoints.subalgebra R (FixedPoints.subalgebra R S H)
          ((U ⊔ H : Subgroup G).map (QuotientGroup.mk' H))) : FixedPoints.subalgebra R S H) : S) =
      (a : S) := by rfl

/-- Lemma: Suppose `\mathcal{CN}_G(S/R) ≠ ∅`. Let
`H ⊴ G`, `U ≤ G`, and `J = U ⊔ H`. Then every `x ∈ \mathcal{N}_{J/H}(S^H/S^J)` admits a lift
`y ∈ \mathcal{N}_U(S/S^U)` with `\mathrm{Tr}_H(y) = x`. -/
theorem exists_lift_mem_normalBasisSet_of_nonempty_completelyNormal
    (K : Type*) {G R S : Type*} [Field K] [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra R S] [FiniteDimensional K R]
    [MulSemiringAction G S] [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (hcn : (completelyNormalBasisSet G R S).Nonempty)
    (H : Subgroup G) [H.Normal] (U : Subgroup G)
    {x : FixedPoints.subalgebra R S H}
    (hx : x ∈ normalBasisSet ((U ⊔ H).map (QuotientGroup.mk' H))
      (FixedPoints.subalgebra R (FixedPoints.subalgebra R S H)
        ((U ⊔ H).map (QuotientGroup.mk' H)))
      (FixedPoints.subalgebra R S H)) :
    ∃ y ∈ normalBasisSet U (FixedPoints.subalgebra R S U) S, subgroupTrace R S H y = x := by
  let _ : Algebra K S := Algebra.compHom S (algebraMap K R)
  let _ : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  have : (H.subgroupOf U).Normal := Subgroup.Normal.subgroupOf ‹H.Normal› U
  have : FiniteDimensional K (FixedPoints.subalgebra R S U) :=
    finiteDimensional_fixedPoints_subalgebra K R S U
  have : TauCeti.Algebra.IsFiniteEtaleTorsor U (FixedPoints.subalgebra R S U) S :=
    Algebra.isFiniteEtaleTorsor_fixedPoints U
  have hx_SI := resolvent_transport_mem_normalBasisSet H U hx
  obtain ⟨s, hs⟩ := hcn
  rw [mem_completelyNormalBasisSet_iff] at hs
  obtain ⟨uU, huU⟩ :=
    isUnit_subgroupTrace_of_mem_normalBasisSet K U (mem_normalBasisSet_iff.mpr (hs U))
  obtain ⟨uJ, huJ⟩ :=
    isUnit_subgroupTrace_of_mem_normalBasisSet K (U ⊔ H) (mem_normalBasisSet_iff.mpr (hs (U ⊔ H)))
  let ιJU : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G) →+* FixedPoints.subalgebra R S U :=
    { toFun := fun z ↦ ⟨z.1, fun u ↦ z.2 ⟨u.1, (le_sup_left : U ≤ U ⊔ H) u.2⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let cUnit : (FixedPoints.subalgebra R S U)ˣ := (Units.map ιJU.toMonoidHom uJ)⁻¹ * uU
  let xI : FixedPoints.subalgebra (FixedPoints.subalgebra R S U) S (H.subgroupOf U) :=
    ⟨x.1, fun i ↦ x.2 ⟨(i : G), i.2⟩⟩
  have hcx_img : (cUnit : FixedPoints.subalgebra R S U) • xI ∈
      subgroupTrace (FixedPoints.subalgebra R S U) S (H.subgroupOf U) ''
        normalBasisSet U (FixedPoints.subalgebra R S U) S := by
    rw [image_subgroupTrace_normalBasisSet K (G := U) (R := FixedPoints.subalgebra R S U)
      (S := S) (H.subgroupOf U)]
    exact mem_normalBasisSet_units_smul cUnit hx_SI
  obtain ⟨yU, hyU_nb, hyU_tr⟩ := hcx_img
  have hyU_val :
      (subgroupTrace (FixedPoints.subalgebra R S U) S (H.subgroupOf U) yU : S) =
        ((↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G)) : S) *
          (subgroupTrace R S U s : S) * x.1 := by
    have h1 : (subgroupTrace (FixedPoints.subalgebra R S U) S (H.subgroupOf U) yU : S) =
        (cUnit : FixedPoints.subalgebra R S U).1 * x.1 := congrArg Subtype.val hyU_tr
    rw [h1]
    change (ιJU (↑uJ⁻¹ : FixedPoints.subalgebra R S (U ⊔ H : Subgroup G))).1 *
      (uU : FixedPoints.subalgebra R S U).1 * x.1 = _
    rw [huU]; rfl
  exact ⟨yU, hyU_nb, coset_trace_eq_of_subgroupTrace_inf U H s yU x uJ huJ hyU_val⟩

/-- Theorem: Over an infinite field `K`, for any finite
`G`-Galois extension `S/R` with `R` finite-dimensional over `K` and any normal subgroup `H ⊴ G`,
`subgroupTrace R S H '' completelyNormalBasisSet G R S =
completelyNormalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H)`. -/
theorem image_subgroupTrace_completelyNormalBasisSet_eq (K : Type*) {G R S : Type*} [Field K]
    [Infinite K] [Group G] [Finite G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S]
    [SMulCommClass G R S] [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (H : Subgroup G) [H.Normal] :
    subgroupTrace R S H '' completelyNormalBasisSet G R S =
      completelyNormalBasisSet (G ⧸ H) R (FixedPoints.subalgebra R S H) := by
  have : FiniteDimensional K S := finiteDimensional_of_isFiniteEtaleTorsor K G R S
  refine Subset.antisymm (image_subgroupTrace_completelyNormalBasisSet_subset K H) fun x hx ↦ ?_
  obtain ⟨y₀, hy₀⟩ := subgroupTrace_surjective K H x
  let Tx : AffineSubspace K S :=
    AffineSubspace.mk' y₀ (LinearMap.ker (subgroupTraceLinearMap K R S H))
  have hmem_Tx (y : S) : y ∈ Tx ↔ subgroupTrace R S H y = x := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero,
      subgroupTraceLinearMap_apply, subgroupTraceLinearMap_apply, hy₀]
  have : Nonempty Tx := ⟨⟨y₀, AffineSubspace.self_mem_mk' y₀ _⟩⟩
  let O : Subgroup G → Set Tx :=
    fun U ↦ ((↑) : Tx → S) ⁻¹' normalBasisSet U (FixedPoints.subalgebra R S U) S
  have hO_open (U : Subgroup G) :
      @IsOpen Tx (affineSpaceZariskiTopology K Tx.direction Tx) (O U) := by
    rw [isOpen_affineSubspace_zariski_iff Tx]
    have : FiniteDimensional K (FixedPoints.subalgebra R S U) :=
      finiteDimensional_fixedPoints_subalgebra K R S U
    have : TauCeti.Algebra.IsFiniteEtaleTorsor U (FixedPoints.subalgebra R S U) S :=
      Algebra.isFiniteEtaleTorsor_fixedPoints U
    exact ⟨normalBasisSet U (FixedPoints.subalgebra R S U) S,
      normalBasisSet_isOpen_zariski K U (FixedPoints.subalgebra R S U) S, rfl⟩
  have hcn : (completelyNormalBasisSet G R S).Nonempty :=
    (completelyNormalBasisSet_nonempty_and_isOpen_zariski K G R S).1
  have hO_ne (U : Subgroup G) : (O U).Nonempty := by
    obtain ⟨yU, hyU_nb, hyU_tr⟩ := exists_lift_mem_normalBasisSet_of_nonempty_completelyNormal
      K hcn H U (mem_normalBasisSet_iff.mpr
        (mem_completelyNormalBasisSet_iff.mp hx ((U ⊔ H).map (QuotientGroup.mk' H))))
    exact ⟨⟨yU, (hmem_Tx yU).mpr hyU_tr⟩, hyU_nb⟩
  obtain ⟨y, hy⟩ := nonempty_iInter_zariskiOpen_of_finite (K := K) (V := Tx.direction) hO_open hO_ne
  exact ⟨(y : S), fun U ↦ Set.mem_iInter.mp hy U, (hmem_Tx (y : S)).mp y.2⟩

end CompletelyNormalTraceLift

end Papers.arxiv_2610_22247
