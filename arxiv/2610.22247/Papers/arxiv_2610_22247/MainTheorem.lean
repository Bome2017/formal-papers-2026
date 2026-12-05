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

public import PaperLib.FieldTheory.Finite.CompletelyNormalBasis
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Galois.Profinite
public import Papers.arxiv_2610_22247.ProfiniteGaloisRing

import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Trace.Basic

/-!
# The Infinite Completely Normal Basis Theorem for Galois Field Extensions

This module formalizes the field-level theorems from Section 1 (`\label{sec:introduction}`,
lines 97--270) and the proof of the main theorem at the end of Section 4
(`\subsubsection*{Proof of Theorem~\ref{thm:main-field}}`, lines 1192--1244) of Patrik Lundström's
paper *"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20).

## Main declarations

* `Papers.arxiv_2610_22247.exists_normalBasis_field`,
  `Papers.arxiv_2610_22247.normalBasisGenerator_iff_equivariant_fun_equiv`:
  the classical normal basis theorem for finite Galois field extensions (Section 1 prose,
  `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 104--115) and Lenstra's
  finite-group function-module characterization (lines 158--175).
* `Papers.arxiv_2610_22247.isCompletelyNormalBasisGenerator_iff_intermediateField`,
  `Papers.arxiv_2610_22247.isCompletelyNormalBasisGenerator_iff_subgroup_fun_bijective`,
  `Papers.arxiv_2610_22247.isCompletelyNormalBasisGenerator_iff_subgroup_fixedField_fun_bijective`
  and `Papers.arxiv_2610_22247.exists_completelyNormalBasis_field`:
  equivalence between subgroup-form and intermediate-field-form complete normality, the finite
  subgroup-evaluation characterizations
  (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 205--213), and the
  completely normal basis theorem for arbitrary finite Galois field extensions
  (`\label{thm:CNBT}`, Faith for infinite `K`, Blessenohl--Johnsen for finite `K`).
* `Papers.arxiv_2610_22247.isProfiniteGaloisExtension_of_isGalois`:
  every Galois field extension `L / K` is a profinite `Gal(L/K)`-Galois extension under the Krull
  topology (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, line 1196).
* `Papers.arxiv_2610_22247.exists_traceCoherent_completelyNormal_field`,
  `Papers.arxiv_2610_22247.inducedFixedFieldContinuousMap`,
  `Papers.arxiv_2610_22247.inducedFixedFieldContinuousMap_comp_equiv`,
  `Papers.arxiv_2610_22247.inducedFixedFieldContinuousMap_smul_extend`,
  `Papers.arxiv_2610_22247.infinite_completely_normal_basis`,
  `Papers.arxiv_2610_22247.infinite_completely_normal_basis_fixedField`,
  `Papers.arxiv_2610_22247.infinite_completely_normal_basis_locallyConstant`:
  the infinite completely normal basis theorem, proved by combining the
  divisibility inverse-limit over Frobenius subfields `L_n = {a ∈ L | a^{q^n} = a}` when `K` is
  finite (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1202--1228) with the
  cardinal-bounded profinite extension theorem when `K` is infinite
  (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1230--1244).
* `Papers.arxiv_2610_22247.infinite_normal_basis`,
  `Papers.arxiv_2610_22247.infinite_normal_basis_locallyConstant`:
  Lenstra's infinite normal basis theorem.

## Source correspondence

Specification file (`arXiv:2610.22247v2`, 2026-11-20):
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`:

* Section 1 prose (lines 104--115, 158--175): `exists_normalBasis_field`,
  `normalBasisGenerator_iff_equivariant_fun_equiv`.
* `\label{thm:CNBT}` (lines 133--143, 205--213):
  `isCompletelyNormalBasisGenerator_iff_intermediateField`,
  `isCompletelyNormalBasisGenerator_iff_subgroup_fun_bijective`,
  `isCompletelyNormalBasisGenerator_iff_subgroup_fixedField_fun_bijective`,
  `exists_completelyNormalBasis_field`.
* `\label{thm:Lenstra}` (lines 187--192): `infinite_normal_basis`,
  `infinite_normal_basis_locallyConstant`.
* `\label{thm:main-field}` (lines 214--225, 230--239, 1192--1244):
  `isProfiniteGaloisExtension_of_isGalois`,
  `exists_traceCoherent_completelyNormal_field`,
  `inducedFixedFieldContinuousMap`,
  `inducedFixedFieldContinuousMap_comp_equiv`,
  `inducedFixedFieldContinuousMap_smul_extend`,
  `infinite_completely_normal_basis`,
  `infinite_completely_normal_basis_fixedField`,
  `infinite_completely_normal_basis_locallyConstant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Cardinal Papers.arxiv_2610_22247 TensorProduct

/-! ### 1. Finite Normal Basis Theorem and Lenstra's Finite Reformulation (Section 1 Prose) -/

section FiniteNormalBasis

/-- Left-translation action `(σf)(τ) = f(σ⁻¹ τ)` on the finite-group function space `G → R`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 159--163). -/
def leftTranslateFun {G R : Type*} [Group G] (σ : G) (f : G → R) : G → R :=
  fun τ ↦ f (σ⁻¹ * τ)

@[simp]
theorem leftTranslateFun_apply {G R : Type*} [Group G] (σ : G) (f : G → R) (τ : G) :
    leftTranslateFun σ f τ = f (σ⁻¹ * τ) := by
  rfl

/-- Normal basis theorem (Section 1 prose,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 104--115): Every finite Galois
field extension `L / K` admits a normal basis generator `x : L`, i.e. `(σ x)_{σ ∈ Gal(L/K)}` is
a `K`-basis of `L`. -/
theorem exists_normalBasis_field (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    ∃ x : L, Algebra.IsNormalBasisGenerator Gal(L/K) K L x := by
  let b : Module.Basis Gal(L/K) K L := IsGalois.normalBasis K L
  refine ⟨b 1, (Algebra.isNormalBasisGenerator_iff Gal(L/K) K L (b 1)).mpr ?_⟩
  have hfun : (fun σ : Gal(L/K) ↦ σ • b 1) = ⇑b := by
    ext σ
    exact (IsGalois.normalBasis_apply σ).symm
  rw [hfun]
  exact ⟨b.linearIndependent, b.span_eq⟩

/-- Lenstra's finite-group function-module characterization of normal basis generators (Section 1
prose, `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 158--175): in a finite
Galois field extension `L / K` (more generally, any finite group `G` acting `R`-linearly on `S`),
an element `x : S` is a `G`-normal basis generator if and only if
`Algebra.groupFunEval G R S x : (G → R) →ₗ[R] S` (`f ↦ ∑ σ : G, f σ • (σ • x)`) is bijective,
and conversely any `G`-equivariant `R`-linear isomorphism `φ : (G → R) ≃ₗ[R] S` has generator
`x = φ (Pi.single 1 1)`. -/
theorem normalBasisGenerator_iff_equivariant_fun_equiv (G R S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] :
    (∀ x : S,
      (∀ (σ : G) (f : G → R),
        Algebra.groupFunEval G R S x (leftTranslateFun σ f) =
          σ • Algebra.groupFunEval G R S x f) ∧
      (Algebra.IsNormalBasisGenerator G R S x ↔
        Function.Bijective (Algebra.groupFunEval G R S x))) ∧
    (∀ φ : (G → R) ≃ₗ[R] S,
      (∀ (σ : G) (f : G → R), φ (leftTranslateFun σ f) = σ • φ f) →
        Algebra.IsNormalBasisGenerator G R S (φ (Pi.single 1 1)) ∧
          φ.toLinearMap = Algebra.groupFunEval G R S (φ (Pi.single 1 1))) := by
  refine ⟨fun x ↦ ⟨fun σ f ↦ ?_, Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval G R S x⟩,
    fun φ hφ ↦ ?_⟩
  · rw [Algebra.groupFunEval_apply, Algebra.groupFunEval_apply, Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft σ⁻¹)
      (fun τ : G ↦ f (σ⁻¹ * τ) • (τ • x))
      (fun u : G ↦ σ • (f u • (u • x))) fun τ ↦ ?_).trans rfl
    change f (σ⁻¹ * τ) • (τ • x) = σ • (f (σ⁻¹ * τ) • ((σ⁻¹ * τ) • x))
    rw [smul_comm σ (f (σ⁻¹ * τ)), ← mul_smul, mul_inv_cancel_left]
  · set x := φ (Pi.single 1 1)
    have hsingle : ∀ σ : G, leftTranslateFun σ (Pi.single (1 : G) (1 : R)) = Pi.single σ 1 := by
      intro σ
      ext τ
      rw [leftTranslateFun_apply]
      by_cases h : τ = σ
      · subst h; simp
      · have hne : σ⁻¹ * τ ≠ 1 := fun h1 ↦ h (eq_of_inv_mul_eq_one h1).symm
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
    have heq : φ.toLinearMap = Algebra.groupFunEval G R S x := by
      refine LinearMap.ext fun f ↦ ?_
      have hf : f = ∑ σ : G, f σ • Pi.single σ (1 : R) := by
        ext τ
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf]
      rw [map_sum, Algebra.groupFunEval_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [LinearMap.map_smul, LinearEquiv.coe_coe, ← hsingle σ, hφ σ]
    exact ⟨(Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval G R S x).mpr
      (heq ▸ φ.bijective), heq⟩

end FiniteNormalBasis

/-! ### 2. Finite Completely Normal Basis Theorem (`thm:CNBT`) -/

section FiniteCompletelyNormalBasis

/-- Canonical `K`-algebra isomorphism between `FixedPoints.subalgebra K L H` and
`IntermediateField.fixedField H`. -/
def fixedPointsSubalgebraEquivFixedField (K L : Type*) [Field K] [Field L] [Algebra K L]
    (H : Subgroup Gal(L/K)) :
    FixedPoints.subalgebra K L H ≃ₐ[K] IntermediateField.fixedField H where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_fixedPointsSubalgebraEquivFixedField (K L : Type*) [Field K] [Field L] [Algebra K L]
    (H : Subgroup Gal(L/K)) (a : FixedPoints.subalgebra K L H) :
    (fixedPointsSubalgebraEquivFixedField K L H a : L) = (a : L) := by
  rfl

/-- For a finite Galois field extension `L / K`, an element `x : L` belongs to
`completelyNormalBasisSet Gal(L/K) K L` (normal over `FixedPoints.subalgebra K L H` for every
`H ≤ Gal(L/K)`) if and only if `x` is a `Gal(L/M)`-normal basis generator of `L / M` for every
intermediate field `M : IntermediateField K L`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 133--143 and 205--213). -/
theorem isCompletelyNormalBasisGenerator_iff_intermediateField (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (x : L) :
    IsCompletelyNormalBasisGenerator Gal(L/K) K L x ↔
      ∀ M : IntermediateField K L, Algebra.IsNormalBasisGenerator Gal(L/M) M L x := by
  rw [isCompletelyNormalBasisGenerator_iff]
  constructor
  · intro hx M
    let H : Subgroup Gal(L/K) := M.fixingSubgroup
    have hM : IntermediateField.fixedField H = M := IsGalois.fixedField_fixingSubgroup M
    let eG : H ≃* Gal(L/M) := M.fixingSubgroupEquiv
    let eR : FixedPoints.subalgebra K L H ≃+* M :=
      { toFun := fun a ↦ ⟨a.1, by
          have : a.1 ∈ IntermediateField.fixedField H := a.2
          rwa [hM] at this⟩
        invFun := fun b ↦ ⟨b.1, by
          change b.1 ∈ IntermediateField.fixedField H
          rw [hM]; exact b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact (isNormalBasisGenerator_congr_equiv eG eR (RingEquiv.refl L)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x).mp (hx H)
  · intro hx H
    let M : IntermediateField K L := IntermediateField.fixedField H
    let eG : Gal(L/M) ≃* H := (IntermediateField.subgroupEquivAlgEquiv H).symm
    let eR : M ≃+* FixedPoints.subalgebra K L H :=
      (fixedPointsSubalgebraEquivFixedField K L H).symm.toRingEquiv
    exact (isNormalBasisGenerator_congr_equiv eG eR (RingEquiv.refl L)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x).mp (hx M)

/-- Finite subgroup-evaluation characterization of completely normal basis generators
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 205--213): `x : L` is a
completely normal basis generator for `L / K` if and only if for every subgroup `H ≤ Gal(L/K)`
the map `φ^H = Algebra.groupFunEval H (FixedPoints.subalgebra K L H) L x`
(`f ↦ ∑ σ : H, f σ • (σ • x)`) is bijective. -/
theorem isCompletelyNormalBasisGenerator_iff_subgroup_fun_bijective (K L : Type*) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) :
    IsCompletelyNormalBasisGenerator Gal(L/K) K L x ↔
      ∀ (H : Subgroup Gal(L/K)) [Fintype H],
        Function.Bijective (Algebra.groupFunEval H (FixedPoints.subalgebra K L H) L x) := by
  rw [isCompletelyNormalBasisGenerator_iff]
  refine ⟨fun hx H _ ↦
    (Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval H _ L x).mp (hx H), fun hx H ↦ ?_⟩
  let _ : Fintype H := Fintype.ofFinite H
  exact (Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval H _ L x).mpr (hx H)

/-- Fixed-field subgroup-evaluation characterization of completely normal basis generators
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 205--213): `x : L` is a
completely normal basis generator for `L / K` if and only if for every subgroup `H ≤ Gal(L/K)`
the map `φ^H = Algebra.groupFunEval H (IntermediateField.fixedField H) L x`
(`f ↦ ∑ σ : H, f σ • (σ • x)`) is bijective. -/
theorem isCompletelyNormalBasisGenerator_iff_subgroup_fixedField_fun_bijective (K L : Type*)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) :
    IsCompletelyNormalBasisGenerator Gal(L/K) K L x ↔
      ∀ (H : Subgroup Gal(L/K)) [Fintype H],
        Function.Bijective (Algebra.groupFunEval H (IntermediateField.fixedField H) L x) := by
  rw [isCompletelyNormalBasisGenerator_iff_subgroup_fun_bijective]
  refine forall₂_congr fun H _ ↦ ?_
  let e := fixedPointsSubalgebraEquivFixedField K L H
  let eFun : (H → FixedPoints.subalgebra K L H) ≃ (H → IntermediateField.fixedField H) :=
    Equiv.arrowCongr (Equiv.refl H) e.toEquiv
  have hcomp : Algebra.groupFunEval H (IntermediateField.fixedField H) L x ∘ eFun =
      Algebra.groupFunEval H (FixedPoints.subalgebra K L H) L x := by
    ext g
    simp only [Function.comp_apply, Algebra.groupFunEval_apply]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    change ((e (g h) : IntermediateField.fixedField H) : L) * (h • x) =
      ((g h : FixedPoints.subalgebra K L H) : L) * (h • x)
    rw [coe_fixedPointsSubalgebraEquivFixedField]
  rw [← hcomp]
  exact eFun.bijective.of_comp_iff _

/-- Bridge over finite fields between `FiniteField.IsCompletelyNormalElement K x` and
`IsCompletelyNormalBasisGenerator Gal(L/K) K L x`. -/
theorem isCompletelyNormalBasisGenerator_iff_isCompletelyNormalElement (K L : Type*) [Field K]
    [Fintype K] [Field L] [Finite L] [Algebra K L] (x : L) :
    IsCompletelyNormalBasisGenerator Gal(L/K) K L x ↔
      FiniteField.IsCompletelyNormalElement K x := by
  have _ : FiniteDimensional K L := Module.Finite.of_finite
  rw [isCompletelyNormalBasisGenerator_iff_intermediateField,
    FiniteField.isCompletelyNormalElement_iff_galois]
  refine forall_congr' fun M ↦ ?_
  have _ : FiniteDimensional M L := Module.Finite.of_finite
  rw [Algebra.isNormalBasisGenerator_iff]
  refine ⟨fun h ↦ h.1, fun hli ↦ ⟨hli, ?_⟩⟩
  let b : Module.Basis Gal(L/M) M L :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank M L))
  have hb : (fun σ : Gal(L/M) ↦ σ • x) = ⇑b := by
    ext σ
    change σ x = b σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hb]
  exact b.span_eq

/-- Theorem (`\label{thm:CNBT}`, `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 133--143): Every finite Galois field extension `L / K` (over an arbitrary finite or
infinite base field `K`) admits an element `x : L` that is a normal basis generator for `L / M`
simultaneously for every intermediate field `M` with `K ≤ M ≤ L` (equivalently,
`IsCompletelyNormalBasisGenerator Gal(L/K) K L x`). -/
theorem exists_completelyNormalBasis_field (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    ∃ x : L, IsCompletelyNormalBasisGenerator Gal(L/K) K L x ∧
      ∀ M : IntermediateField K L, Algebra.IsNormalBasisGenerator Gal(L/M) M L x := by
  rcases finite_or_infinite K with hfin | hinf
  · let _ : Fintype K := Fintype.ofFinite K
    have _ : Finite L := Module.finite_of_finite K
    obtain ⟨x, hx⟩ := FiniteField.exists_isCompletelyNormalElement K L
    have hx' : IsCompletelyNormalBasisGenerator Gal(L/K) K L x :=
      (isCompletelyNormalBasisGenerator_iff_isCompletelyNormalElement K L x).mpr hx
    exact ⟨x, hx', (isCompletelyNormalBasisGenerator_iff_intermediateField K L x).mp hx'⟩
  · obtain ⟨x, hx⟩ := exists_completelyNormalBasisGenerator K Gal(L/K) K L
    exact ⟨x, hx, (isCompletelyNormalBasisGenerator_iff_intermediateField K L x).mp hx⟩

end FiniteCompletelyNormalBasis

/-! ### 3. Galois Field Extensions as Profinite Galois Ring Extensions -/

section ProfiniteGaloisField

/-- Every Galois field extension `L / K` is a profinite `Gal(L/K)`-Galois extension under the
Krull topology (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, line 1196). -/
instance isProfiniteGaloisExtension_of_isGalois (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    IsProfiniteGaloisExtension Gal(L/K) K L where
  faithfulSMul := inferInstance
  isOpen_stabilizer := stabilizer_isOpen_of_isIntegral
  isInvariant := ⟨fun x hx ↦ InfiniteGalois.mem_range_algebraMap_iff_fixed x |>.mpr hx⟩
  torsor_fixedPoints N := by
    let Nc : ClosedSubgroup Gal(L/K) :=
      { toSubgroup := N.toSubgroup
        isClosed' := N.isClosed }
    have _ : Nc.Normal := N.isNormal'
    let E : IntermediateField K L := IntermediateField.fixedField N.toSubgroup
    have hfix : E.fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
    have hopen_norm : IsOpen E.fixingSubgroup.carrier ∧ E.fixingSubgroup.Normal := by
      rw [hfix]
      exact ⟨N.isOpen, N.isNormal'⟩
    obtain ⟨hfd, hgal⟩ :=
      (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp hopen_norm
    let eG : Gal(L/K) ⧸ N.toSubgroup ≃* Gal(E/K) := InfiniteGalois.normalAutEquivQuotient Nc
    let eS : FixedPoints.subalgebra K L N.toSubgroup ≃ₐ[K] E :=
      fixedPointsSubalgebraEquivFixedField K L N.toSubgroup
    have heq : ∀ (q : Gal(L/K) ⧸ N.toSubgroup)
        (b : FixedPoints.subalgebra K L N.toSubgroup), eS (q • b) = eG q (eS b) := by
      intro q b
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
      apply Subtype.ext
      change ((QuotientGroup.mk σ : Gal(L/K) ⧸ N.toSubgroup) • b :
        FixedPoints.subalgebra K L N.toSubgroup).1 =
        (InfiniteGalois.normalAutEquivQuotient Nc (QuotientGroup.mk σ) (eS b) : L)
      rw [InfiniteGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply E σ]
      rfl
    refine TauCeti.Algebra.isFiniteEtaleTorsor_iff.mpr ⟨?_, ⟨fun b hb ↦ ?_⟩, fun q hq ↦ ?_⟩
    · exact ⟨fun {k₁ k₂} hk ↦ FaithfulSMul.algebraMap_injective K L
        (by simpa [Algebra.smul_def] using congrArg Subtype.val (hk 1))⟩
    · obtain ⟨k, hk⟩ := InfiniteGalois.mem_range_algebraMap_iff_fixed (b : L) |>.mpr fun σ ↦
        congrArg Subtype.val (hb (QuotientGroup.mk σ))
      exact ⟨k, Subtype.ext hk⟩
    · have hne : eG q ≠ 1 := fun h1 ↦ hq (eG.injective (h1.trans eG.map_one.symm))
      obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
      let b : FixedPoints.subalgebra K L N.toSubgroup := eS.symm y
      let d : FixedPoints.subalgebra K L N.toSubgroup := q • b - b
      have hd0 : eS d ≠ 0 := by
        rw [map_sub, heq q b, AlgEquiv.apply_symm_apply]
        exact sub_ne_zero.mpr hy
      let c : FixedPoints.subalgebra K L N.toSubgroup := eS.symm (eS d)⁻¹
      have hcd : c * d = 1 := by
        apply eS.injective
        rw [map_mul, map_one, AlgEquiv.apply_symm_apply, inv_mul_cancel₀ hd0]
      exact (Ideal.eq_top_iff_one _).mpr
        (hcd ▸ Ideal.mul_mem_left _ c (Ideal.subset_span ⟨b, rfl⟩))

end ProfiniteGaloisField

/-! ### 4. Proof of Theorem `\label{thm:main-field}` and Lenstra's Theorem (`thm:Lenstra`) -/

section MainProof

private theorem levelTrace_eq_subgroupTrace_galois {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] {M N : OpenNormalSubgroup Gal(L/K)} (hMN : M ≤ N)
    [Fintype (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))]
    (x : FixedPoints.subalgebra K L M.toSubgroup) :
    (levelTrace K L hMN x : L) =
      ∑ q : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup),
        ((q : Gal(L/K) ⧸ M.toSubgroup) • x : FixedPoints.subalgebra K L M.toSubgroup).1 :=
  coe_levelTrace K L hMN x

private theorem frobeniusPow_finite (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (n : ℕ+) :
    Finite (IntermediateField.frobeniusPow K L (n : ℕ)) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let q := Nat.card K
  have hq_ge2 : 2 ≤ q := by
    rw [show q = Fintype.card K from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  let P : Polynomial L := Polynomial.X ^ q ^ (n : ℕ) - Polynomial.X
  have hP0 : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hgt1 : 1 < q ^ (n : ℕ) := Nat.one_lt_pow n.ne_zero (by omega)
    have hd1 : (Polynomial.X ^ q ^ (n : ℕ) : Polynomial L).natDegree = q ^ (n : ℕ) :=
      Polynomial.natDegree_X_pow _
    have hdX : (Polynomial.X : Polynomial L).natDegree = 1 := Polynomial.natDegree_X
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hd1,
      Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : (IntermediateField.frobeniusPow K L (n : ℕ) : Set L) ⊆ (P.roots.toFinset : Set L) :=
    fun a ha ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have ha' : a ^ q ^ (n : ℕ) = a :=
        (IntermediateField.mem_frobeniusPow (K := K) (L := L)).mp ha
      simp [P, ha']
  exact Finite.Set.subset (P.roots.toFinset : Set L) hsub

private theorem frobeniusPow_isGalois (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] (n : ℕ+) :
    IsGalois K (IntermediateField.frobeniusPow K L (n : ℕ)) := by
  have _ := frobeniusPow_finite K L n
  let _ := Fintype.ofFinite (IntermediateField.frobeniusPow K L (n : ℕ))
  infer_instance

@[instance_reducible]
private noncomputable def frobeniusAlgebra {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] {n m : ℕ+}
    (hle : IntermediateField.frobeniusPow K L (n : ℕ) ≤
      IntermediateField.frobeniusPow K L (m : ℕ)) :
    Algebra (IntermediateField.frobeniusPow K L (n : ℕ))
      (IntermediateField.frobeniusPow K L (m : ℕ)) :=
  RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom

private noncomputable def frobeniusTrace (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] {n m : ℕ+} (hnm : n ∣ m)
    (a : IntermediateField.frobeniusPow K L (m : ℕ)) :
    IntermediateField.frobeniusPow K L (n : ℕ) :=
  let hle := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L) (PNat.dvd_iff.mp hnm)
  let _ : Algebra _ _ := frobeniusAlgebra hle
  Algebra.trace (IntermediateField.frobeniusPow K L (n : ℕ))
    (IntermediateField.frobeniusPow K L (m : ℕ)) a

private theorem frobeniusTrace_eq_sum_aut (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] {n m : ℕ+} (hnm : n ∣ m)
    (a : IntermediateField.frobeniusPow K L (m : ℕ)) :
    let hle := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L) (PNat.dvd_iff.mp hnm)
    let _ : Algebra _ _ := frobeniusAlgebra hle
    let _ : Fintype Gal(IntermediateField.frobeniusPow K L (m : ℕ)/
        IntermediateField.frobeniusPow K L (n : ℕ)) :=
      by have _ := frobeniusPow_finite K L m; exact Fintype.ofFinite _
    ((frobeniusTrace K L hnm a : IntermediateField.frobeniusPow K L (n : ℕ)) : L) =
      ∑ τ : Gal(IntermediateField.frobeniusPow K L (m : ℕ)/
          IntermediateField.frobeniusPow K L (n : ℕ)), (τ a : L) := by
  intro hle _ instGalFintype
  have _ := frobeniusPow_finite K L n
  have _ := frobeniusPow_finite K L m
  have _ : FiniteDimensional (IntermediateField.frobeniusPow K L (n : ℕ))
      (IntermediateField.frobeniusPow K L (m : ℕ)) := Module.Finite.of_finite
  let _ : Fintype (IntermediateField.frobeniusPow K L (n : ℕ)) := Fintype.ofFinite _
  let _ : IsGalois (IntermediateField.frobeniusPow K L (n : ℕ))
      (IntermediateField.frobeniusPow K L (m : ℕ)) := inferInstance
  have htr := trace_eq_sum_automorphisms
    (K := IntermediateField.frobeniusPow K L (n : ℕ)) a
  have h1 := congrArg (fun z : IntermediateField.frobeniusPow K L (m : ℕ) ↦ (z : L)) htr
  rw [IntermediateField.coe_sum] at h1
  refine (show (frobeniusTrace K L hnm a : L) =
      ((algebraMap (IntermediateField.frobeniusPow K L (n : ℕ))
        (IntermediateField.frobeniusPow K L (m : ℕ))
        (Algebra.trace (IntermediateField.frobeniusPow K L (n : ℕ))
          (IntermediateField.frobeniusPow K L (m : ℕ)) a) :
        IntermediateField.frobeniusPow K L (m : ℕ)) : L) from rfl).trans (h1.trans ?_)
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ instGalFintype))
    fun _ _ ↦ rfl

private theorem frobeniusTrace_self (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] (n : ℕ+) (a : IntermediateField.frobeniusPow K L (n : ℕ)) :
    frobeniusTrace K L (dvd_refl n) a = a := by
  have _ := frobeniusPow_finite K L n
  let hle := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L)
    (PNat.dvd_iff.mp (dvd_refl n))
  let _ : Algebra _ _ := frobeniusAlgebra hle
  let _ : Fintype
      Gal(IntermediateField.frobeniusPow K L (n : ℕ)/IntermediateField.frobeniusPow K L (n : ℕ)) :=
    Fintype.ofFinite _
  apply Subtype.ext
  rw [frobeniusTrace_eq_sum_aut K L (dvd_refl n) a]
  have huniv :
      (Finset.univ : Finset
        Gal(IntermediateField.frobeniusPow K L (n : ℕ)/
          IntermediateField.frobeniusPow K L (n : ℕ))) = {AlgEquiv.refl} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
    exact congrArg Subtype.val (τ.commutes z)
  rw [huniv, Finset.sum_singleton, AlgEquiv.coe_refl, id_eq]

private theorem frobeniusTrace_comp (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] {n m r : ℕ+} (hnm : n ∣ m) (hmr : m ∣ r)
    (a : IntermediateField.frobeniusPow K L (r : ℕ)) :
    frobeniusTrace K L hnm (frobeniusTrace K L hmr a) =
      frobeniusTrace K L (dvd_trans hnm hmr) a := by
  have _ := frobeniusPow_finite K L n
  have _ := frobeniusPow_finite K L m
  have _ := frobeniusPow_finite K L r
  let hle₁ := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L) (PNat.dvd_iff.mp hnm)
  let hle₂ := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L) (PNat.dvd_iff.mp hmr)
  let hle₃ := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L)
    (PNat.dvd_iff.mp (dvd_trans hnm hmr))
  let _ : Algebra _ _ := frobeniusAlgebra hle₁
  let _ : Algebra _ _ := frobeniusAlgebra hle₂
  let _ : Algebra _ _ := frobeniusAlgebra hle₃
  have : IsScalarTower (IntermediateField.frobeniusPow K L (n : ℕ))
      (IntermediateField.frobeniusPow K L (m : ℕ))
      (IntermediateField.frobeniusPow K L (r : ℕ)) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have _ : FiniteDimensional (IntermediateField.frobeniusPow K L (n : ℕ))
      (IntermediateField.frobeniusPow K L (m : ℕ)) := Module.Finite.of_finite
  have _ : FiniteDimensional (IntermediateField.frobeniusPow K L (m : ℕ))
      (IntermediateField.frobeniusPow K L (r : ℕ)) := Module.Finite.of_finite
  dsimp only [frobeniusTrace]
  exact Algebra.trace_trace (R := IntermediateField.frobeniusPow K L (n : ℕ))
    (S := IntermediateField.frobeniusPow K L (m : ℕ))
    (T := IntermediateField.frobeniusPow K L (r : ℕ)) a

private theorem mem_completelyNormalBasisSet_congr_algEquiv_mp {G₁ G₂ K S₁ S₂ : Type*}
    [Group G₁] [Group G₂] [Field K] [CommRing S₁] [CommRing S₂] [Algebra K S₁] [Algebra K S₂]
    [MulSemiringAction G₁ S₁] [MulSemiringAction G₂ S₂]
    [SMulCommClass G₁ K S₁] [SMulCommClass G₂ K S₂]
    (eG : G₁ ≃* G₂) (eS : S₁ ≃ₐ[K] S₂)
    (hG : ∀ (g : G₁) (s : S₁), eS (g • s) = eG g • eS s)
    {x : S₁} (hx : x ∈ completelyNormalBasisSet G₁ K S₁) :
    eS x ∈ completelyNormalBasisSet G₂ K S₂ := by
  rw [mem_completelyNormalBasisSet_iff, isCompletelyNormalBasisGenerator_iff] at hx ⊢
  intro V
  let U : Subgroup G₁ := V.comap eG.toMonoidHom
  let eU : U ≃* V :=
    (eG.subgroupMap U).trans
      (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective eG.surjective V))
  let eR : FixedPoints.subalgebra K S₁ U ≃+* FixedPoints.subalgebra K S₂ V :=
    { toFun := fun c ↦ ⟨eS c.1, fun v ↦ by
        have hc : eG.symm v.1 • c.1 = c.1 := c.2 ⟨eG.symm v.1, by
          change eG (eG.symm v.1) ∈ V
          rw [eG.apply_symm_apply]; exact v.2⟩
        change v.1 • eS c.1 = eS c.1
        rw [← eG.apply_symm_apply v.1, ← hG (eG.symm v.1) c.1, hc]⟩
      invFun := fun d ↦ ⟨eS.symm d.1, fun u ↦ eS.injective <| by
        have hsmul := hG u.1 (eS.symm d.1)
        rw [AlgEquiv.apply_symm_apply] at hsmul
        rw [Subgroup.smul_def, hsmul, AlgEquiv.apply_symm_apply]
        exact d.2 ⟨eG u.1, u.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (eS.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (eS.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eS _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eS _ _) }
  exact (isNormalBasisGenerator_congr_equiv eU eR eS.toRingEquiv
    (fun c s ↦ map_mul eS c.1 s) (fun u s ↦ hG u.1 s) x).mp (hx U)

private theorem mem_completelyNormalBasisSet_congr_algEquiv {G₁ G₂ K S₁ S₂ : Type*}
    [Group G₁] [Group G₂] [Field K] [CommRing S₁] [CommRing S₂] [Algebra K S₁] [Algebra K S₂]
    [MulSemiringAction G₁ S₁] [MulSemiringAction G₂ S₂]
    [SMulCommClass G₁ K S₁] [SMulCommClass G₂ K S₂]
    (eG : G₁ ≃* G₂) (eS : S₁ ≃ₐ[K] S₂)
    (hG : ∀ (g : G₁) (s : S₁), eS (g • s) = eG g • eS s) (x : S₁) :
    x ∈ completelyNormalBasisSet G₁ K S₁ ↔ eS x ∈ completelyNormalBasisSet G₂ K S₂ := by
  refine ⟨mem_completelyNormalBasisSet_congr_algEquiv_mp eG eS hG, fun hx ↦ ?_⟩
  have hG_symm : ∀ (g : G₂) (s : S₂), eS.symm (g • s) = eG.symm g • eS.symm s := fun g s ↦
    eS.injective (by simp [hG])
  simpa using mem_completelyNormalBasisSet_congr_algEquiv_mp eG.symm eS.symm hG_symm hx

private theorem frobeniusTrace_mem_completelyNormalBasisSet (K L : Type*) [Field K] [Finite K]
    [Field L] [Algebra K L] {n m : ℕ+} (hnm : n ∣ m)
    {a : IntermediateField.frobeniusPow K L (m : ℕ)}
    (ha : a ∈ completelyNormalBasisSet
      Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) K
      (IntermediateField.frobeniusPow K L (m : ℕ))) :
    frobeniusTrace K L hnm a ∈ completelyNormalBasisSet
      Gal(IntermediateField.frobeniusPow K L (n : ℕ)/K) K
      (IntermediateField.frobeniusPow K L (n : ℕ)) := by
  have _ := frobeniusPow_finite K L n
  have _ := frobeniusPow_finite K L m
  have _ : FiniteDimensional K (IntermediateField.frobeniusPow K L (n : ℕ)) :=
    Module.Finite.of_finite
  have _ : FiniteDimensional K (IntermediateField.frobeniusPow K L (m : ℕ)) :=
    Module.Finite.of_finite
  have _ := frobeniusPow_isGalois K L n
  have _ := frobeniusPow_isGalois K L m
  let hle : IntermediateField.frobeniusPow K L (n : ℕ) ≤
      IntermediateField.frobeniusPow K L (m : ℕ) :=
    IntermediateField.frobeniusPow_le_of_dvd (PNat.dvd_iff.mp hnm)
  let E : IntermediateField K (IntermediateField.frobeniusPow K L (m : ℕ)) :=
    (IntermediateField.inclusion hle).fieldRange
  let eE : IntermediateField.frobeniusPow K L (n : ℕ) ≃ₐ[K] E :=
    AlgEquiv.ofInjectiveField (IntermediateField.inclusion hle)
  have hE_gal : IsGalois K E := IsGalois.of_algEquiv eE
  let H : Subgroup Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) := E.fixingSubgroup
  have hH_norm : H.Normal := (InfiniteGalois.normal_iff_isGalois E).mpr hE_gal
  let _ : Fintype H := Fintype.ofFinite H
  have hfixE : IntermediateField.fixedField H = E := IsGalois.fixedField_fixingSubgroup E
  let yH : FixedPoints.subalgebra K (IntermediateField.frobeniusPow K L (m : ℕ)) H :=
    subgroupTrace K (IntermediateField.frobeniusPow K L (m : ℕ)) H a
  have hyH_cn : yH ∈ completelyNormalBasisSet
      (Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H) K
      (FixedPoints.subalgebra K (IntermediateField.frobeniusPow K L (m : ℕ)) H) :=
    image_subgroupTrace_completelyNormalBasisSet_subset K H ⟨a, ha, rfl⟩
  let Hc : ClosedSubgroup Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) :=
    { toSubgroup := H, isClosed' := InfiniteGalois.fixingSubgroup_isClosed E }
  have _ : Hc.Normal := hH_norm
  let eS₁ : FixedPoints.subalgebra K (IntermediateField.frobeniusPow K L (m : ℕ)) H ≃ₐ[K]
      IntermediateField.frobeniusPow K L (n : ℕ) :=
    (fixedPointsSubalgebraEquivFixedField K (IntermediateField.frobeniusPow K L (m : ℕ)) H).trans
      ((IntermediateField.equivOfEq hfixE).trans eE.symm)
  let eG : (Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H) ≃*
      Gal(IntermediateField.frobeniusPow K L (n : ℕ)/K) :=
    (InfiniteGalois.normalAutEquivQuotient Hc).trans
      (AlgEquiv.autCongr ((IntermediateField.equivOfEq hfixE).trans eE.symm))
  have hG_compat : ∀ (q : Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H)
      (w : FixedPoints.subalgebra K (IntermediateField.frobeniusPow K L (m : ℕ)) H),
      eS₁ (q • w) = eG q • eS₁ w := fun q w ↦ by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    have hLHS_eE : eE (eS₁ ((QuotientGroup.mk σ :
        Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H) • w)) =
        ⟨σ w.1, hfixE ▸ ((QuotientGroup.mk σ :
          Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H) • w).2⟩ := by
      simp only [eS₁, AlgEquiv.trans_apply]
      exact AlgEquiv.apply_symm_apply eE _
    have hLHS : (eS₁ ((QuotientGroup.mk σ :
        Gal(IntermediateField.frobeniusPow K L (m : ℕ)/K) ⧸ H) • w) : L) =
        ((σ w.1 : IntermediateField.frobeniusPow K L (m : ℕ)) : L) :=
      congrArg (fun u : E ↦ ((u : IntermediateField.frobeniusPow K L (m : ℕ)) : L)) hLHS_eE
    have hRHS_eE : eE (eG (QuotientGroup.mk σ) (eS₁ w)) =
        (IntermediateField.equivOfEq hfixE)
          ((InfiniteGalois.normalAutEquivQuotient Hc (QuotientGroup.mk σ)) ⟨w.1, w.2⟩) := by
      simp only [eG, eS₁, MulEquiv.trans_apply, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, AlgEquiv.symm_trans_apply,
        AlgEquiv.symm_apply_apply]
      rfl
    have hRHS1 : (eG (QuotientGroup.mk σ) (eS₁ w) : L) =
        ((InfiniteGalois.normalAutEquivQuotient Hc (QuotientGroup.mk σ) ⟨w.1, w.2⟩ :
          IntermediateField.fixedField H) : L) :=
      congrArg (fun u : E ↦ ((u : IntermediateField.frobeniusPow K L (m : ℕ)) : L)) hRHS_eE
    have hRHS2 : ((InfiniteGalois.normalAutEquivQuotient Hc (QuotientGroup.mk σ) ⟨w.1, w.2⟩ :
          IntermediateField.fixedField H) : L) =
        ((σ w.1 : IntermediateField.frobeniusPow K L (m : ℕ)) : L) := by
      rw [InfiniteGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply]
    exact hLHS.trans (hRHS1.trans hRHS2).symm
  have heS₁_eq : eS₁ yH = frobeniusTrace K L hnm a := by
    apply Subtype.ext
    have hLHS_eE : eE (eS₁ yH) = ⟨yH.1, hfixE ▸ yH.2⟩ := by
      simp only [eS₁, AlgEquiv.trans_apply]
      exact AlgEquiv.apply_symm_apply eE _
    have hLHS : (eS₁ yH : L) = ((yH : IntermediateField.frobeniusPow K L (m : ℕ)) : L) :=
      congrArg (fun u : E ↦ ((u : IntermediateField.frobeniusPow K L (m : ℕ)) : L)) hLHS_eE
    rw [hLHS, coe_subgroupTrace, IntermediateField.coe_sum]
    let _ : Algebra (IntermediateField.frobeniusPow K L (n : ℕ))
        (IntermediateField.frobeniusPow K L (m : ℕ)) := frobeniusAlgebra hle
    let _ : Fintype Gal(IntermediateField.frobeniusPow K L (m : ℕ)/
        IntermediateField.frobeniusPow K L (n : ℕ)) := Fintype.ofFinite _
    rw [frobeniusTrace_eq_sum_aut K L hnm a]
    have : IsScalarTower K (IntermediateField.frobeniusPow K L (n : ℕ))
        (IntermediateField.frobeniusPow K L (m : ℕ)) :=
      IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    let eH : H ≃ Gal(IntermediateField.frobeniusPow K L (m : ℕ)/
        IntermediateField.frobeniusPow K L (n : ℕ)) :=
      { toFun := fun h ↦
          { toRingEquiv := h.1.toRingEquiv
            commutes' := fun z ↦ h.2 ⟨IntermediateField.inclusion hle z, z, rfl⟩ }
        invFun := fun τ ↦
          ⟨τ.restrictScalars K, (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx ↦ by
            obtain ⟨z, rfl⟩ := hx
            exact τ.commutes z⟩
        left_inv := fun _ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl }
    exact Fintype.sum_equiv eH
      (fun h : H ↦ ((h.1 a : IntermediateField.frobeniusPow K L (m : ℕ)) : L))
      (fun τ ↦ ((τ a : IntermediateField.frobeniusPow K L (m : ℕ)) : L)) fun _ ↦ rfl
  rw [← heS₁_eq]
  exact (mem_completelyNormalBasisSet_congr_algEquiv eG eS₁ hG_compat yH).mp hyH_cn

private theorem fixedField_eq_frobeniusPow (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [IsGalois K L] (N : OpenNormalSubgroup Gal(L/K)) :
    IntermediateField.fixedField N.toSubgroup =
      IntermediateField.frobeniusPow K L
        (Module.finrank K (IntermediateField.fixedField N.toSubgroup)) := by
  classical
  let EN := IntermediateField.fixedField N.toSubgroup
  let Nc : ClosedSubgroup Gal(L/K) := { toSubgroup := N.toSubgroup, isClosed' := N.isClosed }
  have hfix : EN.fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
  have _ : FiniteDimensional K EN := (InfiniteGalois.isOpen_iff_finite _).mp (hfix ▸ N.isOpen)
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Finite EN := Module.finite_of_finite K
  let _ : Fintype EN := Fintype.ofFinite _
  have hcard : Nat.card EN = Nat.card K ^ Module.finrank K EN :=
    Module.natCard_eq_pow_finrank (K := K) (V := EN)
  ext z
  rw [IntermediateField.mem_frobeniusPow]
  change z ∈ EN ↔ z ^ Nat.card K ^ Module.finrank K EN = z
  rw [← hcard]
  constructor
  · intro hz
    have hp := FiniteField.pow_card (⟨z, hz⟩ : EN)
    rw [← Nat.card_eq_fintype_card] at hp
    exact congrArg Subtype.val hp
  · intro hz
    let P : Polynomial L := Polynomial.X ^ Nat.card EN - Polynomial.X
    have hq_ge2 : 2 ≤ Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hgt1 : 1 < Nat.card EN := by
      rw [hcard]
      exact Nat.one_lt_pow Module.finrank_pos.ne' (by omega)
    have hP0 : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hgt1),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      omega
    let S_EN : Finset L := (Finset.univ : Finset EN).map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub_roots : S_EN ⊆ P.roots.toFinset := fun y hy ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have hu := FiniteField.pow_card u
      rw [← Nat.card_eq_fintype_card] at hu
      have hu' : (u : L) ^ Nat.card EN = (u : L) := congrArg Subtype.val hu
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hu'
    have hroots_le : P.roots.toFinset.card ≤ Nat.card EN := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = Nat.card EN := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
              (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hgt1),
            Polynomial.natDegree_X_pow]
    have hS_card : S_EN.card = Nat.card EN := by
      rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
    have hEq_set : S_EN = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_roots (hS_card ▸ hroots_le)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hz, sub_self]
    rw [← hEq_set] at hz_mem
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz_mem
    exact u.2

/-- Case 1 of the proof of Theorem `\label{thm:main-field}`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1202--1228): when the base
field `K` is finite, using `L_n = IntermediateField.frobeniusPow K L n` for `n : ℕ+`,
Blessenohl--Johnsen (`exists_completelyNormalBasis_field`), trace preservation
(`image_subgroupTrace_completelyNormalBasisSet_subset`), and `inverseLimit_nonempty_pnat_dvd`,
there exists a global trace-coherent family of completely normal basis generators for `L / K`. -/
private theorem exists_traceCoherent_completelyNormal_of_finite (K L : Type*) [Field K] [Finite K]
    [Field L] [Algebra K L] [IsGalois K L] :
    ∃ x : ∀ N : OpenNormalSubgroup Gal(L/K), FixedPoints.subalgebra K L N.toSubgroup,
      IsTraceCoherent K L x ∧
        ∀ N : OpenNormalSubgroup Gal(L/K),
          x N ∈ completelyNormalBasisSet (Gal(L/K) ⧸ N.toSubgroup) K
            (FixedPoints.subalgebra K L N.toSubgroup) := by
  classical
  let Ln : ℕ+ → IntermediateField K L := fun n ↦ IntermediateField.frobeniusPow K L (n : ℕ)
  let Xn : ℕ+ → Type _ := fun n ↦ ↥(completelyNormalBasisSet Gal(Ln n/K) K (Ln n))
  have hXn_fin : ∀ n : ℕ+, Finite (Xn n) := fun n ↦ by
    have _ := frobeniusPow_finite K L n
    exact Subtype.finite
  have hXn_ne : ∀ n : ℕ+, Nonempty (Xn n) := fun n ↦ by
    have _ := frobeniusPow_finite K L n
    have _ : FiniteDimensional K (Ln n) := Module.Finite.of_finite
    have _ := frobeniusPow_isGalois K L n
    obtain ⟨a, ha, -⟩ := exists_completelyNormalBasis_field K (Ln n)
    exact ⟨⟨a, mem_completelyNormalBasisSet_iff.mpr ha⟩⟩
  let Tmap : ∀ ⦃n m : ℕ+⦄, n ∣ m → Xn m → Xn n := fun n m hnm a ↦
    ⟨frobeniusTrace K L hnm a.1, frobeniusTrace_mem_completelyNormalBasisSet K L hnm a.2⟩
  have hTsys : @InverseSystem ℕ+ pnatDvdPartialOrder.toPreorder Xn (fun _ _ h ↦ Tmap h) :=
    @InverseSystem.mk ℕ+ pnatDvdPartialOrder.toPreorder Xn (fun _ _ h ↦ Tmap h)
      (fun n a ↦ Subtype.ext (frobeniusTrace_self K L n a.1))
      (fun n m r hnm hmr a ↦ Subtype.ext (frobeniusTrace_comp K L hnm hmr a.1))
  obtain ⟨aLim⟩ := inverseLimit_nonempty_pnat_dvd Tmap hTsys
  let EN : OpenNormalSubgroup Gal(L/K) → IntermediateField K L :=
    fun N ↦ IntermediateField.fixedField N.toSubgroup
  have hEN_fd_gal : ∀ N : OpenNormalSubgroup Gal(L/K),
      FiniteDimensional K (EN N) ∧ IsGalois K (EN N) := fun N ↦ by
    let Nc : ClosedSubgroup Gal(L/K) := { toSubgroup := N.toSubgroup, isClosed' := N.isClosed }
    have hfix : (EN N).fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
    exact (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (EN N)).mp
      (hfix ▸ ⟨N.isOpen, N.isNormal'⟩)
  let dN : OpenNormalSubgroup Gal(L/K) → ℕ+ := fun N ↦
    have _ := (hEN_fd_gal N).1
    ⟨Module.finrank K (EN N), Module.finrank_pos⟩
  have hEN_eq_Ln : ∀ N : OpenNormalSubgroup Gal(L/K), EN N = Ln (dN N) := fun N ↦
    fixedField_eq_frobeniusPow K L N
  let x : ∀ N : OpenNormalSubgroup Gal(L/K), FixedPoints.subalgebra K L N.toSubgroup :=
    fun N ↦ ⟨((aLim (dN N)).1 : L), by
      change ((aLim (dN N)).1 : L) ∈ EN N
      rw [hEN_eq_Ln N]
      exact (aLim (dN N)).1.2⟩
  refine ⟨x, isTraceCoherent_iff.mpr fun M N hMN ↦ ?_, fun N ↦ ?_⟩
  · have _ := (hEN_fd_gal M).1
    have _ := (hEN_fd_gal N).1
    have hEN_le : EN N ≤ EN M := IntermediateField.fixedField_le hMN
    have hdvd_nat : (dN N : ℕ) ∣ (dN M : ℕ) :=
      IntermediateField.finrank_dvd_of_le_right hEN_le
    have hdvd : dN N ∣ dN M := PNat.dvd_iff.mpr hdvd_nat
    have hcompat := congrArg (fun u : Xn (dN N) ↦ (u.1 : L)) (aLim.2 hdvd)
    dsimp only [Tmap] at hcompat
    let hle := IntermediateField.frobeniusPow_le_of_dvd (K := K) (L := L) hdvd_nat
    let _ : Algebra (Ln (dN N)) (Ln (dN M)) := frobeniusAlgebra hle
    have _ := frobeniusPow_finite K L (dN M)
    let _ : Fintype Gal(Ln (dN M)/Ln (dN N)) := Fintype.ofFinite _
    rw [frobeniusTrace_eq_sum_aut K L hdvd (aLim (dN M)).1] at hcompat
    apply Subtype.ext
    change (levelTrace K L hMN (x M) : L) = (x N : L)
    change _ = (x N : L) at hcompat
    rw [← hcompat]
    let Q : Subgroup (Gal(L/K) ⧸ M.toSubgroup) :=
      N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
    let _ : Fintype Q := Fintype.ofFinite Q
    rw [coe_levelTrace]
    let Mc : ClosedSubgroup Gal(L/K) := { toSubgroup := M.toSubgroup, isClosed' := M.isClosed }
    have _ : Mc.Normal := M.isNormal'
    let Nc : ClosedSubgroup Gal(L/K) := { toSubgroup := N.toSubgroup, isClosed' := N.isClosed }
    have hfixN : (EN N).fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
    let eGM : Gal(L/K) ⧸ M.toSubgroup ≃* Gal(Ln (dN M)/K) :=
      (InfiniteGalois.normalAutEquivQuotient Mc).trans
        (AlgEquiv.autCongr (IntermediateField.equivOfEq (hEN_eq_Ln M)))
    have heGM_apply : ∀ (σ : Gal(L/K)) (z : Ln (dN M)),
        (eGM (QuotientGroup.mk σ) z : L) = σ z.1 := fun σ z ↦ by
      have hz' : z.1 ∈ EN M := by rw [hEN_eq_Ln M]; exact z.2
      simp only [eGM, MulEquiv.trans_apply, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply]
      change (((InfiniteGalois.normalAutEquivQuotient Mc (QuotientGroup.mk σ)) ⟨z.1, hz'⟩ :
        EN M) : L) = σ z.1
      rw [InfiniteGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply]
    let eQ : Q ≃ Gal(Ln (dN M)/Ln (dN N)) :=
      { toFun := fun q ↦
          { toRingEquiv := (eGM q.1).toRingEquiv
            commutes' := fun z ↦ Subtype.ext <| by
              obtain ⟨n, hn, hqn⟩ := q.2
              have hzN : z.1 ∈ EN N := by rw [hEN_eq_Ln N]; exact z.2
              have hzM : z.1 ∈ Ln (dN M) := hle z.2
              change (eGM q.1 ⟨z.1, hzM⟩ : L) = z.1
              rw [← hqn, QuotientGroup.mk'_apply, heGM_apply]
              exact hzN ⟨n, hn⟩ }
        invFun := fun τ ↦
          have : IsScalarTower K (Ln (dN N)) (Ln (dN M)) :=
            IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
          let q₀ : Gal(L/K) ⧸ M.toSubgroup := eGM.symm (τ.restrictScalars K)
          ⟨q₀, by
            obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective q₀
            refine ⟨σ, ?_, hσ⟩
            have hmem : σ ∈ (EN N).fixingSubgroup :=
              (IntermediateField.mem_fixingSubgroup_iff (EN N) σ).mpr fun y hy ↦ by
                have hyN : y ∈ Ln (dN N) := by rwa [← hEN_eq_Ln N]
                have hyM : y ∈ Ln (dN M) := hle hyN
                have h1 := heGM_apply σ ⟨y, hyM⟩
                rw [hσ, eGM.apply_symm_apply] at h1
                exact h1.symm.trans (congrArg Subtype.val (τ.commutes ⟨y, hyN⟩))
            exact hfixN ▸ hmem⟩
        left_inv := fun q ↦ Subtype.ext <| eGM.injective <| by
          dsimp only
          rw [eGM.apply_symm_apply]
          exact AlgEquiv.ext fun _ ↦ rfl
        right_inv := fun τ ↦ AlgEquiv.ext fun z ↦
          have : IsScalarTower K (Ln (dN N)) (Ln (dN M)) :=
            IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
          congrArg (fun f : Gal(Ln (dN M)/K) ↦ f z)
            (eGM.apply_symm_apply (τ.restrictScalars K)) }
    refine Fintype.sum_equiv eQ
      (fun q : Q ↦ ((q.1 • x M : FixedPoints.subalgebra K L M.toSubgroup) : L))
      (fun τ : Gal(Ln (dN M)/Ln (dN N)) ↦ (τ (aLim (dN M)).1 : L)) fun q ↦ ?_
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective q.1
    have hLHS : ((q.1 • x M : FixedPoints.subalgebra K L M.toSubgroup) : L) =
        σ ((aLim (dN M)).1 : L) := by
      rw [← hσ]
      rfl
    have hRHS : ((eQ q) (aLim (dN M)).1 : L) = (eGM q.1 (aLim (dN M)).1 : L) := rfl
    rw [hLHS, hRHS, ← hσ, heGM_apply]
  · let Nc : ClosedSubgroup Gal(L/K) := { toSubgroup := N.toSubgroup, isClosed' := N.isClosed }
    have _ : Nc.Normal := N.isNormal'
    let eG : Gal(L/K) ⧸ N.toSubgroup ≃* Gal(Ln (dN N)/K) :=
      (InfiniteGalois.normalAutEquivQuotient Nc).trans
        (AlgEquiv.autCongr (IntermediateField.equivOfEq (hEN_eq_Ln N)))
    let eS : FixedPoints.subalgebra K L N.toSubgroup ≃ₐ[K] Ln (dN N) :=
      (fixedPointsSubalgebraEquivFixedField K L N.toSubgroup).trans
        (IntermediateField.equivOfEq (hEN_eq_Ln N))
    have hG_compat : ∀ (q : Gal(L/K) ⧸ N.toSubgroup) (w : FixedPoints.subalgebra K L N.toSubgroup),
        eS (q • w) = eG q • eS w := fun q w ↦ by
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
      apply Subtype.ext
      change (σ w.1 : L) =
        ((InfiniteGalois.normalAutEquivQuotient Nc (QuotientGroup.mk σ)) ⟨w.1, w.2⟩ : L)
      rw [InfiniteGalois.normalAutEquivQuotient_apply, AlgEquiv.restrictNormalHom_apply]
    have heS_x : eS (x N) = (aLim (dN N)).1 := rfl
    exact (mem_completelyNormalBasisSet_congr_algEquiv eG eS hG_compat (x N)).mpr
      (heS_x ▸ (aLim (dN N)).2)

/-- Cardinality bound (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 1231--1237): for a Galois field extension `L / K` over an infinite field `K`, counting
roots of polynomials in `K[X]` gives `#L ≤ #K` (across universes via `Cardinal.lift`), and since
every finite subextension of `L / K` is generated over `K` by finitely many elements of `L`,
Galois correspondence yields `#(OpenNormalSubgroup Gal(L/K)) ≤ #K`. -/
private theorem lift_card_openNormalSubgroup_le_of_infinite.{uK, uL} (K : Type uK) (L : Type uL)
    [Field K] [Infinite K] [Field L] [Algebra K L] [IsGalois K L] :
    Cardinal.lift.{uK, uL} (#(OpenNormalSubgroup Gal(L/K))) ≤
      Cardinal.lift.{uL, uK} (#K) := by
  classical
  have hK_inf : ℵ₀ ≤ #K := Cardinal.aleph0_le_mk K
  -- Step 1: `#L ≤ #K` (via `Algebra.IsAlgebraic.lift_cardinalMk_le_max K L`).
  have hLK : Cardinal.lift.{uK, uL} (#L) ≤ Cardinal.lift.{uL, uK} (#K) := by
    calc Cardinal.lift.{uK, uL} (#L)
        ≤ Cardinal.lift.{uL, uK} (#K) ⊔ ℵ₀ :=
          Algebra.IsAlgebraic.lift_cardinalMk_le_max K L
      _ = Cardinal.lift.{uL, uK} (#K) :=
          sup_eq_left.mpr (by
            have h := Cardinal.lift_le.{uL}.mpr hK_inf
            rwa [Cardinal.lift_aleph0] at h)
  have hFinL : Cardinal.lift.{uK, uL} (#(Finset L)) ≤ Cardinal.lift.{uL, uK} (#K) := by
    rcases finite_or_infinite L with hLfin | hLinf
    · let _ : Fintype L := Fintype.ofFinite L
      have hlt : #(Finset L) < ℵ₀ := Cardinal.lt_aleph0_of_finite (Finset L)
      have h1 : Cardinal.lift.{uK, uL} (#(Finset L)) ≤ ℵ₀ := by
        have h := Cardinal.lift_le.{uK}.mpr hlt.le
        rwa [Cardinal.lift_aleph0] at h
      have h2 : ℵ₀ ≤ Cardinal.lift.{uL, uK} (#K) := by
        have h := Cardinal.lift_le.{uL}.mpr hK_inf
        rwa [Cardinal.lift_aleph0] at h
      exact h1.trans h2
    · rw [Cardinal.mk_finset_of_infinite L]
      exact hLK
  -- Step 2: Every `N : OpenNormalSubgroup Gal(L/K)` has `fixedField N` finite-dimensional over `K`,
  -- hence equal to `IntermediateField.adjoin K (s : Set L)` for its `K`-basis `s : Finset L`.
  have hex_finset : ∀ N : OpenNormalSubgroup Gal(L/K),
      ∃ s : Finset L, IntermediateField.adjoin K (s : Set L) =
        IntermediateField.fixedField N.toSubgroup := fun N ↦ by
    let Nc : ClosedSubgroup Gal(L/K) := { toSubgroup := N.toSubgroup, isClosed' := N.isClosed }
    let E : IntermediateField K L := IntermediateField.fixedField N.toSubgroup
    have hfix : E.fixingSubgroup = N.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField Nc
    have _ : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp (hfix ▸ N.isOpen)
    let b := Module.Free.chooseBasis K E
    let _ : Fintype (Module.Free.ChooseBasisIndex K E) := Fintype.ofFinite _
    let s : Finset L := Finset.univ.image (fun i ↦ (b i : L))
    refine ⟨s, le_antisymm ?_ ?_⟩
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact (b i).2
    · intro y hy
      have hy_span : (⟨y, hy⟩ : E) ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]
        exact Submodule.mem_top
      have hmem_img : ∀ u ∈ Submodule.span K (Set.range b),
          (u : L) ∈ IntermediateField.adjoin K (s : Set L) := fun u hu ↦
        Submodule.span_induction
          (fun _ hx ↦ by
            rcases hx with ⟨i, rfl⟩
            exact IntermediateField.subset_adjoin K (s : Set L)
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
          (IntermediateField.zero_mem _)
          (fun x₁ x₂ _ _ hx₁ hx₂ ↦ IntermediateField.add_mem _ hx₁ hx₂)
          (fun c x₁ _ hx₁ ↦ by
            change (c • x₁ : E).1 ∈ IntermediateField.adjoin K (s : Set L)
            rw [Algebra.smul_def]
            exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ c) hx₁)
          hu
      exact hmem_img ⟨y, hy⟩ hy_span
  choose f hf using hex_finset
  have hf_inj : Function.Injective f := fun N₁ N₂ h12 ↦ by
    have hEq_field : IntermediateField.fixedField N₁.toSubgroup =
        IntermediateField.fixedField N₂.toSubgroup := by
      rw [← hf N₁, h12, hf N₂]
    let N₁c : ClosedSubgroup Gal(L/K) := { toSubgroup := N₁.toSubgroup, isClosed' := N₁.isClosed }
    let N₂c : ClosedSubgroup Gal(L/K) := { toSubgroup := N₂.toSubgroup, isClosed' := N₂.isClosed }
    have h1 := InfiniteGalois.fixingSubgroup_fixedField N₁c
    have h2 := InfiniteGalois.fixingSubgroup_fixedField N₂c
    change (IntermediateField.fixedField N₁.toSubgroup).fixingSubgroup = N₁.toSubgroup at h1
    change (IntermediateField.fixedField N₂.toSubgroup).fixingSubgroup = N₂.toSubgroup at h2
    have hsub : N₁.toSubgroup = N₂.toSubgroup := by
      rw [← h1, ← h2, hEq_field]
    ext g
    exact SetLike.ext_iff.mp hsub g
  have hle_finset : #(OpenNormalSubgroup Gal(L/K)) ≤ #(Finset L) :=
    Cardinal.mk_le_of_injective hf_inj
  exact (Cardinal.lift_le.{uK}.mpr hle_finset).trans hFinL

/-- Case 2 of the proof of Theorem `\label{thm:main-field}`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1230--1244): when `K` is
infinite, applying Theorem `\label{thm:profinite-galois}` with `R = K`, `S = L`, `J = {⊤}`, and
`x_⊤ = 1` produces a global trace-coherent family of completely normal basis generators for
`L / K`. -/
private theorem exists_traceCoherent_completelyNormal_of_infinite.{uK, uL}
    (K : Type uK) (L : Type uL) [Field K] [Infinite K] [Field L] [Algebra K L] [IsGalois K L] :
    ∃ x : ∀ N : OpenNormalSubgroup Gal(L/K), FixedPoints.subalgebra K L N.toSubgroup,
      IsTraceCoherent K L x ∧
        ∀ N : OpenNormalSubgroup Gal(L/K),
          x N ∈ completelyNormalBasisSet (Gal(L/K) ⧸ N.toSubgroup) K
            (FixedPoints.subalgebra K L N.toSubgroup) := by
  let topON : OpenNormalSubgroup Gal(L/K) :=
    { toSubgroup := ⊤
      isOpen' := isOpen_univ }
  let J : Set (OpenNormalSubgroup Gal(L/K)) := {topON}
  have hJne : J.Nonempty := ⟨topON, rfl⟩
  have hJdir : ∀ M ∈ J, ∀ N ∈ J, ∃ P ∈ J, P ≤ M ∧ P ≤ N := by
    rintro _ rfl _ rfl
    exact ⟨topON, rfl, le_rfl, le_rfl⟩
  have hJK : Cardinal.lift.{uK, uL} (#J) < Cardinal.lift.{uL, uK} (#K) := by
    have hJ1 : #J = 1 := Cardinal.mk_singleton topON
    rw [hJ1, Cardinal.lift_one]
    have hK_inf : ℵ₀ ≤ Cardinal.lift.{uL, uK} (#K) := by
      have h := Cardinal.lift_le.{uL}.mpr (Cardinal.aleph0_le_mk K)
      rwa [Cardinal.lift_aleph0] at h
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans_le hK_inf
  let x₀ : ∀ N : J, FixedPoints.subalgebra K L N.1.toSubgroup := fun _ ↦ 1
  have hx₀_coh : IsTraceCoherentOn K L J x₀ := by
    rw [isTraceCoherentOn_iff]
    rintro ⟨_, rfl⟩ ⟨_, rfl⟩ _
    exact levelTrace_refl K L topON 1
  have hx₀_cn : ∀ N : J,
      x₀ N ∈ completelyNormalBasisSet (Gal(L/K) ⧸ N.1.toSubgroup) K
        (FixedPoints.subalgebra K L N.1.toSubgroup) := by
    rintro ⟨_, rfl⟩
    rw [mem_completelyNormalBasisSet_iff, isCompletelyNormalBasisGenerator_iff]
    intro U
    have _ : Subsingleton (Gal(L/K) ⧸ topON.toSubgroup) := QuotientGroup.subsingleton_quotient_top
    have _ : Subsingleton U := inferInstance
    let _ : Fintype U := Fintype.ofSubsingleton (1 : U)
    let R_U := FixedPoints.subalgebra K (FixedPoints.subalgebra K L topON.toSubgroup) U
    rw [Algebra.isNormalBasisGenerator_iff]
    refine ⟨Fintype.linearIndependent_iff.mpr fun f hf u ↦ ?_,
      Submodule.eq_top_iff'.mpr fun y ↦ ?_⟩
    · have huniv : (Finset.univ : Finset U) = {1} := by
        ext v
        simp [Subsingleton.elim v 1]
      rw [huniv, Finset.sum_singleton, one_smul] at hf
      have hf1 : (f 1 : FixedPoints.subalgebra K L topON.toSubgroup) = 0 := by
        simpa [x₀, Algebra.smul_def] using hf
      have hu1 : u = 1 := Subsingleton.elim u 1
      rw [hu1]
      exact Subtype.ext hf1
    · let r : R_U := ⟨y, fun u ↦ by
        rw [Subsingleton.elim u 1, one_smul]⟩
      have hy : r • ((1 : U) • (1 : FixedPoints.subalgebra K L topON.toSubgroup)) = y := by
        rw [one_smul, Algebra.smul_def, mul_one]; rfl
      change y ∈ Submodule.span R_U
        (Set.range fun g : U ↦ g • (1 : FixedPoints.subalgebra K L topON.toSubgroup))
      rw [← hy]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)
  obtain ⟨y, hy_coh, hy_cn, -⟩ := exists_traceCoherent_completelyNormal_extension K
    (lift_card_openNormalSubgroup_le_of_infinite K L) hJne hJdir hJK x₀ hx₀_coh hx₀_cn
  exact ⟨y, hy_coh, hy_cn⟩

/-- Existence of a global trace-coherent family of completely normal basis generators for every
Galois field extension `L / K` (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 1197--1244, unifying Hachenberger's finite-field case and Lundström's infinite-field
case). -/
theorem exists_traceCoherent_completelyNormal_field (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsGalois K L] :
    ∃ x : ∀ N : OpenNormalSubgroup Gal(L/K), FixedPoints.subalgebra K L N.toSubgroup,
      IsTraceCoherent K L x ∧
        ∀ N : OpenNormalSubgroup Gal(L/K),
          x N ∈ completelyNormalBasisSet (Gal(L/K) ⧸ N.toSubgroup) K
            (FixedPoints.subalgebra K L N.toSubgroup) := by
  rcases finite_or_infinite K with _ | _
  · exact exists_traceCoherent_completelyNormal_of_finite K L
  · exact exists_traceCoherent_completelyNormal_of_infinite K L

/-- **Infinite Completely Normal Basis Theorem** (`\label{thm:main-field}`,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 230--239): Let `L / K` be any
Galois field extension with Galois group `G = Gal(L/K)` equipped with the Krull topology and `K`
equipped with the discrete topology `⊥`. Then there exists a `G`-equivariant `K`-linear
isomorphism `φ : @ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L` such that for every open subgroup
`H : OpenSubgroup Gal(L/K)` the induced `H`-equivariant `L^H`-linear map
`φ^H = inducedOpenSubgroupContinuousMap K L φ.toLinearMap H` is an isomorphism (bijective). -/
theorem infinite_completely_normal_basis (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    ∃ φ : @ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L,
      (∀ (σ : Gal(L/K)) (f : @ContinuousMap Gal(L/K) K _ ⊥),
        φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f) ∧
      ∀ H : OpenSubgroup Gal(L/K),
        (∀ (h : H) (g : @ContinuousMap H (FixedPoints.subalgebra K L H.toSubgroup) _ ⊥),
          inducedOpenSubgroupContinuousMap K L φ.toLinearMap H
            (leftTranslateContinuousMapDiscrete h g) =
              (h : Gal(L/K)) • inducedOpenSubgroupContinuousMap K L φ.toLinearMap H g) ∧
        Function.Bijective (inducedOpenSubgroupContinuousMap K L φ.toLinearMap H) := by
  obtain ⟨x, hx_coh, hx_cn⟩ := exists_traceCoherent_completelyNormal_field K L
  let ψ := traceCoherentCompletelyNormalContinuousEquiv Gal(L/K) K L ⟨x, hx_coh, hx_cn⟩
  exact ⟨ψ.1, ψ.2.1, fun H ↦
    ⟨inducedOpenSubgroupContinuousMap_leftTranslate K L ψ.1.toLinearMap ψ.2.1 H, ψ.2.2 H⟩⟩

/-- `LocallyConstant` formulation of Theorem `\label{thm:main-field}`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1024--1054 and 1070--1081):
for every Galois field extension `L / K`, there exists a `Gal(L/K)`-equivariant `K`-linear
isomorphism `φ : LocallyConstant Gal(L/K) K ≃ₗ[K] L` such that for every open subgroup
`H : OpenSubgroup Gal(L/K)` the induced `L^H`-linear map
`inducedOpenSubgroupMap K L φ.toLinearMap H` is `H`-equivariant and bijective. -/
theorem infinite_completely_normal_basis_locallyConstant (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsGalois K L] :
    ∃ φ : LocallyConstant Gal(L/K) K ≃ₗ[K] L,
      (∀ (σ : Gal(L/K)) (f : LocallyConstant Gal(L/K) K), φ (leftTranslate σ f) = σ • φ f) ∧
      ∀ H : OpenSubgroup Gal(L/K),
        (∀ (h : H) (g : LocallyConstant H (FixedPoints.subalgebra K L H.toSubgroup)),
          inducedOpenSubgroupMap K L φ.toLinearMap H (leftTranslate h g) =
            (h : Gal(L/K)) • inducedOpenSubgroupMap K L φ.toLinearMap H g) ∧
        Function.Bijective (inducedOpenSubgroupMap K L φ.toLinearMap H) := by
  obtain ⟨x, hx_coh, hx_cn⟩ := exists_traceCoherent_completelyNormal_field K L
  let ψ := traceCoherentCompletelyNormalEquiv Gal(L/K) K L ⟨x, hx_coh, hx_cn⟩
  exact ⟨ψ.1, ψ.2.1, fun H ↦
    ⟨inducedOpenSubgroupMap_leftTranslate K L ψ.1.toLinearMap ψ.2.1 H, ψ.2.2 H⟩⟩

/-- Induced `L^H`-linear map `φ^H : C(H, L^H) →ₗ[L^H] L`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 210, 214--225, 234--238)
taking values on `L^H = IntermediateField.fixedField H.toSubgroup` equipped with the discrete
topology `⊥`, defined by transporting `inducedOpenSubgroupContinuousMap K L φ H` along
`(fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm`. -/
noncomputable def inducedFixedFieldContinuousMap (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (φ : @ContinuousMap Gal(L/K) K _ ⊥ →ₗ[K] L) (H : OpenSubgroup Gal(L/K)) :
    @ContinuousMap H (IntermediateField.fixedField H.toSubgroup) _ ⊥ →ₗ[
        IntermediateField.fixedField H.toSubgroup] L where
  toFun g :=
    inducedOpenSubgroupContinuousMap K L φ H
      (locallyConstantEquivContinuousMapDiscrete
        ((locallyConstantEquivContinuousMapDiscrete.symm g).map
          (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm))
  map_add' g₁ g₂ := by
    have hadd :
        locallyConstantEquivContinuousMapDiscrete
            ((locallyConstantEquivContinuousMapDiscrete.symm (g₁ + g₂)).map
              (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm) =
          locallyConstantEquivContinuousMapDiscrete
              ((locallyConstantEquivContinuousMapDiscrete.symm g₁).map
                (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm) +
            locallyConstantEquivContinuousMapDiscrete
              ((locallyConstantEquivContinuousMapDiscrete.symm g₂).map
                (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm) :=
      DFunLike.ext _ _ fun _ ↦ by simp [map_add]
    rw [hadd, map_add]
  map_smul' c g := by
    let c' : FixedPoints.subalgebra K L H.toSubgroup :=
      (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm c
    have hsmul :
        locallyConstantEquivContinuousMapDiscrete
            ((locallyConstantEquivContinuousMapDiscrete.symm (c • g)).map
              (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm) =
          c' • locallyConstantEquivContinuousMapDiscrete
            ((locallyConstantEquivContinuousMapDiscrete.symm g).map
              (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm) :=
      DFunLike.ext _ _ fun _ ↦ by simp [c', map_mul]
    rw [hsmul, map_smul, RingHom.id_apply]
    rfl

@[simp]
theorem inducedFixedFieldContinuousMap_comp_equiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (φ : @ContinuousMap Gal(L/K) K _ ⊥ →ₗ[K] L) (H : OpenSubgroup Gal(L/K))
    (g : @ContinuousMap H (FixedPoints.subalgebra K L H.toSubgroup) _ ⊥) :
    inducedFixedFieldContinuousMap K L φ H
      (locallyConstantEquivContinuousMapDiscrete
        ((locallyConstantEquivContinuousMapDiscrete.symm g).map
          (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup))) =
      inducedOpenSubgroupContinuousMap K L φ H g := by
  dsimp only [inducedFixedFieldContinuousMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact DFunLike.ext _ _ fun _ ↦ by simp

/-- Explicit formula `\varphi^H(a \otimes f) = a \varphi(i_H(f))`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 224--225): if `g : C(H, L^H)`
equals `h ↦ f h • a` for `a : L^H` and `f : C(H, K)`, then `inducedFixedFieldContinuousMap`
evaluates to `(a : L) * φ (i_H(f))`. -/
theorem inducedFixedFieldContinuousMap_smul_extend (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (φ : @ContinuousMap Gal(L/K) K _ ⊥ →ₗ[K] L) (H : OpenSubgroup Gal(L/K))
    (a : IntermediateField.fixedField H.toSubgroup) (f : @ContinuousMap H K _ ⊥)
    (g : @ContinuousMap H (IntermediateField.fixedField H.toSubgroup) _ ⊥)
    (hg : ∀ h : H, g h = f h • a) :
    inducedFixedFieldContinuousMap K L φ H g =
      (a : L) * φ (locallyConstantEquivContinuousMapDiscrete
        (extendByZero H (locallyConstantEquivContinuousMapDiscrete.symm f))) := by
  let a' : FixedPoints.subalgebra K L H.toSubgroup :=
    (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm a
  let f₀ : LocallyConstant H K := locallyConstantEquivContinuousMapDiscrete.symm f
  have hg_eq :
      (locallyConstantEquivContinuousMapDiscrete.symm g).map
          (fixedPointsSubalgebraEquivFixedField K L H.toSubgroup).symm =
        tensorLocallyConstantEquiv K L H (a' ⊗ₜ[K] f₀) := by
    refine LocallyConstant.ext fun h ↦ ?_
    rw [LocallyConstant.map_apply, Function.comp_apply,
      locallyConstantEquivContinuousMapDiscrete_symm_apply, hg h, map_smul,
      tensorLocallyConstantEquiv_tmul_apply]
    dsimp only [a', f₀]
    rw [locallyConstantEquivContinuousMapDiscrete_symm_apply]
  have ha' : (a' : L) = (a : L) := by
    rw [← coe_fixedPointsSubalgebraEquivFixedField K L H.toSubgroup a']
    dsimp only [a']
    rw [AlgEquiv.apply_symm_apply]
  dsimp only [inducedFixedFieldContinuousMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hg_eq, inducedOpenSubgroupContinuousMap_comp_equiv,
    inducedOpenSubgroupMap_tensorLocallyConstantEquiv_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ha']

/-- Fixed-field formulation of the **Infinite Completely Normal Basis Theorem**
(`\label{thm:main-field}`, `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 210, 214--225, 230--239): there exists a `Gal(L/K)`-equivariant `K`-linear isomorphism
`φ : @ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L` such that for every open subgroup
`H : OpenSubgroup Gal(L/K)`, the induced `L^H`-linear map
`φ^H = inducedFixedFieldContinuousMap K L φ.toLinearMap H` on
`@ContinuousMap H (IntermediateField.fixedField H.toSubgroup) _ ⊥` is `H`-equivariant and
bijective. -/
theorem infinite_completely_normal_basis_fixedField (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    ∃ φ : @ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L,
      (∀ (σ : Gal(L/K)) (f : @ContinuousMap Gal(L/K) K _ ⊥),
        φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f) ∧
      ∀ H : OpenSubgroup Gal(L/K),
        (∀ (h : H) (g : @ContinuousMap H (IntermediateField.fixedField H.toSubgroup) _ ⊥),
          inducedFixedFieldContinuousMap K L φ.toLinearMap H
            (leftTranslateContinuousMapDiscrete h g) =
              (h : Gal(L/K)) • inducedFixedFieldContinuousMap K L φ.toLinearMap H g) ∧
        Function.Bijective (inducedFixedFieldContinuousMap K L φ.toLinearMap H) := by
  obtain ⟨φ, hφ_equiv, hφ_H⟩ := infinite_completely_normal_basis K L
  refine ⟨φ, hφ_equiv, fun H ↦ ?_⟩
  let e := fixedPointsSubalgebraEquivFixedField K L H.toSubgroup
  let eMap : @ContinuousMap H (FixedPoints.subalgebra K L H.toSubgroup) _ ⊥ ≃
      @ContinuousMap H (IntermediateField.fixedField H.toSubgroup) _ ⊥ :=
    { toFun := fun g ↦ locallyConstantEquivContinuousMapDiscrete
        ((locallyConstantEquivContinuousMapDiscrete.symm g).map e)
      invFun := fun g ↦ locallyConstantEquivContinuousMapDiscrete
        ((locallyConstantEquivContinuousMapDiscrete.symm g).map e.symm)
      left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp }
  have hcomp : inducedFixedFieldContinuousMap K L φ.toLinearMap H ∘ eMap =
      inducedOpenSubgroupContinuousMap K L φ.toLinearMap H :=
    funext fun g ↦ inducedFixedFieldContinuousMap_comp_equiv K L φ.toLinearMap H g
  have happly (g₀ : @ContinuousMap H (FixedPoints.subalgebra K L H.toSubgroup) _ ⊥) :
      inducedFixedFieldContinuousMap K L φ.toLinearMap H (eMap g₀) =
        inducedOpenSubgroupContinuousMap K L φ.toLinearMap H g₀ :=
    congrFun hcomp g₀
  refine ⟨fun h g ↦ ?_, (eMap.bijective.of_comp_iff _).mp (hcomp ▸ (hφ_H H).2)⟩
  have htrans : ∀ g₀ : @ContinuousMap H (FixedPoints.subalgebra K L H.toSubgroup) _ ⊥,
      eMap (leftTranslateContinuousMapDiscrete h g₀) =
        leftTranslateContinuousMapDiscrete h (eMap g₀) := fun _ ↦
    DFunLike.ext _ _ fun _ ↦ by simp [eMap]
  calc
    inducedFixedFieldContinuousMap K L φ.toLinearMap H
        (leftTranslateContinuousMapDiscrete h g)
      = inducedFixedFieldContinuousMap K L φ.toLinearMap H
          (leftTranslateContinuousMapDiscrete h (eMap (eMap.symm g))) := by
        rw [eMap.apply_symm_apply]
    _ = inducedFixedFieldContinuousMap K L φ.toLinearMap H
          (eMap (leftTranslateContinuousMapDiscrete h (eMap.symm g))) := by
        rw [htrans]
    _ = inducedOpenSubgroupContinuousMap K L φ.toLinearMap H
          (leftTranslateContinuousMapDiscrete h (eMap.symm g)) :=
        happly _
    _ = (h : Gal(L/K)) •
          inducedOpenSubgroupContinuousMap K L φ.toLinearMap H (eMap.symm g) :=
        (hφ_H H).1 h (eMap.symm g)
    _ = (h : Gal(L/K)) •
          inducedFixedFieldContinuousMap K L φ.toLinearMap H (eMap (eMap.symm g)) := by
        rw [happly]
    _ = (h : Gal(L/K)) • inducedFixedFieldContinuousMap K L φ.toLinearMap H g := by
        rw [eMap.apply_symm_apply]

/-- **Lenstra's Infinite Normal Basis Theorem** (`\label{thm:Lenstra}`,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 187--192): For every Galois
field extension `L / K`, there exists a `Gal(L/K)`-equivariant `K`-linear isomorphism
`@ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L`. -/
theorem infinite_normal_basis (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    ∃ φ : @ContinuousMap Gal(L/K) K _ ⊥ ≃ₗ[K] L,
      ∀ (σ : Gal(L/K)) (f : @ContinuousMap Gal(L/K) K _ ⊥),
        φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f := by
  obtain ⟨φ, hφ, -⟩ := infinite_completely_normal_basis K L
  exact ⟨φ, hφ⟩

/-- `LocallyConstant` formulation of Lenstra's Infinite Normal Basis Theorem
(`\label{thm:Lenstra}`, `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`,
lines 187--192). -/
theorem infinite_normal_basis_locallyConstant (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    ∃ φ : LocallyConstant Gal(L/K) K ≃ₗ[K] L,
      ∀ (σ : Gal(L/K)) (f : LocallyConstant Gal(L/K) K), φ (leftTranslate σ f) = σ • φ f := by
  obtain ⟨φ, hφ, -⟩ := infinite_completely_normal_basis_locallyConstant K L
  exact ⟨φ, hφ⟩

end MainProof

end Papers.arxiv_2610_22247
