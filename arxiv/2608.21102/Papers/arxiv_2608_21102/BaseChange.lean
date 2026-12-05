/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Determinant.Projective

import PaperLib.LinearAlgebra.Determinant.ProjectiveExact
import PaperLib.LinearAlgebra.End.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base Change and Norm Loci for Regular Denominators

This module formalizes Section 4 (`sec:basechange`) of Caviglia and Goswami, *A Mayer-Vietoris
calculus for regular denominators* (`arXiv:2608.21102`, `paper.tex`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21102.algebraMap_mem_regDenomSet_of_flat`,
  `Papers.arxiv_2608_21102.map_mem_regDenomSet_of_flat`,
  `Papers.arxiv_2608_21102.image_regDenomSet_subset_of_flat`,
  `Papers.arxiv_2608_21102.mem_regDenomSet_iff_algebraMap_mem_of_faithfullyFlat`,
  `Papers.arxiv_2608_21102.mem_regDenomSet_iff_map_mem_of_faithfullyFlat`: Proposition 4.1
  (unlabelled at `paper.tex:513-515`), showing that flat base change preserves regular
  denominators and faithful flatness reflects them.
* `Papers.arxiv_2608_21102.fiberRegDenomLocus`,
  `Papers.arxiv_2608_21102.fiberQuotEquivTensorQuot`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_eq_basicOpen`,
  `Papers.arxiv_2608_21102.isOpen_fiberRegDenomLocus`,
  `Papers.arxiv_2608_21102.isOpen_fiberRegDenomLocus_of_finitePresentation_of_flat`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_eq_basicOpen_of_finitePresentation_of_flat`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_eq_basicOpen_det`: Proposition 4.3 (`propdet`,
  `paper.tex:539-546`), identifying the fiberwise regular-denominator locus `U_I(b)` with the
  principal open set `D(det(μ_b^I))` via `LinearMap.projectiveDet` when `B ⧸ I` is finite
  projective (equivalently finitely presented and flat) over `A`.
* `Papers.arxiv_2608_21102.projectiveDet_mulModMap_mul_eq`,
  `Papers.arxiv_2608_21102.det_mulModMap_mul_eq`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_inter_eq`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_inter_eq_of_finitePresentation_of_flat`: Theorem
  4.5 (`detthm` and `eq:family-open-equality`, `paper.tex:577-587`), proving the multiplicative
  determinant formula `det(μ_b^I) * det(μ_b^J) = det(μ_b^{I ⊓ J}) * det(μ_b^{I ⊔ J})` and the
  locus identity `U_I(b) ∩ U_J(b) = U_{I ⊓ J}(b) ∩ U_{I ⊔ J}(b)`.

## Source correspondence

* Section 4, Proposition 4.1 (unlabelled): `algebraMap_mem_regDenomSet_of_flat`,
  `image_algebraMap_regDenomSet_subset_of_flat`, `map_mem_regDenomSet_of_flat`,
  `image_regDenomSet_subset_of_flat`, `mem_regDenomSet_iff_algebraMap_mem_of_faithfullyFlat`,
  `mem_regDenomSet_iff_map_mem_of_faithfullyFlat`.
* Section 4, Proposition 4.3 (`propdet`): `fiberRegDenomLocus`, `fiberQuotEquivTensorQuot`,
  `finite_and_projective_iff_finitePresentation_and_freeLocus_eq_univ`,
  `finite_and_projective_iff_finitePresentation_and_flat`,
  `fiberRegDenomLocus_eq_basicOpen`, `isOpen_fiberRegDenomLocus`,
  `isOpen_fiberRegDenomLocus_of_finitePresentation_of_flat`,
  `fiberRegDenomLocus_eq_basicOpen_of_finitePresentation_of_flat`,
  `fiberRegDenomLocus_eq_basicOpen_det`.
* Section 4, Theorem 4.5 (`detthm`, `eq:family-open-equality`):
  `projectiveDet_mulModMap_mul_eq`, `det_mulModMap_mul_eq`, `fiberRegDenomLocus_inter_eq`,
  `fiberRegDenomLocus_inter_eq_of_finitePresentation_of_flat`.
-/

namespace Papers.arxiv_2608_21102

section FlatBaseChange

public section

open TensorProduct

private lemma injective_iff_injective_of_conj {α β : Type*} (e : α ≃ β)
    {f : α → α} {g : β → β} (h : ∀ x, e (f x) = g (e x)) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hf y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := e.surjective y₁
    obtain ⟨x₂, rfl⟩ := e.surjective y₂
    rw [← h x₁, ← h x₂] at hy
    exact congrArg e (hf (e.injective hy))
  · intro hg x₁ x₂ hx
    exact e.injective (hg (by rw [← h x₁, ← h x₂, hx]))

private lemma quotIdealMap_mulModMap_intertwine {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) (a : A) (x : B ⧸ I.map (algebraMap A B)) :
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
        (mulModMap (I.map (algebraMap A B)) (algebraMap A B a) x) =
      (mulModMap I a).lTensor B
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I x) := by
  induction x using Submodule.Quotient.induction_on with
  | H b =>
    rw [mulModMap_mk]
    change Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
        ((algebraMap A B a * b : B) : B ⧸ I.map (algebraMap A B)) =
      (mulModMap I a).lTensor B
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
          ((b : B) : B ⧸ I.map (algebraMap A B)))
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      LinearMap.lTensor_tmul, mulModMap_apply, ← Algebra.smul_def, smul_tmul]

private lemma injective_mulModMap_map_iff_lTensor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) (a : A) :
    Function.Injective (mulModMap (I.map (algebraMap A B)) (algebraMap A B a)) ↔
      Function.Injective ((mulModMap I a).lTensor B) :=
  injective_iff_injective_of_conj (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toEquiv
    (quotIdealMap_mulModMap_intertwine I a)

/-- Flat base change along an `A`-algebra `B` preserves regular denominators. -/
theorem algebraMap_mem_regDenomSet_of_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) {a : A} (ha : a ∈ regDenomSet I) :
    algebraMap A B a ∈ regDenomSet (I.map (algebraMap A B)) := by
  rw [mem_regDenomSet_iff, injective_mulModMap_map_iff_lTensor]
  rw [mem_regDenomSet_iff] at ha
  exact Module.Flat.lTensor_preserves_injective_linearMap (mulModMap I a) ha

/-- Flat base change along an `A`-algebra `B` maps `S_I` into `S_{I B}`. -/
theorem image_algebraMap_regDenomSet_subset_of_flat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] (I : Ideal A) :
    algebraMap A B '' (regDenomSet I : Set A) ⊆ regDenomSet (I.map (algebraMap A B)) := by
  rintro _ ⟨a, ha, rfl⟩
  exact algebraMap_mem_regDenomSet_of_flat I ha

/-- Faithfully flat base change along an `A`-algebra `B` both preserves and reflects regular
denominators. -/
theorem mem_regDenomSet_iff_algebraMap_mem_of_faithfullyFlat {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ algebraMap A B a ∈ regDenomSet (I.map (algebraMap A B)) := by
  rw [mem_regDenomSet_iff, mem_regDenomSet_iff, injective_mulModMap_map_iff_lTensor,
    Module.FaithfullyFlat.lTensor_injective_iff_injective]

/-- Flat base change along a flat ring homomorphism `f : A →+* B` preserves regular denominators:
`f a ∈ S_{f(I)B}` whenever `a ∈ S_I`. -/
theorem map_mem_regDenomSet_of_flat {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) (I : Ideal A) {a : A} (ha : a ∈ regDenomSet I) :
    f a ∈ regDenomSet (I.map f) :=
  @algebraMap_mem_regDenomSet_of_flat A B _ _ f.toAlgebra hf I a ha

/-- Flat base change along a flat ring homomorphism `f : A →+* B` satisfies `f(S_I) ⊆ S_{f(I)B}`. -/
theorem image_regDenomSet_subset_of_flat {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) (I : Ideal A) :
    f '' (regDenomSet I : Set A) ⊆ regDenomSet (I.map f) := by
  rintro _ ⟨a, ha, rfl⟩
  exact map_mem_regDenomSet_of_flat f hf I ha

/-- Faithfully flat base change along `f : A →+* B` both preserves and reflects regular
denominators: `a ∈ S_I ↔ f a ∈ S_{f(I)B}`. -/
theorem mem_regDenomSet_iff_map_mem_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.FaithfullyFlat) (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ f a ∈ regDenomSet (I.map f) :=
  @mem_regDenomSet_iff_algebraMap_mem_of_faithfullyFlat A B _ _ f.toAlgebra hf I a

end

end FlatBaseChange

section FiberRegDenomLocus

public section

open TensorProduct

/-- The fiberwise regular-denominator locus
`U_I(b) = {P ∈ Spec(A) | b ⊗ 1 ∈ S_{I (B ⊗_A κ(P))}}` over the base ring `A`. -/
noncomputable def fiberRegDenomLocus (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal B) (b : B) : Set (PrimeSpectrum A) :=
  {p | b ⊗ₜ[A] (1 : p.asIdeal.ResidueField) ∈
    regDenomSet (I.map (Algebra.TensorProduct.includeLeftRingHom :
      B →+* B ⊗[A] p.asIdeal.ResidueField))}

theorem fiberRegDenomLocus_def (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (b : B) :
    fiberRegDenomLocus A I b =
      {p : PrimeSpectrum A | b ⊗ₜ[A] (1 : p.asIdeal.ResidueField) ∈
        regDenomSet (I.map (Algebra.TensorProduct.includeLeftRingHom :
          B →+* B ⊗[A] p.asIdeal.ResidueField))} :=
  (rfl)

@[simp]
theorem mem_fiberRegDenomLocus_iff {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (b : B) (p : PrimeSpectrum A) :
    p ∈ fiberRegDenomLocus A I b ↔
      b ⊗ₜ[A] (1 : p.asIdeal.ResidueField) ∈
        regDenomSet (I.map (Algebra.TensorProduct.includeLeftRingHom :
          B →+* B ⊗[A] p.asIdeal.ResidueField)) :=
  (Iff.rfl)

private lemma idealMap_comm_includeRight {A B k : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing k] [Algebra A k] (I : Ideal B) :
    I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k) =
      (I.map (Algebra.TensorProduct.includeRight (A := k) (R := A)).toRingHom).map
        (Algebra.TensorProduct.comm A k B : k ⊗[A] B →+* B ⊗[A] k) := by
  rw [Ideal.map_map]
  congr 1

/-- Canonical `A`-linear isomorphism between `(B ⊗[A] k) ⧸ I(B ⊗[A] k)` and
`k ⊗[A] (B ⧸ I)` for any `A`-algebra `k` (in particular for a residue field `κ(P)`). -/
noncomputable def fiberQuotEquivTensorQuot {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (k : Type*) [CommRing k] [Algebra A k] (I : Ideal B) :
    ((B ⊗[A] k) ⧸ I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k)) ≃ₗ[A]
      k ⊗[A] (B ⧸ I) :=
  (Ideal.quotientEquivAlg
      (I.map (Algebra.TensorProduct.includeRight (A := k) (R := A)).toRingHom)
      (I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k))
      (Algebra.TensorProduct.comm A k B)
      (idealMap_comm_includeRight I)).symm.toLinearEquiv.trans
    (Algebra.TensorProduct.tensorQuotientEquiv (R := A) A B k I).symm.toLinearEquiv

@[simp]
theorem fiberQuotEquivTensorQuot_mk_tmul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (k : Type*) [CommRing k] [Algebra A k] (I : Ideal B) (b : B) (c : k) :
    fiberQuotEquivTensorQuot (A := A) k I (Ideal.Quotient.mk _ (b ⊗ₜ[A] c)) =
      c ⊗ₜ[A] Ideal.Quotient.mk I b := by
  change (Algebra.TensorProduct.tensorQuotientEquiv (R := A) A B k I).symm
      ((Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.comm A k B)
        (idealMap_comm_includeRight I)).symm
          (Ideal.Quotient.mk _ (b ⊗ₜ[A] c))) = _
  rw [Ideal.quotientEquivAlg_symm, Ideal.quotientEquivAlg_mk]
  change (Algebra.TensorProduct.tensorQuotientEquiv (R := A) A B k I).symm
      (Ideal.Quotient.mk _ ((Algebra.TensorProduct.comm A k B).symm (b ⊗ₜ[A] c))) = _
  rw [Algebra.TensorProduct.comm_symm_tmul]
  exact Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul A B k I c b

@[simp]
theorem fiberQuotEquivTensorQuot_symm_tmul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (k : Type*) [CommRing k] [Algebra A k] (I : Ideal B) (c : k) (b : B) :
    (fiberQuotEquivTensorQuot (A := A) k I).symm (c ⊗ₜ[A] Ideal.Quotient.mk I b) =
      Ideal.Quotient.mk _ (b ⊗ₜ[A] c) := by
  apply (fiberQuotEquivTensorQuot (A := A) k I).injective
  rw [LinearEquiv.apply_symm_apply, fiberQuotEquivTensorQuot_mk_tmul]

/-- `fiberQuotEquivTensorQuot` intertwines multiplication by `b ⊗ₜ 1` on
`(B ⊗[A] k) ⧸ I(B ⊗[A] k)` with `((mulModMap I b).restrictScalars A).baseChange k` on
`k ⊗[A] (B ⧸ I)`. -/
theorem fiberQuotEquivTensorQuot_mulModMap {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (k : Type*) [CommRing k] [Algebra A k] (I : Ideal B) (b : B)
    (x : (B ⊗[A] k) ⧸ I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k)) :
    fiberQuotEquivTensorQuot (A := A) k I
        (mulModMap (I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k))
          (b ⊗ₜ[A] (1 : k)) x) =
      (((mulModMap I b).restrictScalars A).baseChange k)
        (fiberQuotEquivTensorQuot (A := A) k I x) := by
  set e := fiberQuotEquivTensorQuot (A := A) k I
  suffices h : ∀ y : k ⊗[A] (B ⧸ I),
      e (mulModMap (I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] k))
        (b ⊗ₜ[A] (1 : k)) (e.symm y)) =
      (((mulModMap I b).restrictScalars A).baseChange k) y by
    simpa [e] using h (e x)
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul c q =>
    induction q using Submodule.Quotient.induction_on with
    | H b' =>
      change e (mulModMap _ (b ⊗ₜ[A] (1 : k))
          (e.symm (c ⊗ₜ[A] Ideal.Quotient.mk I b'))) =
        (((mulModMap I b).restrictScalars A).baseChange k) (c ⊗ₜ[A] Ideal.Quotient.mk I b')
      rw [fiberQuotEquivTensorQuot_symm_tmul]
      change e (mulModMap _ (b ⊗ₜ[A] (1 : k))
          (Submodule.Quotient.mk (b' ⊗ₜ[A] c))) = _
      rw [mulModMap_mk, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change e (Ideal.Quotient.mk _ ((b * b') ⊗ₜ[A] c)) = _
      rw [fiberQuotEquivTensorQuot_mk_tmul, LinearMap.baseChange_tmul,
        LinearMap.restrictScalars_apply]
      change c ⊗ₜ[A] Ideal.Quotient.mk I (b * b') =
        c ⊗ₜ[A] mulModMap I b (Submodule.Quotient.mk b')
      rw [mulModMap_mk]
      rfl
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]

/-- Membership `p ∈ fiberRegDenomLocus A I b` is equivalent to injectivity of the base-changed
multiplication map `((mulModMap I b).restrictScalars A).baseChange p.asIdeal.ResidueField`. -/
theorem mem_fiberRegDenomLocus_iff_injective_baseChange {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal B) (b : B) (p : PrimeSpectrum A) :
    p ∈ fiberRegDenomLocus A I b ↔
      Function.Injective
        (((mulModMap I b).restrictScalars A).baseChange p.asIdeal.ResidueField) := by
  rw [mem_fiberRegDenomLocus_iff, mem_regDenomSet_iff]
  exact injective_iff_injective_of_conj
    (fiberQuotEquivTensorQuot (A := A) p.asIdeal.ResidueField I).toEquiv
    (fiberQuotEquivTensorQuot_mulModMap p.asIdeal.ResidueField I b)

/-- On the finite-dimensional `κ(p)`-vector space `κ(p) ⊗_A (B ⧸ I)`, `p ∈ U_I(b)` holds if
and only if `((mulModMap I b).restrictScalars A).baseChange p.asIdeal.ResidueField` is a unit. -/
theorem mem_fiberRegDenomLocus_iff_isUnit_baseChange {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal B) (b : B) [Module.Finite A (B ⧸ I)] (p : PrimeSpectrum A) :
    p ∈ fiberRegDenomLocus A I b ↔
      IsUnit (((mulModMap I b).restrictScalars A).baseChange p.asIdeal.ResidueField) := by
  rw [mem_fiberRegDenomLocus_iff_injective_baseChange, ← LinearMap.ker_eq_bot,
    ← LinearMap.isUnit_iff_ker_eq_bot]

/-- Over a commutative ring `A`, an `A`-module `M` is finitely generated and projective if and only
if `M` is finitely presented and locally free at every prime (`Module.freeLocus A M = Set.univ`). -/
theorem finite_and_projective_iff_finitePresentation_and_freeLocus_eq_univ
    (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    (Module.Finite A M ∧ Module.Projective A M) ↔
      (Module.FinitePresentation A M ∧ Module.freeLocus A M = Set.univ) := by
  constructor
  · rintro ⟨hfin, hproj⟩
    exact ⟨Module.finitePresentation_of_projective A M, Module.freeLocus_eq_univ⟩
  · rintro ⟨hfp, hloc⟩
    exact ⟨inferInstance, (Module.freeLocus_eq_univ_iff).mp hloc⟩

/-- Over a commutative ring `A`, an `A`-module `M` is finitely generated and projective if and only
if `M` is finitely presented and flat. -/
theorem finite_and_projective_iff_finitePresentation_and_flat
    (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    (Module.Finite A M ∧ Module.Projective A M) ↔
      (Module.FinitePresentation A M ∧ Module.Flat A M) := by
  constructor
  · rintro ⟨hfin, hproj⟩
    exact ⟨Module.finitePresentation_of_projective A M, inferInstance⟩
  · rintro ⟨hfp, hflat⟩
    exact ⟨inferInstance, (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ⟩

/-- If `B ⧸ I` is finite and projective over `A`, the fiberwise regular-denominator locus `U_I(b)`
equals the principal open set `D(det(μ_b^I))` defined by `LinearMap.projectiveDet`. -/
theorem fiberRegDenomLocus_eq_basicOpen (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal B) (b : B) [Module.Finite A (B ⧸ I)] [Module.Projective A (B ⧸ I)] :
    fiberRegDenomLocus A I b =
      (PrimeSpectrum.basicOpen (LinearMap.projectiveDet ((mulModMap I b).restrictScalars A)) :
        Set (PrimeSpectrum A)) := by
  ext p
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, mem_fiberRegDenomLocus_iff_isUnit_baseChange,
    LinearMap.isUnit_iff_isUnit_projectiveDet, LinearMap.projectiveDet_baseChange,
    isUnit_iff_ne_zero, ne_eq, Ideal.algebraMap_residueField_eq_zero]

/-- Openness of the fiberwise regular-denominator locus `U_I(b)` for finite projective quotients
`B ⧸ I`. -/
theorem isOpen_fiberRegDenomLocus (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal B) (b : B) [Module.Finite A (B ⧸ I)] [Module.Projective A (B ⧸ I)] :
    IsOpen (fiberRegDenomLocus A I b) := by
  rw [fiberRegDenomLocus_eq_basicOpen A]
  exact PrimeSpectrum.isOpen_basicOpen

/-- Variant of `fiberRegDenomLocus_eq_basicOpen` under the equivalent finite locally free
hypothesis `[Module.FinitePresentation A (B ⧸ I)] [Module.Flat A (B ⧸ I)]`, deducing
`Module.Projective` via `Module.freeLocus_eq_univ` and `Module.freeLocus_eq_univ_iff`. -/
theorem fiberRegDenomLocus_eq_basicOpen_of_finitePresentation_of_flat
    (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (b : B)
    [Module.FinitePresentation A (B ⧸ I)] [Module.Flat A (B ⧸ I)] :
    let _ : Module.Projective A (B ⧸ I) :=
      (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
    fiberRegDenomLocus A I b =
      (PrimeSpectrum.basicOpen (LinearMap.projectiveDet ((mulModMap I b).restrictScalars A)) :
        Set (PrimeSpectrum A)) := by
  let _ : Module.Projective A (B ⧸ I) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  exact fiberRegDenomLocus_eq_basicOpen A I b

/-- Openness of `U_I(b)` for finitely presented flat quotients `B ⧸ I`. -/
theorem isOpen_fiberRegDenomLocus_of_finitePresentation_of_flat
    (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (b : B)
    [Module.FinitePresentation A (B ⧸ I)] [Module.Flat A (B ⧸ I)] :
    IsOpen (fiberRegDenomLocus A I b) := by
  let _ : Module.Projective A (B ⧸ I) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  exact isOpen_fiberRegDenomLocus A I b

/-- Free-module specialization of `fiberRegDenomLocus_eq_basicOpen`: when `B ⧸ I` is finite and
free over `A`, `U_I(b) = D(LinearMap.det ((mulModMap I b).restrictScalars A))`. -/
theorem fiberRegDenomLocus_eq_basicOpen_det (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal B) (b : B) [Module.Finite A (B ⧸ I)] [Module.Free A (B ⧸ I)] :
    fiberRegDenomLocus A I b =
      (PrimeSpectrum.basicOpen (LinearMap.det ((mulModMap I b).restrictScalars A)) :
        Set (PrimeSpectrum A)) := by
  rw [fiberRegDenomLocus_eq_basicOpen A, LinearMap.projectiveDet_eq_det]

end

end FiberRegDenomLocus

section MultiplicativeDetAndLoci

public section

/-- Extending `mvIncl_comp_mulModMap` from `B`-linearity to `A`-linearity by `restrictScalars A`. -/
theorem mvIncl_restrictScalars_comp_mulModMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I J : Ideal B) (b : B) :
    (((mulModMap I b).restrictScalars A).prodMap ((mulModMap J b).restrictScalars A)).comp
        ((mvIncl I J).restrictScalars A) =
      ((mvIncl I J).restrictScalars A).comp ((mulModMap (I ⊓ J) b).restrictScalars A) := by
  refine LinearMap.ext fun x ↦ ?_
  exact DFunLike.congr_fun (mvIncl_comp_mulModMap I J b) x

/-- Extending `mvProj_comp_mulModMap` from `B`-linearity to `A`-linearity by `restrictScalars A`. -/
theorem mvProj_restrictScalars_comp_mulModMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I J : Ideal B) (b : B) :
    ((mvProj I J).restrictScalars A).comp
        (((mulModMap I b).restrictScalars A).prodMap ((mulModMap J b).restrictScalars A)) =
      ((mulModMap (I ⊔ J) b).restrictScalars A).comp ((mvProj I J).restrictScalars A) := by
  refine LinearMap.ext fun p ↦ ?_
  exact DFunLike.congr_fun (mvProj_comp_mulModMap I J b) p

/-- Multiplicative Mayer–Vietoris determinant identity: for ideals `I, J` of `B` such that
`B ⧸ I`, `B ⧸ J`, `B ⧸ (I ⊓ J)`, and `B ⧸ (I ⊔ J)` are finite projective over `A`,
`det(μ_b^I) * det(μ_b^J) = det(μ_b^{I ⊓ J}) * det(μ_b^{I ⊔ J})`. -/
theorem projectiveDet_mulModMap_mul_eq (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I J : Ideal B) (b : B)
    [Module.Finite A (B ⧸ I)] [Module.Projective A (B ⧸ I)]
    [Module.Finite A (B ⧸ J)] [Module.Projective A (B ⧸ J)]
    [Module.Finite A (B ⧸ (I ⊓ J))] [Module.Projective A (B ⧸ (I ⊓ J))]
    [Module.Finite A (B ⧸ (I ⊔ J))] [Module.Projective A (B ⧸ (I ⊔ J))] :
    LinearMap.projectiveDet ((mulModMap I b).restrictScalars A) *
        LinearMap.projectiveDet ((mulModMap J b).restrictScalars A) =
      LinearMap.projectiveDet ((mulModMap (I ⊓ J) b).restrictScalars A) *
        LinearMap.projectiveDet ((mulModMap (I ⊔ J) b).restrictScalars A) := by
  have hexact := LinearMap.projectiveDet_eq_mul_of_exact
    (R := A) (M := (B ⧸ I) × (B ⧸ J)) (N := B ⧸ (I ⊓ J)) (Q := B ⧸ (I ⊔ J))
    (mvIncl_injective I J) (mvProj_surjective I J) (exact_mvIncl_mvProj I J)
    (mvIncl_restrictScalars_comp_mulModMap I J b)
    (mvProj_restrictScalars_comp_mulModMap I J b)
    (hM_fin := inferInstance) (hM_proj := inferInstance)
  rw [← LinearMap.projectiveDet_prodMap]
  exact hexact

/-- Free-module specialization of `projectiveDet_mulModMap_mul_eq`: when `B ⧸ I`, `B ⧸ J`,
`B ⧸ (I ⊓ J)`, and `B ⧸ (I ⊔ J)` are finite and free over `A`, the classical determinants
satisfy `det(μ_b^I) * det(μ_b^J) = det(μ_b^{I ⊓ J}) * det(μ_b^{I ⊔ J})`. -/
theorem det_mulModMap_mul_eq (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I J : Ideal B) (b : B)
    [Module.Finite A (B ⧸ I)] [Module.Free A (B ⧸ I)]
    [Module.Finite A (B ⧸ J)] [Module.Free A (B ⧸ J)]
    [Module.Finite A (B ⧸ (I ⊓ J))] [Module.Free A (B ⧸ (I ⊓ J))]
    [Module.Finite A (B ⧸ (I ⊔ J))] [Module.Free A (B ⧸ (I ⊔ J))] :
    LinearMap.det ((mulModMap I b).restrictScalars A) *
        LinearMap.det ((mulModMap J b).restrictScalars A) =
      LinearMap.det ((mulModMap (I ⊓ J) b).restrictScalars A) *
        LinearMap.det ((mulModMap (I ⊔ J) b).restrictScalars A) := by
  simp_rw [← LinearMap.projectiveDet_eq_det]
  exact projectiveDet_mulModMap_mul_eq A I J b

/-- Mayer–Vietoris equality of fiberwise regular-denominator loci for finite projective quotients:
`U_I(b) ∩ U_J(b) = U_{I ⊓ J}(b) ∩ U_{I ⊔ J}(b)`. -/
theorem fiberRegDenomLocus_inter_eq (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (I J : Ideal B) (b : B)
    [Module.Finite A (B ⧸ I)] [Module.Projective A (B ⧸ I)]
    [Module.Finite A (B ⧸ J)] [Module.Projective A (B ⧸ J)]
    [Module.Finite A (B ⧸ (I ⊓ J))] [Module.Projective A (B ⧸ (I ⊓ J))]
    [Module.Finite A (B ⧸ (I ⊔ J))] [Module.Projective A (B ⧸ (I ⊔ J))] :
    fiberRegDenomLocus A I b ∩ fiberRegDenomLocus A J b =
      fiberRegDenomLocus A (I ⊓ J) b ∩ fiberRegDenomLocus A (I ⊔ J) b := by
  rw [fiberRegDenomLocus_eq_basicOpen A I b, fiberRegDenomLocus_eq_basicOpen A J b,
    fiberRegDenomLocus_eq_basicOpen A (I ⊓ J) b, fiberRegDenomLocus_eq_basicOpen A (I ⊔ J) b,
    ← TopologicalSpace.Opens.coe_inf, ← TopologicalSpace.Opens.coe_inf,
    ← PrimeSpectrum.basicOpen_mul, ← PrimeSpectrum.basicOpen_mul,
    projectiveDet_mulModMap_mul_eq A I J b]

/-- Variant of `fiberRegDenomLocus_inter_eq` under `[Module.FinitePresentation A _]` and
`[Module.Flat A _]` on the four quotients. -/
theorem fiberRegDenomLocus_inter_eq_of_finitePresentation_of_flat
    (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I J : Ideal B) (b : B)
    [Module.FinitePresentation A (B ⧸ I)] [Module.Flat A (B ⧸ I)]
    [Module.FinitePresentation A (B ⧸ J)] [Module.Flat A (B ⧸ J)]
    [Module.FinitePresentation A (B ⧸ (I ⊓ J))] [Module.Flat A (B ⧸ (I ⊓ J))]
    [Module.FinitePresentation A (B ⧸ (I ⊔ J))] [Module.Flat A (B ⧸ (I ⊔ J))] :
    fiberRegDenomLocus A I b ∩ fiberRegDenomLocus A J b =
      fiberRegDenomLocus A (I ⊓ J) b ∩ fiberRegDenomLocus A (I ⊔ J) b := by
  let _ : Module.Projective A (B ⧸ I) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  let _ : Module.Projective A (B ⧸ J) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  let _ : Module.Projective A (B ⧸ (I ⊓ J)) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  let _ : Module.Projective A (B ⧸ (I ⊔ J)) :=
    (Module.freeLocus_eq_univ_iff).mp Module.freeLocus_eq_univ
  exact fiberRegDenomLocus_inter_eq A I J b

end

end MultiplicativeDetAndLoci

end Papers.arxiv_2608_21102
