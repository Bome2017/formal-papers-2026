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

public import Papers.arxiv_2608_21102.BaseChange
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.Away.Basic

import PaperLib.LinearAlgebra.Determinant.ProjectiveExact
import PaperLib.LinearAlgebra.End.Projective
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.Ring

/-!
# Flat Base-Change, Product-Algebra, and Non-Free Locally Free Examples

This module formalizes the flat base-change and product-algebra examples in Section 4
(`sec:basechange`, Examples 4.2 and 4.6) of Caviglia and Goswami, *A Mayer-Vietoris calculus for
regular denominators* (`arXiv:2608.21102`, `paper.tex`), together
with a non-constant-rank projective non-free sanity check over `ℚ × ℚ`, under standard Lean axioms.
(The polynomial family examples 4.4 and 5.4 are in `QuadraticFamilyExamples`.)

## Main declarations

* `Papers.arxiv_2608_21102.intPolynomialC_faithfullyFlat`,
  `Papers.arxiv_2608_21102.intPolynomial_span_six_regDenom_iff`,
  `Papers.arxiv_2608_21102.intLocalizationAwayTwo_flat`,
  `Papers.arxiv_2608_21102.not_intLocalizationAwayTwo_faithfullyFlat`,
  `Papers.arxiv_2608_21102.algebraMap_two_mem_regDenomSet_map_span_two`: faithful flatness of
  `ℤ → ℤ[t]` preserving and reflecting regular denominators for `I = (6)`, contrasted with the
  flat non-faithful localization `ℤ → ℤ[1/2]` failing to reflect regularity for `I = (2)`, `a = 2`.
* `Papers.arxiv_2608_21102.prodQuotFstEquiv`, `Papers.arxiv_2608_21102.prodQuotSndEquiv`,
  `Papers.arxiv_2608_21102.prodQuotInfEquiv`,
  `Papers.arxiv_2608_21102.det_mulModMap_prod_mul_eq`,
  `Papers.arxiv_2608_21102.fiberRegDenomLocus_prod_inter_eq`: diagonal product-algebra quotients,
  determinants `s`, `r`, `r * s`, and `1`, and locus identity `D(s) ∩ D(r) = D(r * s) ∩ Spec(A)`.
* `Papers.arxiv_2608_21102.ratProdSelfQuot_nonFree_projective_witness`: non-vacuity check on
  `A = B = ℚ × ℚ` with `I = ℚ × 0` and `J = 0 × ℚ`, where `B ⧸ I` and `B ⧸ J` are finite
  projective (finite locally free) over `A` yet not free over `A`, and satisfy both
  `projectiveDet_mulModMap_mul_eq` and `fiberRegDenomLocus_inter_eq`.

## Source correspondence

* Section 4, Example 4.2 (`paper.tex:533-535`): `intPolynomialC_faithfullyFlat`,
  `five_mem_regDenomSet_span_six`, `C_five_mem_regDenomSet_map_span_six`,
  `two_notMem_regDenomSet_span_six`, `C_two_notMem_regDenomSet_map_span_six`,
  `intPolynomial_span_six_regDenom_iff`, `intLocalizationAwayTwo_flat`,
  `two_notMem_regDenomSet_span_two`, `map_span_two_localizationAway_eq_top`,
  `subsingleton_quot_map_span_two_localizationAway`,
  `mem_regDenomSet_map_span_two_localizationAway`,
  `algebraMap_two_mem_regDenomSet_map_span_two`, `not_intLocalizationAwayTwo_faithfullyFlat`.
* Section 4, Example 4.6 (`paper.tex:599-605`): `prodQuotFstEquiv`, `prodQuotSndEquiv`,
  `prodSpanFst_inf_prodSpanSnd`, `prodQuotInfEquiv`, `prodSpanFst_sup_prodSpanSnd`,
  `subsingleton_prodQuotSup`, `prodQuot_free_and_finite`, `det_mulModMap_prodFst`,
  `det_mulModMap_prodSnd`, `det_mulModMap_prodInf`, `det_mulModMap_prodSup`,
  `det_mulModMap_prod_mul_eq`, `fiberRegDenomLocus_prodFst`, `fiberRegDenomLocus_prodSnd`,
  `fiberRegDenomLocus_prodInf`, `fiberRegDenomLocus_prodSup`, `fiberRegDenomLocus_prod_inter_eq`,
  `mem_fiberRegDenomLocus_prodInf_iff`.
* Section 4, Proposition 4.3 (`propdet`) and Theorem 4.5 (`detthm`) non-free locally free witness:
  `ratProdSelfQuot_nonFree_projective_witness`.
-/

namespace Papers.arxiv_2608_21102

section FlatVsFaithfullyFlatExamples

public section

/-- The canonical polynomial ring embedding `Polynomial.C : ℤ →+* Polynomial ℤ` is faithfully
flat. -/
theorem intPolynomialC_faithfullyFlat : (Polynomial.C : ℤ →+* Polynomial ℤ).FaithfullyFlat := by
  have h : (algebraMap ℤ (Polynomial ℤ)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  rwa [Polynomial.algebraMap_eq] at h

/-- Multiplication by `5` is injective on `ℤ ⧸ Ideal.span {6}`, so `5` is a regular denominator
for `(6)` in `ℤ`. -/
theorem five_mem_regDenomSet_span_six : (5 : ℤ) ∈ regDenomSet (Ideal.span {(6 : ℤ)}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ Submodule.mem_colon_singleton.mpr
    ((Ideal.span {(6 : ℤ)}).mul_mem_right 5 hx)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hx
  rcases hx with ⟨k, hk⟩
  exact Ideal.mem_span_singleton.mpr ⟨x - k, by omega⟩

/-- Over `Polynomial ℤ`, `Polynomial.C 5` is a regular denominator for `(6) ℤ[X]`. -/
theorem C_five_mem_regDenomSet_map_span_six :
    (Polynomial.C 5 : Polynomial ℤ) ∈ regDenomSet ((Ideal.span {(6 : ℤ)}).map Polynomial.C) :=
  (mem_regDenomSet_iff_map_mem_of_faithfullyFlat Polynomial.C intPolynomialC_faithfullyFlat
    (Ideal.span {(6 : ℤ)}) 5).mp five_mem_regDenomSet_span_six

/-- Multiplication by `2` on `ℤ ⧸ Ideal.span {6}` is not injective since `2 * 3 = 6 ∈ (6)` while
`3 ∉ (6)`. -/
theorem two_notMem_regDenomSet_span_six : (2 : ℤ) ∉ regDenomSet (Ideal.span {(6 : ℤ)}) := by
  rw [mem_regDenomSet_iff]
  intro hinj
  have hmul : mulModMap (Ideal.span {(6 : ℤ)}) 2 (Submodule.Quotient.mk 3) =
      mulModMap (Ideal.span {(6 : ℤ)}) 2 (Submodule.Quotient.mk 0) := by
    rw [mulModMap_mk, mulModMap_mk, mul_zero, Submodule.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨1, by omega⟩
  rcases Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp (hinj hmul)) with ⟨k, hk⟩
  omega

/-- Because `Polynomial.C : ℤ →+* Polynomial ℤ` is faithfully flat, `Polynomial.C 2` is not a
regular denominator for `(6) ℤ[X]`. -/
theorem C_two_notMem_regDenomSet_map_span_six :
    (Polynomial.C 2 : Polynomial ℤ) ∉ regDenomSet ((Ideal.span {(6 : ℤ)}).map Polynomial.C) :=
  mt (mem_regDenomSet_iff_map_mem_of_faithfullyFlat Polynomial.C intPolynomialC_faithfullyFlat
    (Ideal.span {(6 : ℤ)}) 2).mpr two_notMem_regDenomSet_span_six

/-- Regularity with respect to `(6)` in `ℤ` is both preserved and reflected along `ℤ → ℤ[X]`. -/
theorem intPolynomial_span_six_regDenom_iff (a : ℤ) :
    a ∈ regDenomSet (Ideal.span {(6 : ℤ)}) ↔
      (Polynomial.C a : Polynomial ℤ) ∈ regDenomSet ((Ideal.span {(6 : ℤ)}).map Polynomial.C) :=
  mem_regDenomSet_iff_map_mem_of_faithfullyFlat Polynomial.C intPolynomialC_faithfullyFlat
    (Ideal.span {(6 : ℤ)}) a

/-- The localization map `ℤ →+* Localization.Away (2 : ℤ)` inverting `2` is flat. -/
theorem intLocalizationAwayTwo_flat : (algebraMap ℤ (Localization.Away (2 : ℤ))).Flat :=
  RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (Localization.Away (2 : ℤ)) (Submonoid.powers (2 : ℤ)))

/-- Multiplication by `2` on `ℤ ⧸ Ideal.span {2}` is not injective since `1 ∉ (2)` maps to `0`. -/
theorem two_notMem_regDenomSet_span_two : (2 : ℤ) ∉ regDenomSet (Ideal.span {(2 : ℤ)}) := by
  rw [mem_regDenomSet_iff]
  intro hinj
  have hmul : mulModMap (Ideal.span {(2 : ℤ)}) 2 (Submodule.Quotient.mk 1) =
      mulModMap (Ideal.span {(2 : ℤ)}) 2 (Submodule.Quotient.mk 0) := by
    rw [mulModMap_mk, mulModMap_mk, mul_one, mul_zero, Submodule.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨1, by omega⟩
  rcases Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp (hinj hmul)) with ⟨k, hk⟩
  omega

/-- Extending `Ideal.span {2}` along `ℤ → Localization.Away (2 : ℤ)` yields the unit ideal `⊤`. -/
theorem map_span_two_localizationAway_eq_top :
    (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (Localization.Away (2 : ℤ))) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ)))
    (IsLocalization.Away.algebraMap_isUnit (2 : ℤ))

/-- After inverting `2`, the base-changed quotient `ℤ[1/2] ⧸ (2)ℤ[1/2]` is the zero module. -/
theorem subsingleton_quot_map_span_two_localizationAway :
    Subsingleton (Localization.Away (2 : ℤ) ⧸
      (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (Localization.Away (2 : ℤ)))) :=
  Submodule.Quotient.subsingleton_iff.mpr map_span_two_localizationAway_eq_top

/-- Every element of `Localization.Away (2 : ℤ)` is regular for the extended ideal `(2)ℤ[1/2]`. -/
theorem mem_regDenomSet_map_span_two_localizationAway (x : Localization.Away (2 : ℤ)) :
    x ∈ regDenomSet ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (Localization.Away (2 : ℤ)))) := by
  rw [map_span_two_localizationAway_eq_top, regDenomSet_top]
  trivial

/-- The image of `2` in `Localization.Away (2 : ℤ)` is a regular denominator for `(2)ℤ[1/2]`,
showing that flat base change alone does not reflect regular denominators. -/
theorem algebraMap_two_mem_regDenomSet_map_span_two :
    algebraMap ℤ (Localization.Away (2 : ℤ)) 2 ∈
      regDenomSet ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (Localization.Away (2 : ℤ)))) :=
  mem_regDenomSet_map_span_two_localizationAway _

/-- The localization `ℤ →+* Localization.Away (2 : ℤ)` is not faithfully flat. -/
theorem not_intLocalizationAwayTwo_faithfullyFlat :
    ¬ (algebraMap ℤ (Localization.Away (2 : ℤ))).FaithfullyFlat := fun hff ↦
  two_notMem_regDenomSet_span_two
    ((mem_regDenomSet_iff_map_mem_of_faithfullyFlat _ hff (Ideal.span {(2 : ℤ)}) 2).mpr
      algebraMap_two_mem_regDenomSet_map_span_two)

end

end FlatVsFaithfullyFlatExamples

section ProductAlgebraExample

public section

private lemma mem_prodSpanFst_iff {A : Type*} [CommRing A] (p : A × A) :
    p ∈ Ideal.span {((1 : A), (0 : A))} ↔ p.2 = 0 := by
  rw [Ideal.mem_span_singleton]
  exact ⟨by rintro ⟨q, rfl⟩; simp, fun hp ↦ ⟨p, by ext <;> simp [hp]⟩⟩

private lemma mem_prodSpanSnd_iff {A : Type*} [CommRing A] (p : A × A) :
    p ∈ Ideal.span {((0 : A), (1 : A))} ↔ p.1 = 0 := by
  rw [Ideal.mem_span_singleton]
  exact ⟨by rintro ⟨q, rfl⟩; simp, fun hp ↦ ⟨p, by ext <;> simp [hp]⟩⟩

/-- Canonical `A`-linear isomorphism `((A × A) ⧸ Ideal.span {(1, 0)}) ≃ₗ[A] A` projecting onto the
second coordinate. -/
def prodQuotFstEquiv (A : Type*) [CommRing A] :
    ((A × A) ⧸ Ideal.span {((1 : A), (0 : A))}) ≃ₗ[A] A where
  toFun := Submodule.liftQ ((Ideal.span {((1 : A), (0 : A))}).restrictScalars A)
    (LinearMap.snd A A A) fun p hp ↦ (mem_prodSpanFst_iff p).mp hp
  invFun y := Submodule.Quotient.mk (0, y)
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      apply (Submodule.Quotient.eq _).mpr
      change (0, p.2) - p ∈ Ideal.span {((1 : A), (0 : A))}
      simp [mem_prodSpanFst_iff]
  right_inv _ := rfl
  map_add' := map_add _
  map_smul' := map_smul _

@[simp]
theorem prodQuotFstEquiv_mk {A : Type*} [CommRing A] (x y : A) :
    prodQuotFstEquiv A (Ideal.Quotient.mk (Ideal.span {((1 : A), (0 : A))}) (x, y)) = y := (rfl)

@[simp]
theorem prodQuotFstEquiv_symm_apply {A : Type*} [CommRing A] (y : A) :
    (prodQuotFstEquiv A).symm y = Submodule.Quotient.mk (0, y) := (rfl)

/-- Canonical `A`-linear isomorphism `((A × A) ⧸ Ideal.span {(0, 1)}) ≃ₗ[A] A` projecting onto the
first coordinate. -/
def prodQuotSndEquiv (A : Type*) [CommRing A] :
    ((A × A) ⧸ Ideal.span {((0 : A), (1 : A))}) ≃ₗ[A] A where
  toFun := Submodule.liftQ ((Ideal.span {((0 : A), (1 : A))}).restrictScalars A)
    (LinearMap.fst A A A) fun p hp ↦ (mem_prodSpanSnd_iff p).mp hp
  invFun x := Submodule.Quotient.mk (x, 0)
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      apply (Submodule.Quotient.eq _).mpr
      change (p.1, 0) - p ∈ Ideal.span {((0 : A), (1 : A))}
      simp [mem_prodSpanSnd_iff]
  right_inv _ := rfl
  map_add' := map_add _
  map_smul' := map_smul _

@[simp]
theorem prodQuotSndEquiv_mk {A : Type*} [CommRing A] (x y : A) :
    prodQuotSndEquiv A (Ideal.Quotient.mk (Ideal.span {((0 : A), (1 : A))}) (x, y)) = x := (rfl)

@[simp]
theorem prodQuotSndEquiv_symm_apply {A : Type*} [CommRing A] (x : A) :
    (prodQuotSndEquiv A).symm x = Submodule.Quotient.mk (x, 0) := (rfl)

/-- In `A × A`, the coordinate ideals `A × 0` and `0 × A` have trivial intersection `⊥`. -/
theorem prodSpanFst_inf_prodSpanSnd (A : Type*) [CommRing A] :
    Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))} = ⊥ := by
  ext ⟨x, y⟩
  simp [mem_prodSpanFst_iff, mem_prodSpanSnd_iff, and_comm]

/-- Canonical `A`-linear isomorphism `((A × A) ⧸ (I ⊓ J)) ≃ₗ[A] A × A` for `I = A × 0` and
`J = 0 × A`. -/
def prodQuotInfEquiv (A : Type*) [CommRing A] :
    ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))})) ≃ₗ[A]
      A × A where
  toFun := Submodule.liftQ
    ((Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))}).restrictScalars A)
    LinearMap.id fun p hp ↦ by
      change p = 0
      rwa [← Ideal.mem_bot, ← prodSpanFst_inf_prodSpanSnd A]
  invFun p := Submodule.Quotient.mk p
  left_inv q := by induction q using Submodule.Quotient.induction_on with | H p => rfl
  right_inv _ := rfl
  map_add' := map_add _
  map_smul' := map_smul _

@[simp]
theorem prodQuotInfEquiv_mk {A : Type*} [CommRing A] (p : A × A) :
    prodQuotInfEquiv A
      (Ideal.Quotient.mk (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))}) p) =
      p := (rfl)

@[simp]
theorem prodQuotInfEquiv_symm_apply {A : Type*} [CommRing A] (p : A × A) :
    (prodQuotInfEquiv A).symm p = Submodule.Quotient.mk p := (rfl)

/-- In `A × A`, the coordinate ideals `A × 0` and `0 × A` are comaximal (`I ⊔ J = ⊤`). -/
theorem prodSpanFst_sup_prodSpanSnd (A : Type*) [CommRing A] :
    Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : A × A) = ((1 : A), (0 : A)) + ((0 : A), (1 : A)) := by ext <;> simp
  rw [h1]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

/-- For `I = A × 0` and `J = 0 × A` in `A × A`, the quotient `(A × A) ⧸ (I ⊔ J)` is zero. -/
theorem subsingleton_prodQuotSup (A : Type*) [CommRing A] :
    Subsingleton
      ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))})) :=
  Submodule.Quotient.subsingleton_iff.mpr (prodSpanFst_sup_prodSpanSnd A)

/-- All four quotients `(A × A) ⧸ I`, `(A × A) ⧸ J`, `(A × A) ⧸ (I ⊓ J)`, and `(A × A) ⧸ (I ⊔ J)`
for `I = A × 0` and `J = 0 × A` are finite free `A`-modules. -/
theorem prodQuot_free_and_finite (A : Type*) [CommRing A] :
    (Module.Free A ((A × A) ⧸ Ideal.span {((1 : A), (0 : A))}) ∧
      Module.Finite A ((A × A) ⧸ Ideal.span {((1 : A), (0 : A))})) ∧
    (Module.Free A ((A × A) ⧸ Ideal.span {((0 : A), (1 : A))}) ∧
      Module.Finite A ((A × A) ⧸ Ideal.span {((0 : A), (1 : A))})) ∧
    (Module.Free A
        ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))})) ∧
      Module.Finite A
        ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))}))) ∧
    (Module.Free A
        ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))})) ∧
      Module.Finite A
        ((A × A) ⧸ (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))}))) := by
  let _ := subsingleton_prodQuotSup A
  exact ⟨⟨.of_equiv (prodQuotFstEquiv A).symm, .equiv (prodQuotFstEquiv A).symm⟩,
    ⟨.of_equiv (prodQuotSndEquiv A).symm, .equiv (prodQuotSndEquiv A).symm⟩,
    ⟨.of_equiv (prodQuotInfEquiv A).symm, .equiv (prodQuotInfEquiv A).symm⟩,
    ⟨inferInstance, inferInstance⟩⟩

private lemma det_lsmul_self {A : Type*} [CommRing A] (a : A) :
    LinearMap.det (LinearMap.lsmul A A a) = a := by
  rw [← LinearMap.det_toMatrix (Module.Basis.singleton Unit A)]
  simp [Matrix.det_unique]

/-- Multiplication by `(r, s)` on `(A × A) ⧸ (A × 0)` has `A`-linear determinant `s`. -/
theorem det_mulModMap_prodFst {A : Type*} [CommRing A] (r s : A) :
    LinearMap.det ((mulModMap (Ideal.span {((1 : A), (0 : A))}) (r, s)).restrictScalars A) = s := by
  rw [← LinearMap.det_conj _ (prodQuotFstEquiv A)]
  have hconj : (prodQuotFstEquiv A : _ →ₗ[A] A) ∘ₗ
      ((mulModMap (Ideal.span {((1 : A), (0 : A))}) (r, s)).restrictScalars A) ∘ₗ
      ((prodQuotFstEquiv A).symm : A →ₗ[A] _) = LinearMap.lsmul A A s := by
    refine LinearMap.ext fun y ↦ ?_
    change prodQuotFstEquiv A (mulModMap _ (r, s) (Submodule.Quotient.mk (0, y))) = s * y
    rw [mulModMap_mk]
    rfl
  rw [hconj, det_lsmul_self]

/-- Multiplication by `(r, s)` on `(A × A) ⧸ (0 × A)` has `A`-linear determinant `r`. -/
theorem det_mulModMap_prodSnd {A : Type*} [CommRing A] (r s : A) :
    LinearMap.det ((mulModMap (Ideal.span {((0 : A), (1 : A))}) (r, s)).restrictScalars A) = r := by
  rw [← LinearMap.det_conj _ (prodQuotSndEquiv A)]
  have hconj : (prodQuotSndEquiv A : _ →ₗ[A] A) ∘ₗ
      ((mulModMap (Ideal.span {((0 : A), (1 : A))}) (r, s)).restrictScalars A) ∘ₗ
      ((prodQuotSndEquiv A).symm : A →ₗ[A] _) = LinearMap.lsmul A A r := by
    refine LinearMap.ext fun x ↦ ?_
    change prodQuotSndEquiv A (mulModMap _ (r, s) (Submodule.Quotient.mk (x, 0))) = r * x
    rw [mulModMap_mk]
    rfl
  rw [hconj, det_lsmul_self]

/-- Multiplication by `(r, s)` on `(A × A) ⧸ ((A × 0) ⊓ (0 × A))` has `A`-linear determinant
`r * s`. -/
theorem det_mulModMap_prodInf {A : Type*} [CommRing A] (r s : A) :
    LinearMap.det
        ((mulModMap (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))})
          (r, s)).restrictScalars A) = r * s := by
  rw [← LinearMap.det_conj _ (prodQuotInfEquiv A)]
  have hconj : (prodQuotInfEquiv A : _ →ₗ[A] A × A) ∘ₗ
      ((mulModMap (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))})
        (r, s)).restrictScalars A) ∘ₗ
      ((prodQuotInfEquiv A).symm : A × A →ₗ[A] _) =
        (LinearMap.lsmul A A r).prodMap (LinearMap.lsmul A A s) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    change prodQuotInfEquiv A (mulModMap _ (r, s) (Submodule.Quotient.mk (x, y))) = (r * x, s * y)
    rw [mulModMap_mk]
    rfl
  rw [hconj, LinearMap.det_prodMap, det_lsmul_self, det_lsmul_self]

/-- Multiplication by `(r, s)` on the zero quotient `(A × A) ⧸ ((A × 0) ⊔ (0 × A))` has
`A`-linear determinant `1`. -/
theorem det_mulModMap_prodSup {A : Type*} [CommRing A] (r s : A) :
    LinearMap.det
        ((mulModMap (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))})
          (r, s)).restrictScalars A) = 1 := by
  let _ := subsingleton_prodQuotSup A
  exact LinearMap.det_eq_one_of_subsingleton _

/-- For `B = A × A`, `I = A × 0`, `J = 0 × A`, and `b = (r, s)`, the multiplicative determinant
identity specializes to `s * r = (r * s) * 1`. -/
theorem det_mulModMap_prod_mul_eq {A : Type*} [CommRing A] (r s : A) :
    LinearMap.det ((mulModMap (Ideal.span {((1 : A), (0 : A))}) (r, s)).restrictScalars A) *
        LinearMap.det ((mulModMap (Ideal.span {((0 : A), (1 : A))}) (r, s)).restrictScalars A) =
      s * r ∧
    LinearMap.det
        ((mulModMap (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))})
          (r, s)).restrictScalars A) *
      LinearMap.det
        ((mulModMap (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))})
          (r, s)).restrictScalars A) =
      (r * s) * 1 ∧
    s * r = (r * s) * 1 := by
  rw [det_mulModMap_prodFst, det_mulModMap_prodSnd, det_mulModMap_prodInf, det_mulModMap_prodSup]
  exact ⟨rfl, rfl, by ring⟩

/-- For `I = A × 0` in `A × A`, the fiberwise regular-denominator locus of `(r, s)` is `D(s)`. -/
theorem fiberRegDenomLocus_prodFst (A : Type*) [CommRing A] (r s : A) :
    fiberRegDenomLocus A (Ideal.span {((1 : A), (0 : A))}) (r, s) =
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) := by
  let _ := Module.Free.of_equiv (prodQuotFstEquiv A).symm
  let _ := Module.Finite.equiv (prodQuotFstEquiv A).symm
  rw [fiberRegDenomLocus_eq_basicOpen_det A, det_mulModMap_prodFst]

/-- For `J = 0 × A` in `A × A`, the fiberwise regular-denominator locus of `(r, s)` is `D(r)`. -/
theorem fiberRegDenomLocus_prodSnd (A : Type*) [CommRing A] (r s : A) :
    fiberRegDenomLocus A (Ideal.span {((0 : A), (1 : A))}) (r, s) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) := by
  let _ := Module.Free.of_equiv (prodQuotSndEquiv A).symm
  let _ := Module.Finite.equiv (prodQuotSndEquiv A).symm
  rw [fiberRegDenomLocus_eq_basicOpen_det A, det_mulModMap_prodSnd]

/-- For `I ⊓ J = ⊥` in `A × A`, the fiberwise regular-denominator locus of `(r, s)` is
`D(r * s)`. -/
theorem fiberRegDenomLocus_prodInf (A : Type*) [CommRing A] (r s : A) :
    fiberRegDenomLocus A
        (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))}) (r, s) =
      (PrimeSpectrum.basicOpen (r * s) : Set (PrimeSpectrum A)) := by
  let _ := Module.Free.of_equiv (prodQuotInfEquiv A).symm
  let _ := Module.Finite.equiv (prodQuotInfEquiv A).symm
  rw [fiberRegDenomLocus_eq_basicOpen_det A, det_mulModMap_prodInf]

/-- For `I ⊔ J = ⊤` in `A × A`, the fiberwise regular-denominator locus of `(r, s)` is
`Set.univ`. -/
theorem fiberRegDenomLocus_prodSup (A : Type*) [CommRing A] (r s : A) :
    fiberRegDenomLocus A
        (Ideal.span {((1 : A), (0 : A))} ⊔ Ideal.span {((0 : A), (1 : A))}) (r, s) =
      Set.univ := by
  let _ := subsingleton_prodQuotSup A
  rw [fiberRegDenomLocus_eq_basicOpen_det A, det_mulModMap_prodSup, PrimeSpectrum.basicOpen_one,
    TopologicalSpace.Opens.coe_top]

/-- For `B = A × A`, `I = A × 0`, `J = 0 × A`, and `b = (r, s)`, the locus intersection formula
specializes to `U_I(b) ∩ U_J(b) = D(s) ∩ D(r) = D(r * s) ∩ Spec(A)`. -/
theorem fiberRegDenomLocus_prod_inter_eq (A : Type*) [CommRing A] (r s : A) :
    fiberRegDenomLocus A (Ideal.span {((1 : A), (0 : A))}) (r, s) ∩
        fiberRegDenomLocus A (Ideal.span {((0 : A), (1 : A))}) (r, s) =
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ∩ PrimeSpectrum.basicOpen r ∧
    ((PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ∩ PrimeSpectrum.basicOpen r) =
      (PrimeSpectrum.basicOpen (r * s) : Set (PrimeSpectrum A)) ∩ Set.univ := by
  refine ⟨by rw [fiberRegDenomLocus_prodFst, fiberRegDenomLocus_prodSnd], ?_⟩
  rw [Set.inter_univ, ← TopologicalSpace.Opens.coe_inf, ← PrimeSpectrum.basicOpen_mul,
    mul_comm s r]

/-- Diagonal invertibility on fibers: `(r, s)` is fiberwise regular on `A × A` at `p ∈ Spec(A)` if
and only if both `r` and `s` become units in `κ(p)`. -/
theorem mem_fiberRegDenomLocus_prodInf_iff {A : Type*} [CommRing A] (r s : A)
    (p : PrimeSpectrum A) :
    p ∈ fiberRegDenomLocus A
        (Ideal.span {((1 : A), (0 : A))} ⊓ Ideal.span {((0 : A), (1 : A))}) (r, s) ↔
      IsUnit (algebraMap A p.asIdeal.ResidueField r) ∧
        IsUnit (algebraMap A p.asIdeal.ResidueField s) := by
  rw [fiberRegDenomLocus_prodInf, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    p.isPrime.mul_mem_iff_mem_or_mem, not_or, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq, ne_eq,
    Ideal.algebraMap_residueField_eq_zero, Ideal.algebraMap_residueField_eq_zero]

private def ratProdQuotFstEquivSpan :
    ((ℚ × ℚ) ⧸ Ideal.span {((1 : ℚ), (0 : ℚ))}) ≃ₗ[ℚ × ℚ]
      Ideal.span {((0 : ℚ), (1 : ℚ))} where
  toFun := Submodule.liftQ (Ideal.span {((1 : ℚ), (0 : ℚ))})
    ({ toFun := fun p ↦ ⟨(0, p.2), (mem_prodSpanSnd_iff (0, p.2)).mpr rfl⟩
       map_add' := fun _ _ ↦ by ext <;> simp
       map_smul' := fun _ _ ↦ by ext <;> simp } :
      (ℚ × ℚ) →ₗ[ℚ × ℚ] Ideal.span {((0 : ℚ), (1 : ℚ))})
    fun p hp ↦ Subtype.ext (by ext <;> simp [(mem_prodSpanFst_iff p).mp hp])
  invFun x := Submodule.Quotient.mk x.1
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      apply (Submodule.Quotient.eq _).mpr
      change (0, p.2) - p ∈ Ideal.span {((1 : ℚ), (0 : ℚ))}
      simp [mem_prodSpanFst_iff]
  right_inv x := Subtype.ext (Prod.ext ((mem_prodSpanSnd_iff x.1).mp x.2).symm rfl)
  map_add' := map_add _
  map_smul' := map_smul _

private def ratProdQuotSndEquivSpan :
    ((ℚ × ℚ) ⧸ Ideal.span {((0 : ℚ), (1 : ℚ))}) ≃ₗ[ℚ × ℚ]
      Ideal.span {((1 : ℚ), (0 : ℚ))} where
  toFun := Submodule.liftQ (Ideal.span {((0 : ℚ), (1 : ℚ))})
    ({ toFun := fun p ↦ ⟨(p.1, 0), (mem_prodSpanFst_iff (p.1, 0)).mpr rfl⟩
       map_add' := fun _ _ ↦ by ext <;> simp
       map_smul' := fun _ _ ↦ by ext <;> simp } :
      (ℚ × ℚ) →ₗ[ℚ × ℚ] Ideal.span {((1 : ℚ), (0 : ℚ))})
    fun p hp ↦ Subtype.ext (by ext <;> simp [(mem_prodSpanSnd_iff p).mp hp])
  invFun x := Submodule.Quotient.mk x.1
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      apply (Submodule.Quotient.eq _).mpr
      change (p.1, 0) - p ∈ Ideal.span {((0 : ℚ), (1 : ℚ))}
      simp [mem_prodSpanSnd_iff]
  right_inv x := Subtype.ext (Prod.ext rfl ((mem_prodSpanFst_iff x.1).mp x.2).symm)
  map_add' := map_add _
  map_smul' := map_smul _

/-- Non-free finite locally free witness over `A = B = ℚ × ℚ`: for `I = ℚ × 0` and `J = 0 × ℚ`,
all four quotients `B ⧸ I`, `B ⧸ J`, `B ⧸ (I ⊓ J)`, and `B ⧸ (I ⊔ J)` are finite projective over
`ℚ × ℚ`, `B ⧸ I` and `B ⧸ J` are genuinely not free over `ℚ × ℚ`, and the fiberwise locus formula
`U_I(b) ∩ U_J(b) = U_{I ⊓ J}(b) ∩ U_{I ⊔ J}(b)` holds for every `b : ℚ × ℚ`. -/
theorem ratProdSelfQuot_nonFree_projective_witness (b : ℚ × ℚ) :
    let I : Ideal (ℚ × ℚ) := Ideal.span {((1 : ℚ), (0 : ℚ))}
    let J : Ideal (ℚ × ℚ) := Ideal.span {((0 : ℚ), (1 : ℚ))}
    Module.Finite (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) ∧ Module.Projective (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) ∧
      ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) ∧
    Module.Finite (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) ∧ Module.Projective (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) ∧
      ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) ∧
    fiberRegDenomLocus (ℚ × ℚ) I b ∩ fiberRegDenomLocus (ℚ × ℚ) J b =
      fiberRegDenomLocus (ℚ × ℚ) (I ⊓ J) b ∩ fiberRegDenomLocus (ℚ × ℚ) (I ⊔ J) b := by
  intro I J
  let _ := LinearMap.instModuleProjectiveSpanOneZeroRatProd
  have hIfin : Module.Finite (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) :=
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  have hIproj : Module.Projective (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) :=
    Module.Projective.of_equiv ratProdQuotFstEquivSpan.symm
  have hInotFree : ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ I) := fun hfree ↦
    LinearMap.not_free_span_zero_one_ratProd (Module.Free.of_equiv ratProdQuotFstEquivSpan)
  have hJfin : Module.Finite (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) :=
    Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
  have hJproj : Module.Projective (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) :=
    Module.Projective.of_equiv ratProdQuotSndEquivSpan.symm
  have hJnotFree : ¬ Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ J) := fun hfree ↦
    LinearMap.not_free_span_one_zero_ratProd (Module.Free.of_equiv ratProdQuotSndEquivSpan)
  have hInfFin : Module.Finite (ℚ × ℚ) ((ℚ × ℚ) ⧸ (I ⊓ J)) :=
    Module.Finite.of_surjective (Submodule.mkQ (I ⊓ J)) (Submodule.mkQ_surjective (I ⊓ J))
  have hInfFree : Module.Free (ℚ × ℚ) ((ℚ × ℚ) ⧸ (I ⊓ J)) :=
    Module.Free.of_equiv (Submodule.quotEquivOfEqBot (I ⊓ J) (prodSpanFst_inf_prodSpanSnd ℚ)).symm
  let _ := subsingleton_prodQuotSup ℚ
  exact ⟨hIfin, hIproj, hInotFree, hJfin, hJproj, hJnotFree,
    fiberRegDenomLocus_inter_eq (ℚ × ℚ) I J b⟩

end

end ProductAlgebraExample

end Papers.arxiv_2608_21102
