module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy Ionin, Artem Semidetnov, "An
   explicit non-elementary matrix over a bivariate Laurent polynomial ring", arXiv:2609.04275,
   https://arxiv.org/abs/2609.04275. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_04275/README.md.
-/

public import Papers.arxiv_2609_04275.Defs

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Valuation Subring, Matrix Group Intersections, and the Amalgam Criterion

This module formalizes the valuation-theoretic and amalgamated-product lemmas of Section 3 of
Vasiliy Ionin and Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent
polynomial ring* (`arXiv:2609.04275`, distributed under CC0 1.0):

1. **DVR structure of the bivariate Gauss valuation ring `O`**:
   `bivariateValuationSubring_isDiscreteValuationRing`, `bivariateValUniformizer`,
   `irreducible_bivariateValUniformizer`, and the diagonal-matrix bridge
   `uniformizerDiagGL_bivariateValUniformizer_eq`.
2. **Ring and matrix group intersections (`lem:intersections`, `lem:group-intersections`)**:
   `bivariateValuation_inter_range`, `pi_mul_bivariateValuation_inter_range`,
   `sl2_range_inf_dvrIntegralSubgroup`, and `sl2_range_inf_dvrConjSubgroup`.
3. **Amalgam exclusion criterion (`lem:amalgam`, `prop:amalgam-criterion`)**:
   `amalgam_conj_notMem_sup_inf`, `bivariate_amalgam_criterion`, together with the factor
   membership and non-membership results `bivariateFactorA_mem_dvrIntegralSubgroup`,
   `bivariateFactorB_mem_dvrConjSubgroup`, and `bivariateFactorB_notMem_dvrIntegralSubgroup`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_04275`.

* `bivariateValuationSubring_isDiscreteValuationRing`, `bivariateValUniformizer`,
  `irreducible_bivariateValUniformizer`, `uniformizerDiagGL_bivariateValUniformizer_eq`:
  DVR and uniformizer properties for the valuation subring `O ⊂ K` of the bivariate Gauss
  valuation.
* `mem_dvrIntegralSubgroup_bivariateValuationSubring_iff`:
  entrywise `O`-membership characterization of `SL_2(O) ≤ SL_2(K)`.
* `bivariateValuation_inter_range`, `pi_mul_bivariateValuation_inter_range`:
  intersections `O ∩ R = A[X±1,Y±1]` and `π O ∩ A[X±1,Y±1] = π A[X±1,Y±1]`.
* `sl2_range_inf_dvrIntegralSubgroup`, `sl2_range_inf_dvrConjSubgroup`:
  intersections `SL_2(R) ∩ SL_2(O) = SL_2(A[X±1,Y±1])` and
  `SL_2(R) ∩ SL_2(O)^d = SL_2(A[X±1,Y±1])^d`.
* `amalgam_conj_notMem_sup_inf`, `bivariate_amalgam_criterion`:
  amalgamated free product non-membership criterion for conjugates `a * b * a⁻¹`.
* `bivariateFactorA_mem_dvrIntegralSubgroup`, `bivariateFactorB_mem_dvrConjSubgroup`,
  `bivariateFactorB_notMem_dvrIntegralSubgroup`:
  verification that `a ∈ SL_2(O)`, `b ∈ SL_2(O)^d`, and `b ∉ SL_2(O)`.

## Source correspondence

* `SL2vsE2.tex` (`arXiv:2609.04275`):
  - Section `\label{sec:proof}` (`\mathcal{O}` DVR property):
    `bivariateValuationSubring_isDiscreteValuationRing`, `bivariateValUniformizer`,
    `irreducible_bivariateValUniformizer`.
  - Lemma `\label{lem:intersections}`: `bivariateValuation_inter_range`,
    `pi_mul_bivariateValuation_inter_range`.
  - Lemma `\label{lem:group-intersections}`: `sl2_range_inf_dvrIntegralSubgroup`,
    `sl2_range_inf_dvrConjSubgroup`.
  - Lemma `\label{lem:amalgam}`: `amalgam_conj_notMem_sup_inf`.
  - Proposition `\label{prop:amalgam-criterion}`: `bivariate_amalgam_criterion`.
  - Proof of Theorem `\label{thm:main}` (factor memberships):
    `bivariateFactorA_mem_dvrIntegralSubgroup`, `bivariateFactorB_mem_dvrConjSubgroup`,
    `bivariateFactorB_notMem_dvrIntegralSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04275

open Matrix LaurentPolynomial PaperLib.LaurentPolynomial Matrix.SpecialLinearGroup
open scoped LaurentPolynomial Pointwise WithZero

section ValuationSubring

private lemma valuation_algebraMap_uniformizer
    {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F π) =
      WithZero.exp (-1 : ℤ) := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq]

/-- The valuation subring `O` of the bivariate fraction-field Gauss valuation on `K` is a discrete
valuation ring. -/
theorem bivariateValuationSubring_isDiscreteValuationRing
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    IsDiscreteValuationRing
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring :=
  bivariateFracGaussValuation_valuationSubring_isDiscreteValuationRing
    dvrValuation_supp_eq_bot K (IsDedekindDomain.HeightOneSpectrum.valuation_surjective F _)

/-- The uniformizer `π` viewed inside the valuation subring `O` of the bivariate Gauss valuation
on `K`. -/
noncomputable def bivariateValUniformizer
    {A : Type*} (F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (K : Type*) [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      dvrValuation_supp_eq_bot K).valuationSubring :=
  ⟨algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateC (algebraMap A F π)), by
    rw [Valuation.mem_valuationSubring_iff, bivariateFracGaussValuation_bivariateC,
      valuation_algebraMap_uniformizer hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide⟩

@[simp, grind =]
theorem coe_bivariateValUniformizer
    {A : Type*} (F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (K : Type*) [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    ((bivariateValUniformizer F hπ K :
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring) : K) =
      algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateC (algebraMap A F π)) := by
  rfl

/-- `bivariateValUniformizer F hπ K` is an irreducible element (uniformizer) of the discrete
valuation ring `O`. -/
theorem irreducible_bivariateValUniformizer
    {A : Type*} (F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (K : Type*) [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    Irreducible (bivariateValUniformizer F hπ K) := by
  let _ : IsDiscreteValuationRing
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring :=
    bivariateValuationSubring_isDiscreteValuationRing
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  obtain ⟨hmem, hmax⟩ := maximalIdeal_valuationSubring_bivariateFracGaussValuation_eq_span
    (v := (IsDiscreteValuationRing.maximalIdeal A).valuation F) dvrValuation_supp_eq_bot K
    (valuation_algebraMap_uniformizer hπ)
  simpa only [bivariateValUniformizer] using hmax

/-- `uniformizerDiagGL K (irreducible_bivariateValUniformizer F hπ K).ne_zero` agrees with
`diag(π, 1)` constructed from `bivariateUniformizerUnit F hπ`. -/
theorem uniformizerDiagGL_bivariateValUniformizer_eq
    {A : Type*} (F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (K : Type*) [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    uniformizerDiagGL K (irreducible_bivariateValUniformizer F hπ K).ne_zero =
      TauCeti.diagGL
        (Fin.cases (Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
          (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom (bivariateUniformizerUnit F hπ))
          (fun _ : Fin 1 ↦ (1 : Kˣ))) := by
  rw [uniformizerDiagGL_def]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  apply Units.ext
  simp only [Fin.cases_zero, Units.val_mk0, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, RingHom.comp_apply, coe_bivariateUniformizerUnit]
  exact coe_bivariateValUniformizer F hπ K

/-- An element of `SL_2(K)` belongs to `dvrIntegralSubgroup O K` if and only if all of its matrix
entries belong to `O`. -/
theorem mem_dvrIntegralSubgroup_bivariateValuationSubring_iff
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {g : SpecialLinearGroup (Fin 2) K} :
    g ∈ dvrIntegralSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K ↔
      ∀ i j : Fin 2, g i j ∈
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring := by
  let O :=
    (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      dvrValuation_supp_eq_bot K).valuationSubring
  rw [mem_dvrIntegralSubgroup_iff_exists]
  constructor
  · rintro ⟨g₀, rfl⟩ i j
    exact (g₀ i j).2
  · intro h
    let M : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j ↦ ⟨g i j, h i j⟩
    have hM : (algebraMap O K).mapMatrix M = (g : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      rfl
    have hdet : M.det = 1 := Subtype.val_injective <| by
      change algebraMap O K M.det = algebraMap O K 1
      rw [(algebraMap O K).map_det M, hM, g.det_coe, _root_.map_one]
    exact ⟨⟨M, hdet⟩, Subtype.ext hM⟩

end ValuationSubring

section Intersections

/-- Lemma `lem:intersections`, first equality: `O ∩ R = A[X±1,Y±1]` inside `K`. -/
theorem bivariateValuation_inter_range
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    ((bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring : Set K) ∩
        (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).range =
      Set.range (fun f : (A[T;T⁻¹])[T;T⁻¹] ↦
        algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateMap (algebraMap A F) f)) :=
  valuationSubring_bivariateFracGaussValuation_inter_range K

/-- Lemma `lem:intersections`, second equality: `π O ∩ A[X±1,Y±1] = π A[X±1,Y±1]` inside `K`. -/
theorem pi_mul_bivariateValuation_inter_range
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    ((fun x : K ↦ algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateC (algebraMap A F π)) * x) ''
        ((bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring : Set K)) ∩
        Set.range (fun f : (A[T;T⁻¹])[T;T⁻¹] ↦
          algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateMap (algebraMap A F) f)) =
      Set.range (fun f : (A[T;T⁻¹])[T;T⁻¹] ↦
        algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (bivariateMap (algebraMap A F) (bivariateC π * f))) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨hyO, f, rfl⟩
    obtain ⟨g, hg⟩ := (pi_mul_valuationSubring_bivariate_inter_iff K hπ f).mp hyO
    exact ⟨g, by rw [hg]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(pi_mul_valuationSubring_bivariate_inter_iff K hπ (bivariateC π * g)).mpr ⟨g, rfl⟩,
      bivariateC π * g, rfl⟩

/-- Lemma `lem:group-intersections`, first equality:
`SL_2(R) ∩ SL_2(O) = SL_2(A[X±1,Y±1])` inside `SL_2(K)`. -/
theorem sl2_range_inf_dvrIntegralSubgroup
    {A F : Type*} (K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    (SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range ⊓
      dvrIntegralSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K =
      (SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range := by
  let ι : (F[T;T⁻¹])[T;T⁻¹] →+* K := algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K
  let φ : (A[T;T⁻¹])[T;T⁻¹] →+* (F[T;T⁻¹])[T;T⁻¹] := bivariateMap (algebraMap A F)
  let O :=
    (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      dvrValuation_supp_eq_bot K).valuationSubring
  ext g
  constructor
  · rintro ⟨⟨h, rfl⟩, hgO⟩
    have hmem : ∀ i j : Fin 2, ∃ a : (A[T;T⁻¹])[T;T⁻¹], φ a = h i j := by
      intro i j
      have hij : ι (h i j) ∈ (O : Set K) ∩ ι.range :=
        ⟨mem_dvrIntegralSubgroup_bivariateValuationSubring_iff.mp hgO i j, ⟨h i j, rfl⟩⟩
      rw [bivariateValuation_inter_range] at hij
      rcases hij with ⟨a, ha⟩
      exact ⟨a, IsFractionRing.injective ((F[T;T⁻¹])[T;T⁻¹]) K ha⟩
    classical
    choose a ha using hmem
    let M : Matrix (Fin 2) (Fin 2) (A[T;T⁻¹])[T;T⁻¹] := Matrix.of a
    have hM : φ.mapMatrix M = (h : Matrix (Fin 2) (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])) :=
      Matrix.ext fun i j ↦ ha i j
    have hdet : M.det = 1 :=
      bivariateMap_injective (IsFractionRing.injective A F) <| by
        change φ M.det = φ 1
        rw [φ.map_det M, hM, h.det_coe, _root_.map_one]
    refine ⟨⟨M, hdet⟩, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    change ι (φ (a i j)) = ι (h i j)
    rw [ha i j]
  · rintro ⟨g₀, rfl⟩
    refine ⟨⟨SpecialLinearGroup.map φ g₀, Subtype.ext (Matrix.ext fun _ _ ↦ rfl)⟩, ?_⟩
    change SpecialLinearGroup.map (ι.comp φ) g₀ ∈ dvrIntegralSubgroup O K
    rw [mem_dvrIntegralSubgroup_bivariateValuationSubring_iff]
    intro i j
    change algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K (φ (g₀ i j)) ∈ O
    exact (algebraMap_mem_valuationSubring_bivariateFracGaussValuation_iff K _).mpr ⟨g₀ i j, rfl⟩

/-- Lemma `lem:group-intersections`, second equality:
`SL_2(R) ∩ SL_2(O)^d = SL_2(A[X±1,Y±1])^d` inside `SL_2(K)`. -/
theorem sl2_range_inf_dvrConjSubgroup
    {A F : Type*} (K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    (SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range ⊓
      dvrConjSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K
        (irreducible_bivariateValUniformizer F hπ K).ne_zero =
      ((SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range).map
          (conjGL (TauCeti.diagGL
            (Fin.cases (Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
              (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom
                (bivariateUniformizerUnit F hπ))
              (fun _ : Fin 1 ↦ (1 : Kˣ))))⁻¹).toMonoidHom := by
  let ι : (F[T;T⁻¹])[T;T⁻¹] →+* K := algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K
  let O :=
    (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      dvrValuation_supp_eq_bot K).valuationSubring
  let dR : GL (Fin 2) ((F[T;T⁻¹])[T;T⁻¹]) :=
    TauCeti.diagGL
      (Fin.cases (Units.map (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹]).toMonoidHom
        (bivariateUniformizerUnit F hπ)) (fun _ : Fin 1 ↦ (1 : ((F[T;T⁻¹])[T;T⁻¹])ˣ)))
  let dK : GL (Fin 2) K := uniformizerDiagGL K (irreducible_bivariateValUniformizer F hπ K).ne_zero
  have hdK : dK = Matrix.GeneralLinearGroup.map ι dR := by
    rw [show dK = uniformizerDiagGL K (irreducible_bivariateValUniformizer F hπ K).ne_zero from rfl,
      uniformizerDiagGL_bivariateValUniformizer_eq, TauCeti.map_diagGL]
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ ↦ by ext; simp) i
    exact Units.ext rfl
  have hrange_conj :
      (SpecialLinearGroup.map ι).range.map (conjGL dK⁻¹).toMonoidHom =
        (SpecialLinearGroup.map ι).range := by
    ext g
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨conjGL dR⁻¹ h, ?_⟩
      change SpecialLinearGroup.map ι (conjGL dR⁻¹ h) = conjGL dK⁻¹ (SpecialLinearGroup.map ι h)
      rw [conjGL_map, _root_.map_inv, ← hdK]
    · rintro ⟨h, rfl⟩
      refine ⟨SpecialLinearGroup.map ι (conjGL dR h), ⟨conjGL dR h, rfl⟩, ?_⟩
      change conjGL dK⁻¹ (SpecialLinearGroup.map ι (conjGL dR h)) = SpecialLinearGroup.map ι h
      rw [conjGL_map, hdK, ← conjGL_mul, inv_mul_cancel]
      exact Subtype.ext (by simp [coe_conjGL])
  have hinf :
      (SpecialLinearGroup.map ι).range ⊓ dvrConjSubgroup O K
          (irreducible_bivariateValUniformizer F hπ K).ne_zero =
        ((SpecialLinearGroup.map ι).range ⊓ dvrIntegralSubgroup O K).map
          (conjGL dK⁻¹).toMonoidHom := by
    rw [Subgroup.map_inf_eq _ _ _ (conjGL dK⁻¹).injective, hrange_conj, ← dvrConjSubgroup_def]
  rw [hinf, sl2_range_inf_dvrIntegralSubgroup]
  simp only [dK, uniformizerDiagGL_bivariateValUniformizer_eq]

end Intersections

section AmalgamCriterion

universe u

/-- Lemma `lem:amalgam`: if `G` is the amalgamated free product of `G₀` and `G₁` over `U`,
`H ≤ G`, `a ∈ G₀ \ (H * G₁)`, and `b ∈ G₁ \ U`, then `a * b * a⁻¹ ∉ ⟨H ∩ G₀, H ∩ G₁⟩`. -/
theorem amalgam_conj_notMem_sup_inf
    {G : Type u} [Group G] {G₀ G₁ U : Subgroup G}
    (hUG₀ : U ≤ G₀) (hUG₁ : U ≤ G₁)
    (hp : Group.IsPushoutSquare.{u} (Subgroup.inclusion hUG₀) (Subgroup.inclusion hUG₁)
      G₀.subtype G₁.subtype)
    (H : Subgroup G) {a b : G} (ha₀ : a ∈ G₀) (hb₁ : b ∈ G₁)
    (ha : a ∉ (H : Set G) * (G₁ : Set G)) (hb : b ∉ U) :
    a * b * a⁻¹ ∉ (H ⊓ G₀) ⊔ (H ⊓ G₁) := by
  refine hp.subgroup_conj_notMem_sup_inf_of_notMem_mul H ha₀ hb₁ ha ?_
  rintro ⟨x, hx⟩
  exact hb (hx ▸ x.2)

/-- Proposition `prop:amalgam-criterion`: for `a ∈ SL_2(O)` and `b ∈ SL_2(O)^d` satisfying
`a ∉ SL_2(R) * SL_2(O)^d` and `b ∉ SL_2(O)`, one has
`a * b * a⁻¹ ∉ ⟨SL_2(A[X±1,Y±1]), SL_2(A[X±1,Y±1])^d⟩`. -/
theorem bivariate_amalgam_criterion
    {A F : Type*} {K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) {a b : SpecialLinearGroup (Fin 2) K}
    (haO : a ∈ dvrIntegralSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K)
    (hbOd : b ∈ dvrConjSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K
      (irreducible_bivariateValUniformizer F hπ K).ne_zero)
    (ha : a ∉ ((SpecialLinearGroup.map (n := Fin 2)
        (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range : Set (SpecialLinearGroup (Fin 2) K)) *
      (dvrConjSubgroup
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring K
        (irreducible_bivariateValUniformizer F hπ K).ne_zero :
        Set (SpecialLinearGroup (Fin 2) K)))
    (hb : b ∉ dvrIntegralSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K) :
    a * b * a⁻¹ ∉
      (SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range ⊔
      ((SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range).map
          (conjGL (TauCeti.diagGL
            (Fin.cases (Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
              (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom
                (bivariateUniformizerUnit F hπ))
              (fun _ : Fin 1 ↦ (1 : Kˣ))))⁻¹).toMonoidHom := by
  let _ : IsDiscreteValuationRing
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring :=
    bivariateValuationSubring_isDiscreteValuationRing
  rw [← sl2_range_inf_dvrConjSubgroup (F := F) K hπ, ← sl2_range_inf_dvrIntegralSubgroup (F := F) K]
  exact amalgam_conj_notMem_sup_inf inf_le_left inf_le_right
    (serre_isPushoutSquare_sl2_dvr (irreducible_bivariateValUniformizer F hπ K))
    (SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)).range haO hbOd ha
    (fun hmem ↦ hb hmem.1)

/-- The first factorization factor `a = e₂₁((X - 1) / (Y - 1))` belongs to `SL_2(O)`. -/
theorem bivariateFactorA_mem_dvrIntegralSubgroup
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFactorA F K ∈ dvrIntegralSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K := by
  rw [mem_dvrIntegralSubgroup_bivariateValuationSubring_iff]
  intro i j
  rw [Valuation.mem_valuationSubring_iff]
  fin_cases i <;> fin_cases j <;> simp

/-- The second factorization factor `b = e₁₂(π⁻¹ (Y - 1)^2)` belongs to `SL_2(O)^d`. -/
theorem bivariateFactorB_mem_dvrConjSubgroup
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    bivariateFactorB (bivariateUniformizerUnit F hπ) K ∈ dvrConjSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K
      (irreducible_bivariateValUniformizer F hπ K).ne_zero := by
  rw [mem_dvrConjSubgroup_iff_conjGL, uniformizerDiagGL_bivariateValUniformizer_eq,
    conjGL_diagGL_bivariateFactorB, mem_dvrIntegralSubgroup_bivariateValuationSubring_iff]
  intro i j
  rw [Valuation.mem_valuationSubring_iff, map_transvection]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp [transvection_coe]
  · have h01 : transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
        (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K ((varY F - 1) ^ 2)) 0 1 =
        algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K ((varY F - 1) ^ 2) := by
      simp [transvection_coe]
    rw [h01, bivariateFracGaussValuation_algebraMap, map_pow,
      bivariateGaussValuation_varY_sub_one, one_pow]
  · simp [transvection_coe]
  · simp [transvection_coe]

/-- The second factorization factor `b = e₁₂(π⁻¹ (Y - 1)^2)` does not belong to `SL_2(O)`, since
its `(0, 1)`-entry has valuation `WithZero.exp (1 : ℤ) > 1`. -/
theorem bivariateFactorB_notMem_dvrIntegralSubgroup
    {A F K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    bivariateFactorB (bivariateUniformizerUnit F hπ) K ∉ dvrIntegralSubgroup
      (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring K := by
  rw [mem_dvrIntegralSubgroup_bivariateValuationSubring_iff]
  intro hmem
  have hle :
      bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K (bivariateFactorB (bivariateUniformizerUnit F hπ) K 0 1) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).mp (hmem 0 1)
  rw [bivariateFracGaussValuation_bivariateFactorB_uniformizer_zero_one hπ K,
    ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  omega

end AmalgamCriterion

end Papers.arxiv_2609_04275
