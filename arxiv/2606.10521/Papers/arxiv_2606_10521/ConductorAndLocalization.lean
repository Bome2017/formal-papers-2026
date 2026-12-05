module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Digambar Patil, "Unique
   decomposition of orders", arXiv:2606.10521 (v1), https://arxiv.org/abs/2606.10521. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Defs
public import PaperLib.RingTheory.DedekindDomain.OverringTransfer
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Papers.arxiv_2606_10521.OstrowskiOverrings
public import Papers.arxiv_2606_10521.SubringsAndDedekind
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Structure
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.Ideal.Quotient.Semilocal

/-!
# Covering Primes, Singular Locus, and Conductors of Subrings and Orders

Formalization of Section 3, Part 1 (lines 337–475 of `Part1-FTO.tex`, `arXiv:2606.10521v1`).
All declarations live inside `namespace Papers.arxiv_2606_10521`.

## Main declarations

- **Covering & fibers**: `under_integralClosure_surjective`, `primeFiber`, `primeFiberOK`,
  `primeFiberEquivPrimeFiberOK`, `mem_primeFiberOK_iff_localSubringAt_le`.
- **Colon & conductor**: `colonSubmodule`, `subringConductor`, `subringConductorContraction`,
  `isIntegrallyClosed_localizationAtPrime_iff`,
  `mem_subringConductorContraction_iff_forall_mem_inv_mul`,
  `comap_integralClosureEquiv_conductor`.
- **Order `R ∩ 𝓞 K`**: `interRingOfIntegers`, `conductor_interRingOfIntegers_eq`,
  `map_conductor_interRingOfIntegers_eq`, `conductor_interRingOfIntegers_mul_subring_eq`,
  `quotientConductorEquiv`, `quotientIntegralClosureEquiv`,
  `natCard_quotient_integralClosure_eq_index`.
- **Singular locus & DVR criterion**: `singularPrimes`,
  `isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le`,
  `finite_singularPrimes`, `singularPrimesFinset`,
  `mem_singularPrimes_iff_exists_localSubringAt_lt`,
  `subsingleton_primeFiber_of_notMem_singularPrimes`, `erratum_conductor_dvr_counterexample`.
- **Conductor localization**: `subringConductorContraction_localization_eq`,
  `subringConductor_localization_eq`, `subringConductor_localization_eq_of_numberField`.

## Source correspondence

- `\label{coveringlemma}` (338–359): `under_integralClosure_surjective`, `primeFiber`,
  `primeFiberOK`, `mem_primeFiberOK_iff_localSubringAt_le`.
- `S(R)` (360–374): `singularPrimes`, `finite_singularPrimes`, `singularPrimesFinset`,
  `mem_singularPrimes_iff_exists_localSubringAt_lt`,
  `subsingleton_primeFiber_of_notMem_singularPrimes`.
- Colon & `\label{conductor}` (375–421): `colonSubmodule`, `subringConductor`,
  `subringConductorContraction`, `map_subringConductor_eq_colonSubmodule`,
  `isIntegrallyClosed_localizationAtPrime_iff`,
  `isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le`,
  `erratum_conductor_dvr_counterexample`.
- `\label{conductorlocalization}` (423–440): `subringConductorContraction_localization_eq`,
  `subringConductor_localization_eq`, `subringConductor_localization_eq_of_numberField`.
- `\label{conductorOK}` (441–475): `interRingOfIntegers`, `conductor_interRingOfIntegers_eq`,
  `map_conductor_interRingOfIntegers_eq`, `conductor_interRingOfIntegers_mul_subring_eq`,
  `quotientConductorEquiv`, `quotientIntegralClosureEquiv`.

## Formalization Notes

- Proposition `\label{conductor}` (line 419 of `Part1-FTO.tex`, `arXiv:2606.10521v1`) writes
  `c_R \in \rho` for `c_R \cap R \not\le \rho` and states "`R_\rho` is a DVR iff
  `c_R \subseteq \rho`", omitting the negation (`c_R \cap R \not\le \rho`). Both directions fail
  for `R = \mathbb{Z}[2i]` in `K = \mathbb{Q}(i)` (`erratum_conductor_dvr_counterexample`);
  the repaired equivalence is
  `isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le`.
-/

@[expose] public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField nonZeroDivisors Pointwise

private def subalgebraEquivToSubring {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (A : Subalgebra R K) : A ≃+* A.toSubring where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

section CoveringAndFibers

section FiberDefs
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]

/-- The fiber `\overline{ρ}` of nonzero prime ideals of `integralClosure R K` contracting to `ρ`. -/
def primeFiber (ρ : HeightOneSpectrum R) : Set (HeightOneSpectrum (integralClosure R K)) :=
  HeightOneSpectrum.primesAbove R (integralClosure R K) {ρ}

/-- Definitional characterization of `primeFiber`. -/
lemma primeFiber_def (ρ : HeightOneSpectrum R) :
    primeFiber R K ρ = HeightOneSpectrum.primesAbove R (integralClosure R K) {ρ} := rfl
variable {R K}

@[simp, grind =] lemma mem_primeFiber_iff {ρ : HeightOneSpectrum R}
    {w : HeightOneSpectrum (integralClosure R K)} : w ∈ primeFiber R K ρ ↔ w.under R = ρ := by
  rw [primeFiber_def, HeightOneSpectrum.mem_primesAbove_iff, Set.mem_singleton_iff]

/-- Distinct nonzero primes of `R` have disjoint fibers in
`HeightOneSpectrum (integralClosure R K)`. -/
theorem pairwiseDisjoint_primeFiber :
    (Set.univ : Set (HeightOneSpectrum R)).PairwiseDisjoint (primeFiber R K) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne ((mem_primeFiber_iff.mp hw₁).symm.trans (mem_primeFiber_iff.mp hw₂))

variable (R K) in
/-- The fibers `primeFiber R K ρ` cover all of `HeightOneSpectrum (integralClosure R K)`. -/
theorem iUnion_primeFiber : (⋃ ρ : HeightOneSpectrum R, primeFiber R K ρ) = Set.univ :=
  Set.ext fun w ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ Set.mem_iUnion.mpr ⟨w.under R, mem_primeFiber_iff.mpr rfl⟩⟩
end FiberDefs

section Covering
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Covering Lemma**: contraction `HeightOneSpectrum.under R` on `integralClosure R K` is
surjective. -/
theorem under_integralClosure_surjective :
    Function.Surjective (HeightOneSpectrum.under R :
      HeightOneSpectrum (integralClosure R K) → HeightOneSpectrum R) :=
  have : FaithfulSMul R (integralClosure R K) :=
    FaithfulSMul.of_field_isFractionRing R (integralClosure R K) K K
  HeightOneSpectrum.under_surjective R (integralClosure R K)

variable {R K}

/-- Every `primeFiber R K ρ` is nonempty by `under_integralClosure_surjective`. -/
theorem primeFiber_nonempty (ρ : HeightOneSpectrum R) : (primeFiber R K ρ).Nonempty :=
  let ⟨w, hw⟩ := under_integralClosure_surjective R K ρ; ⟨w, mem_primeFiber_iff.mpr hw⟩
end Covering

/-- `(integralClosure ℤ K).toSubring ≤ (integralClosure R K).toSubring` for `R : Subring K`. -/
theorem ringOfIntegers_le_integralClosure_subring {K : Type*} [Field K] (R : Subring K) :
    (integralClosure ℤ K).toSubring ≤ (integralClosure R K).toSubring := fun _ ⟨p, hpm, hp⟩ ↦ by
  refine ⟨p.map (Int.castRingHom R), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map, show (algebraMap R K).comp (Int.castRingHom R) = algebraMap ℤ K from
    RingHom.ext_int _ _]; exact hp

section NumberFieldFibers
variable {K : Type*} [Field K] [NumberField K]

/-- `K` is the fraction field of `(integralClosure R K).toSubring` for any subring `R ≤ K`. -/
scoped instance instIsFractionRingIntegralClosureSubring (R : Subring K) :
    IsFractionRing (integralClosure R K).toSubring K :=
  IsFractionRing.of_field _ K fun z ↦
    let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
    ⟨⟨(a : K), ringOfIntegers_le_integralClosure_subring R a.2⟩,
      ⟨(b : K), ringOfIntegers_le_integralClosure_subring R b.2⟩, hab.symm⟩

/-- `(integralClosure R K).toSubring` is a Dedekind domain for any subring `R ≤ K`. -/
scoped instance instIsDedekindDomainIntegralClosureSubring (R : Subring K) :
    IsDedekindDomain (integralClosure R K).toSubring :=
  (isDedekindDomain_subring_iff_ringOfIntegers_le _).mpr
    (ringOfIntegers_le_integralClosure_subring R)

/-- Image of `primeFiber R K ρ` in `HeightOneSpectrum (𝓞 K)`. -/
noncomputable def primeFiberOK (R : Subring K)
    (ρ : HeightOneSpectrum R) : Set (HeightOneSpectrum (𝓞 K)) :=
  underRingOfIntegers (integralClosure R K).toSubring '' primeFiber R K ρ

/-- Definitional characterization of `primeFiberOK`. -/
lemma primeFiberOK_def (R : Subring K) (ρ : HeightOneSpectrum R) :
    primeFiberOK R ρ =
      underRingOfIntegers (integralClosure R K).toSubring '' primeFiber R K ρ := rfl

/-- `underRingOfIntegers` restricts to a bijection `primeFiber R K ρ ≃ primeFiberOK R ρ`. -/
noncomputable def primeFiberEquivPrimeFiberOK (R : Subring K)
    (ρ : HeightOneSpectrum R) : primeFiber R K ρ ≃ primeFiberOK R ρ :=
  Equiv.Set.image (underRingOfIntegers (integralClosure R K).toSubring)
    (primeFiber R K ρ) (under_ringOfIntegers_injective (integralClosure R K).toSubring)

@[simp, grind =] lemma coe_primeFiberEquivPrimeFiberOK_apply (R : Subring K)
    (ρ : HeightOneSpectrum R) (w : primeFiber R K ρ) :
    (primeFiberEquivPrimeFiberOK R ρ w : HeightOneSpectrum (𝓞 K)) =
      underRingOfIntegers (integralClosure R K).toSubring w.1 := rfl

/-- Every `primeFiberOK R ρ` is nonempty. -/
theorem primeFiberOK_nonempty (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : (primeFiberOK R ρ).Nonempty := (primeFiber_nonempty ρ).image _

/-- Every `primeFiberOK R ρ` is finite. -/
theorem primeFiberOK_finite (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : (primeFiberOK R ρ).Finite :=
  let _ : IsDedekindDomain (integralClosure R K) :=
    isDedekindDomain_integralClosure_of_isFractionRing R
  have : FaithfulSMul R (integralClosure R K) :=
    FaithfulSMul.of_field_isFractionRing R (integralClosure R K) K K
  (HeightOneSpectrum.primesAbove_finite R (integralClosure R K) (Set.finite_singleton ρ)).image _

/-- Distinct nonzero prime ideals of `R` have disjoint `𝓞 K`-prime fibers `primeFiberOK R ρ`. -/
theorem pairwiseDisjoint_primeFiberOK (R : Subring K) :
    (Set.univ : Set (HeightOneSpectrum R)).PairwiseDisjoint (primeFiberOK R) :=
  fun _ _ _ _ hne ↦ Set.disjoint_image_of_injective
    (under_ringOfIntegers_injective (integralClosure R K).toSubring)
    (pairwiseDisjoint_primeFiber (by trivial) (by trivial) hne)

/-- The `𝓞 K`-prime fibers `primeFiberOK R ρ` partition `primesOfOverring (integralClosure R K)`. -/
theorem iUnion_primeFiberOK (R : Subring K) :
    (⋃ ρ : HeightOneSpectrum R, primeFiberOK R ρ) =
      primesOfOverring (integralClosure R K).toSubring := by
  simp_rw [primeFiberOK_def]
  rw [← Set.image_iUnion, iUnion_primeFiber, Set.image_univ, primesOfOverring_def]

/-- Ostrowski characterization of `primeFiberOK R ρ`:
`v ∈ primeFiberOK R ρ ↔ localSubringAt R K ρ ≤ localSubringAt (𝓞 K) K v`. -/
theorem mem_primeFiberOK_iff_localSubringAt_le (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ primeFiberOK R ρ ↔ localSubringAt R K ρ ≤ localSubringAt (𝓞 K) K v := by
  let Rbar := integralClosure R K
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  rw [primeFiberOK_def]; refine ⟨fun ⟨w, hw, hvw⟩ ↦ hvw ▸ ?_, fun hle ↦ ?_⟩
  · rw [← (localSubringAt_eq_of_isDedekindDomain Rbar.toSubring w).1]; rintro x ⟨a, s, hs, rfl⟩
    refine mem_localSubringAt_iff.mpr ⟨algebraMap R Rbar a, algebraMap R Rbar s, ?_, rfl⟩
    change s ∉ ρ.asIdeal at hs; rw [mem_primeFiber_iff] at hw
    rwa [← hw, HeightOneSpectrum.under_asIdeal, Ideal.mem_under] at hs
  · have hR_le : R ≤ localSubringAt (𝓞 K) K v := fun x hx ↦
      hle (algebraMap_mem_localSubringAt ρ ⟨x, hx⟩)
    have hRbar_le : Rbar.toSubring ≤ localSubringAt (𝓞 K) K v := fun x ⟨p, hpm, hp⟩ ↦ by
      have hIC : IsIntegrallyClosed (localSubringAt (𝓞 K) K v) :=
        (inferInstance : IsIntegrallyClosed (v.valuation K).valuationSubring).of_equiv
          (RingEquiv.subringCongr (localSubringAt_eq_valuationSubring (𝓞 K) K v).symm)
      have : IsFractionRing (localSubringAt (𝓞 K) K v) K := IsFractionRing.of_field _ K fun z ↦
        let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
        ⟨⟨a, algebraMap_mem_localSubringAt v a⟩, ⟨b, algebraMap_mem_localSubringAt v b⟩, hab.symm⟩
      obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp hIC
        (⟨p.map (Subring.inclusion hR_le), hpm.map _, by rwa [Polynomial.eval₂_map]⟩ :
          IsIntegral (localSubringAt (𝓞 K) K v) x)
      exact hy ▸ y.2
    obtain ⟨w, hvw⟩ := (mem_primesOfOverring_iff Rbar.toSubring v).mpr hRbar_le
    refine ⟨w, mem_primeFiber_iff.mpr (HeightOneSpectrum.ext ?_), hvw⟩
    refine ((HeightOneSpectrum.under R (B := Rbar) w).isPrime.isMaximal
      (HeightOneSpectrum.under R (B := Rbar) w).ne_bot).eq_of_le
      (ρ.isPrime.isMaximal ρ.ne_bot).ne_top ?_
    by_contra hnot_le; obtain ⟨s, hs_w, hs_not_ρ⟩ := Set.not_subset.mp hnot_le
    have hs0 : (s : K) ≠ 0 := fun h0 ↦ hs_not_ρ ((Subtype.ext h0 : s = 0) ▸ ρ.asIdeal.zero_mem)
    have hinv_v : (s : K)⁻¹ ∈ localSubringAt (𝓞 K) K v :=
      hle (mem_localSubringAt_iff.mpr ⟨1, s, hs_not_ρ, by simp; rfl⟩)
    rw [← hvw, ← (localSubringAt_eq_of_isDedekindDomain Rbar.toSubring w).1,
      localSubringAt_eq_valuationSubring] at hinv_v
    have hval_lt : w.valuation K (s : K) < 1 :=
      (w.valuation_lt_one_iff_mem (algebraMap R Rbar s)).mpr hs_w
    have hval_le : w.valuation K (s : K)⁻¹ ≤ 1 := hinv_v
    rw [map_inv₀] at hval_le
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs0)) |>.mpr
      hval_lt).not_ge hval_le
end NumberFieldFibers
end CoveringAndFibers

section ColonAndConductor

/-- Colon `ℤ`-submodule `(I : J)_K = {x ∈ K | ∀ y ∈ J, x * y ∈ I}`. -/
def colonSubmodule {K : Type*} [Field K] (I J : Submodule ℤ K) : Submodule ℤ K := I / J

/-- Definitional characterization of `colonSubmodule` as Mathlib's `I / J`. -/
lemma colonSubmodule_def {K : Type*} [Field K] (I J : Submodule ℤ K) :
    colonSubmodule I J = I / J := rfl

@[simp, grind =] lemma mem_colonSubmodule_iff {K : Type*} [Field K]
    {I J : Submodule ℤ K} {x : K} : x ∈ colonSubmodule I J ↔ ∀ y ∈ J, x * y ∈ I :=
  Submodule.mem_div_iff_forall_mul_mem

section AlgebraConductor
variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]

/-- The conductor `c_R` of `R` in `integralClosure R K` inside `K`. -/
def subringConductor : Ideal (integralClosure R K) := Algebra.conductor R (integralClosure R K)

/-- Definitional characterization of `subringConductor`. -/
lemma subringConductor_def :
    subringConductor R K = Algebra.conductor R (integralClosure R K) := rfl

/-- Contraction `c_R ∩ R` of `subringConductor R K` to `R`. -/
def subringConductorContraction : Ideal R :=
  (subringConductor R K).comap (algebraMap R (integralClosure R K))

/-- Definitional characterization of `subringConductorContraction`. -/
lemma subringConductorContraction_def :
    subringConductorContraction R K =
      (subringConductor R K).comap (algebraMap R (integralClosure R K)) := rfl
variable {R K}

@[simp, grind =] lemma mem_subringConductor_iff {x : integralClosure R K} :
    x ∈ subringConductor R K ↔
      ∀ y : integralClosure R K, y * x ∈ Set.range (algebraMap R (integralClosure R K)) :=
  Algebra.mem_conductor_iff

/-- `subringConductorContraction R K` equals `TauCeti.Algebra.conductor R (integralClosure R K)`.
-/
theorem subringConductorContraction_eq_tauCetiConductor :
    subringConductorContraction R K = TauCeti.Algebra.conductor R (integralClosure R K) :=
  Algebra.comap_conductor

@[simp, grind =] lemma mem_subringConductorContraction_iff {r : R} :
    r ∈ subringConductorContraction R K ↔
      ∀ y : integralClosure R K, ∃ c : R,
        algebraMap R (integralClosure R K) c = algebraMap R (integralClosure R K) r * y := by
  rw [subringConductorContraction_eq_tauCetiConductor, TauCeti.Algebra.mem_conductor_iff]

/-- Every element of `subringConductor R K` lies in the image of `R`. -/
theorem subringConductor_subset_range :
    (subringConductor R K : Set (integralClosure R K)) ⊆
      Set.range (algebraMap R (integralClosure R K)) := Algebra.conductor_subset_range

/-- `subringConductor R K` is the largest ideal of `integralClosure R K` inside the image of `R`. -/
theorem le_subringConductor_iff (J : Ideal (integralClosure R K)) :
    J ≤ subringConductor R K ↔
      (J : Set (integralClosure R K)) ⊆ Set.range (algebraMap R (integralClosure R K)) :=
  Algebra.le_conductor_iff J

/-- Maximality of `subringConductor R K` among ideals `I` equal to the image of `I ∩ R`. -/
theorem le_subringConductor_of_image_comap_eq {I : Ideal (integralClosure R K)}
    (hI : (algebraMap R (integralClosure R K)) ''
      (I.comap (algebraMap R (integralClosure R K)) : Set R) = (I : Set (integralClosure R K))) :
    I ≤ subringConductor R K := (le_subringConductor_iff I).mpr (hI ▸ Set.image_subset_range _ _)

/-- Conversely, `subringConductor R K` equals the image of `subringConductorContraction R K`. -/
theorem image_subringConductorContraction_eq :
    (algebraMap R (integralClosure R K)) '' (subringConductorContraction R K : Set R) =
      (subringConductor R K : Set (integralClosure R K)) := by
  ext x; refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := subringConductor_subset_range hx; refine ⟨r, ?_, hr⟩
  change r ∈ (subringConductor R K).comap (algebraMap R (integralClosure R K))
  rw [Ideal.mem_comap, hr]; exact hx
end AlgebraConductor

section FractionRingCommonDenom
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Common-denominator lemma for nonzero elements of `subringConductorContraction R K`. -/
theorem mem_subringConductorContraction_iff_forall_mem_inv_mul {r : R} (hr0 : r ≠ 0) :
    r ∈ subringConductorContraction R K ↔
      ∀ y : integralClosure R K,
        ∃ a : R, (y : K) = algebraMap R K a * (algebraMap R K r)⁻¹ := by
  have hrK0 : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
  rw [mem_subringConductorContraction_iff]
  refine forall_congr' fun y ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · have haK : algebraMap R K a = algebraMap R K r * (y : K) := by
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using
        congrArg (Subtype.val : integralClosure R K → K) ha
    rw [haK, mul_comm (algebraMap R K r), mul_inv_cancel_right₀ hrK0]
  · apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [ha, mul_comm (algebraMap R K a), ← mul_assoc, mul_inv_cancel₀ hrK0, one_mul]

variable (R K) in
/-- Set-level common-denominator identity for `(subringConductorContraction R K : Set R) \ {0}`. -/
theorem subringConductorContraction_diff_zero_eq :
    (subringConductorContraction R K : Set R) \ {0} =
      {r : R | r ≠ 0 ∧ ∀ y : integralClosure R K,
        ∃ a : R, (y : K) = algebraMap R K a * (algebraMap R K r)⁻¹} := by
  ext r; simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hr, hr0⟩ ↦ ⟨hr0, (mem_subringConductorContraction_iff_forall_mem_inv_mul hr0).mp hr⟩,
    fun ⟨hr0, h⟩ ↦ ⟨(mem_subringConductorContraction_iff_forall_mem_inv_mul hr0).mpr h, hr0⟩⟩
end FractionRingCommonDenom

section DomainFractionRing
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private lemma mul_prod_mem_subringConductorContraction_of_fg {S : Finset (integralClosure R K)}
    (hS : Submodule.span R (S : Set (integralClosure R K)) = ⊤) {J : Submonoid R} (hJ : J ≤ R⁰)
    (c₀ : R) (a : S → R) (s : S → J)
    (hs_eq : ∀ x : S,
      algebraMap R K c₀ * (x.1 : K) = algebraMap R K (a x) * (algebraMap R K (s x).1)⁻¹) :
    c₀ * (∏ x : S, (s x).1) ∈ subringConductorContraction R K := by
  classical
  rw [mem_subringConductorContraction_iff]; intro y
  refine Submodule.span_induction (p := fun y _ ↦
      ∃ c : R, algebraMap R (integralClosure R K) c =
        algebraMap R (integralClosure R K) (c₀ * ∏ x : S, (s x).1) * y)
    (fun x hx ↦ ?_) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨cu, hcu⟩ ⟨cv, hcv⟩ ↦ ⟨cu + cv, by rw [map_add, mul_add, hcu, hcv]⟩)
    (fun r _ _ ⟨cu, hcu⟩ ↦ ⟨r * cu, by rw [map_mul, Algebra.smul_def, mul_left_comm, ← hcu]⟩)
    (hS ▸ Submodule.mem_top : y ∈ _)
  let xS : S := ⟨x, hx⟩; let rest : R := ∏ z ∈ Finset.univ.erase xS, (s z).1
  refine ⟨a xS * rest, Subtype.ext ?_⟩; simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  have hprod_split : (∏ z : S, (s z).1) = (s xS).1 * rest :=
    (Finset.mul_prod_erase Finset.univ (fun z : S ↦ (s z).1) (Finset.mem_univ xS)).symm
  have hsx0 : algebraMap R K (s xS).1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero (hJ (s xS).2))
  rw [hprod_split, map_mul, map_mul, map_mul]
  calc algebraMap R K (a xS) * algebraMap R K rest
      = algebraMap R K (a xS) * ((algebraMap R K (s xS).1)⁻¹ * algebraMap R K (s xS).1) *
          algebraMap R K rest := by rw [inv_mul_cancel₀ hsx0, mul_one]
    _ = algebraMap R K (s xS).1 * algebraMap R K rest *
          (algebraMap R K (a xS) * (algebraMap R K (s xS).1)⁻¹) := by ring
    _ = algebraMap R K c₀ * (algebraMap R K (s xS).1 * algebraMap R K rest) * (xS.1 : K) := by
          rw [← hs_eq xS]; ring

omit [IsDomain R] in
private lemma isFractionRing_ofField_submonoid {J : Submonoid R} (hJ : J ≤ R⁰) :
    IsFractionRing (Localization.subalgebra.ofField K J hJ) K :=
  IsFractionRing.of_field _ K fun z ↦ let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R) z
    ⟨⟨algebraMap R K a, algebraMap_mem _ a⟩, ⟨algebraMap R K b, algebraMap_mem _ b⟩, hab.symm⟩

/-- If `¬ subringConductorContraction R K ≤ ρ.asIdeal`, then `Localization.AtPrime ρ.asIdeal` is
integrally closed. -/
theorem isIntegrallyClosed_localizationAtPrime_of_not_subringConductorContraction_le
    {ρ : HeightOneSpectrum R} (hρ : ¬ subringConductorContraction R K ≤ ρ.asIdeal) :
    IsIntegrallyClosed (Localization.AtPrime ρ.asIdeal) := by
  obtain ⟨s, hs_cond, hs_not_ρ⟩ := IsConcreteLE.not_le_iff_exists.mp hρ
  have hs0 : s ≠ 0 := fun h0 ↦ hs_not_ρ (h0 ▸ ρ.asIdeal.zero_mem)
  let RJ := Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
    ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hRbar_le : (integralClosure R K).toSubring ≤ RJ.toSubring := fun x hx ↦
    let ⟨a, ha⟩ := (mem_subringConductorContraction_iff_forall_mem_inv_mul hs0).mp hs_cond ⟨x, hx⟩
    ⟨a, s, hs_not_ρ, ha⟩
  have hRJ_eq : (integralClosure RJ K).toSubring = RJ.toSubring := by
    rw [← localization_integralClosure_eq (K := K) ρ.asIdeal.primeCompl
      ρ.asIdeal.primeCompl_le_nonZeroDivisors]
    refine le_antisymm ?_ fun x ⟨a, j, hj, hx⟩ ↦
      ⟨algebraMap R (integralClosure R K) a, algebraMap R (integralClosure R K) j, ⟨j, hj, rfl⟩, hx⟩
    rintro x ⟨a, _, ⟨j, hj, rfl⟩, rfl⟩
    exact RJ.toSubring.mul_mem (hRbar_le a.2) ⟨1, j, hj, by simp⟩
  have : IsFractionRing RJ K :=
    isFractionRing_ofField_submonoid ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hIC_RJ : IsIntegrallyClosed RJ := (isIntegrallyClosed_iff K).mpr fun {x} hx ↦ by
    have hx_mem : x ∈ (integralClosure RJ K).toSubring := hx; rw [hRJ_eq] at hx_mem
    exact ⟨⟨x, hx_mem⟩, rfl⟩
  exact hIC_RJ.of_equiv (localSubringAtEquiv R K ρ)

/-- When `integralClosure R K` is module-finite over `R`, `Localization.AtPrime ρ.asIdeal` is
integrally closed if and only if `¬ subringConductorContraction R K ≤ ρ.asIdeal`. -/
theorem isIntegrallyClosed_localizationAtPrime_iff [Module.Finite R (integralClosure R K)]
    (ρ : HeightOneSpectrum R) : IsIntegrallyClosed (Localization.AtPrime ρ.asIdeal) ↔
      ¬ subringConductorContraction R K ≤ ρ.asIdeal := by
  refine ⟨fun hIC hle ↦ ?_,
    isIntegrallyClosed_localizationAtPrime_of_not_subringConductorContraction_le⟩
  let RJ := Localization.subalgebra.ofField K ρ.asIdeal.primeCompl
    ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsFractionRing RJ K :=
    isFractionRing_ofField_submonoid ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hIC_RJ : IsIntegrallyClosed RJ := hIC.of_equiv (localSubringAtEquiv R K ρ).symm
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := integralClosure R K); classical
  have hfrac : ∀ x : S, ∃ a : R, ∃ s : ρ.asIdeal.primeCompl,
      algebraMap R K 1 * (x.1 : K) = algebraMap R K a * (algebraMap R K s.1)⁻¹ := fun x ↦ by
    obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff K).mp hIC_RJ (IsIntegral.tower_top (R := R) x.1.2)
    have hzx : (z : K) = (x.1 : K) := hz
    obtain ⟨a, s, hs, hzs⟩ := mem_localSubringAt_iff.mp (hzx ▸ z.2)
    exact ⟨a, ⟨s, hs⟩, by simpa only [map_one, one_mul] using hzs⟩
  choose a s hs_eq using hfrac
  have hmem := mul_prod_mem_subringConductorContraction_of_fg hS
    ρ.asIdeal.primeCompl_le_nonZeroDivisors 1 a s hs_eq
  rw [one_mul] at hmem; exact (Submonoid.prod_mem _ fun x _ ↦ (s x).2) (hle hmem)
end DomainFractionRing

/-- For `R ≤ K`, the image of `subringConductor R K` in `K` equals `(R : \overline{R})_K`. -/
theorem map_subringConductor_eq_colonSubmodule {K : Type*} [Field K] (R : Subring K) :
    Submodule.map ((Algebra.linearMap (integralClosure R K) K).restrictScalars ℤ)
        ((subringConductor R K).restrictScalars ℤ) =
      colonSubmodule R.toAddSubgroup.toIntSubmodule
        ((integralClosure R K).toSubmodule.restrictScalars ℤ) := by
  ext x; rw [Submodule.mem_map, mem_colonSubmodule_iff]
  refine ⟨fun ⟨c, hc, hcx⟩ y hy ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (mem_subringConductor_iff.mp hc) ⟨y, hy⟩
    have hrK : y * (c : K) = (r : K) := congrArg Subtype.val hr.symm
    change x * y ∈ R; rw [← hcx]; change (c : K) * y ∈ R; rw [mul_comm]; exact hrK ▸ r.2
  · have hxR : x ∈ R := by
      have h1 := hx 1 (integralClosure R K).one_mem; rw [mul_one] at h1; exact h1
    refine ⟨⟨x, Subalgebra.algebraMap_mem (integralClosure R K) ⟨x, hxR⟩⟩,
      mem_subringConductor_iff.mpr fun y ↦
        ⟨⟨(y : K) * x, by rw [mul_comm]; exact hx y.1 y.2⟩, rfl⟩, rfl⟩
end ColonAndConductor

section OrderConductorAndTheoremOK

variable {K : Type*} [Field K] [NumberField K]

/-- For `O : NumberFieldOrder K`, `(integralClosure O.toSubalgebra K).toSubring = 𝓞 K`. -/
theorem integralClosure_toSubring_eq (O : NumberFieldOrder K) :
    (integralClosure O.toSubalgebra K).toSubring = (integralClosure ℤ K).toSubring := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ IsIntegral.tower_top (R := ℤ) hx⟩
  have hO_int : Algebra.IsIntegral ℤ O.toSubalgebra := ⟨fun y ↦ by
    obtain ⟨p, hpm, hp⟩ := O.isIntegral y
    have hpe := Polynomial.hom_eval₂ p (algebraMap ℤ O.toSubalgebra) O.toSubalgebra.val.toRingHom y
    have hcomp : O.toSubalgebra.val.toRingHom.comp (algebraMap ℤ O.toSubalgebra) =
        algebraMap ℤ K := RingHom.ext_int _ _
    rw [hcomp] at hpe; refine ⟨p, hpm, Subtype.ext ?_⟩
    change O.toSubalgebra.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ O.toSubalgebra) y p) = 0
    rw [hpe]; exact hp⟩
  exact isIntegral_trans (R := ℤ) (A := O.toSubalgebra) (B := K) x hx

/-- Canonical ring isomorphism `integralClosure O.toSubalgebra K ≃+* 𝓞 K`. -/
noncomputable def integralClosureEquiv (O : NumberFieldOrder K) :
    integralClosure O.toSubalgebra K ≃+* 𝓞 K where
  toFun x := ⟨(x : K), (SetLike.ext_iff.mp (integralClosure_toSubring_eq O) (x : K)).mp x.2⟩
  invFun y := ⟨(y : K), IsIntegral.tower_top (R := ℤ) y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

@[simp, grind =] lemma coe_integralClosureEquiv_apply (O : NumberFieldOrder K)
    (x : integralClosure O.toSubalgebra K) : (integralClosureEquiv O x : K) = (x : K) := rfl

@[simp, grind =] lemma coe_integralClosureEquiv_symm_apply (O : NumberFieldOrder K) (y : 𝓞 K) :
    ((integralClosureEquiv O).symm y : K) = (y : K) := rfl

/-- Bridge from `subringConductor` to `NumberFieldOrder.conductor`. -/
@[simp] theorem comap_integralClosureEquiv_conductor (O : NumberFieldOrder K) :
    O.conductor.comap (integralClosureEquiv O) = subringConductor O.toSubalgebra K := by
  ext x; simp only [Ideal.mem_comap, NumberFieldOrder.mem_conductor_iff, mem_subringConductor_iff,
    coe_integralClosureEquiv_apply]
  refine ⟨fun h y ↦ ⟨⟨(y : K) * (x : K), by rw [mul_comm]; exact h (integralClosureEquiv O y)⟩,
      Subtype.ext rfl⟩, fun h y ↦ ?_⟩
  obtain ⟨r, hr⟩ := h ((integralClosureEquiv O).symm y)
  have hrK : (r : K) = (y : K) * (x : K) :=
    congrArg (Subtype.val : integralClosure O.toSubalgebra K → K) hr
  rw [mul_comm, ← hrK]; exact r.2

/-- Pushforward form: `(subringConductor O.toSubalgebra K).map (integralClosureEquiv O) =
O.conductor`. -/
@[simp] theorem map_integralClosureEquiv_subringConductor (O : NumberFieldOrder K) :
    (subringConductor O.toSubalgebra K).map (integralClosureEquiv O) = O.conductor := by
  rw [← comap_integralClosureEquiv_conductor O]
  exact Ideal.map_comap_of_surjective _ (integralClosureEquiv O).surjective _

/-- Bridge to `NumberFieldOrder.conductorContraction`: `subringConductorContraction
O.toSubalgebra K = O.conductorContraction`. -/
@[simp] theorem subringConductorContraction_eq_conductorContraction (O : NumberFieldOrder K) :
    subringConductorContraction O.toSubalgebra K = O.conductorContraction := by
  ext x; rw [mem_subringConductorContraction_iff, mem_conductorContraction_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ⟨⟨(x : K) * (y : K), h (integralClosureEquiv O y)⟩,
      Subtype.ext (by simp)⟩⟩
  obtain ⟨c, hc⟩ := h ((integralClosureEquiv O).symm y)
  have hcK : (c : K) = (x : K) * (y : K) :=
    congrArg (Subtype.val : integralClosure O.toSubalgebra K → K) hc
  rw [← hcK]; exact c.2


/-- Given a subring `R ≤ K` with fraction field `K`, `interRingOfIntegers R` is `R ∩ 𝓞 K`. -/
noncomputable def interRingOfIntegers (R : Subring K) [IsFractionRing R K] :
    NumberFieldOrder K where
  toSubalgebra :=
    { (R ⊓ (integralClosure ℤ K).toSubring) with
      algebraMap_mem' := fun n ↦ ⟨intCast_mem R n, (integralClosure ℤ K).algebraMap_mem n⟩ }
  finite := by
    let O_sub : Subalgebra ℤ K :=
      { (R ⊓ (integralClosure ℤ K).toSubring) with
        algebraMap_mem' := fun n ↦ ⟨intCast_mem R n, (integralClosure ℤ K).algebraMap_mem n⟩ }
    have hle : O_sub ≤ integralClosure ℤ K := fun _ hx ↦ hx.2
    have : Module.Finite ℤ (integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
    exact Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap
      (Subalgebra.inclusion_injective hle)
  spans := by
    let M : Subring K := R ⊓ (integralClosure ℤ K).toSubring
    let S : Subalgebra ℚ K :=
      { carrier := (Submodule.span ℚ (M : Set K) : Set K)
        mul_mem' := fun {x y} hx hy ↦ by
          change x * y ∈ Submodule.span ℚ (M : Set K)
          refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
            (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
            (fun q _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ q hu) hx
          refine Submodule.span_induction (fun b hb ↦ Submodule.subset_span (M.mul_mem ha hb))
            (by simp) (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
            (fun q _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ q hu) hy
        one_mem' := Submodule.subset_span M.one_mem
        add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun q ↦ by
          change algebraMap ℚ K q ∈ Submodule.span ℚ (M : Set K)
          rw [← mul_one (algebraMap ℚ K q), ← Algebra.smul_def]
          exact Submodule.smul_mem _ q (Submodule.subset_span M.one_mem) }
    have hR_le_S : ∀ r ∈ R, r ∈ S := fun r hr ↦ by
      obtain ⟨⟨m, hm⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M := ℤ⁰) r
        ((NumberField.isAlgebraic K).isAlgebraic r).isIntegral
      have hm_eq : r = (m : ℚ)⁻¹ • ((m : K) * r) := by
        rw [Algebra.smul_def, map_inv₀, eq_ratCast, Rat.cast_intCast, ← mul_assoc,
          inv_mul_cancel₀ (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hm)), one_mul]
      change r ∈ Submodule.span ℚ (M : Set K); rw [hm_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨R.mul_mem (intCast_mem R m) hr, by
        change IsIntegral ℤ ((m : K) * r)
        simpa only [Submonoid.smul_def, Algebra.smul_def, eq_intCast] using hint⟩)
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R) z
    have hadj_le : (IntermediateField.adjoin ℚ {(b : K)}).toSubalgebra ≤ S := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((NumberField.isAlgebraic K).isAlgebraic (b : K))]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hR_le_S b.1 b.2))
    change z ∈ S; rw [← hab, div_eq_mul_inv]
    exact S.mul_mem (hR_le_S a.1 a.2)
      (hadj_le (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℚ (b : K))))

@[simp, grind =] lemma mem_interRingOfIntegers_iff {R : Subring K} [IsFractionRing R K] {x : K} :
    x ∈ (interRingOfIntegers R).toSubalgebra ↔ x ∈ R ∧ x ∈ integralClosure ℤ K := Iff.rfl

/-- `interRingOfIntegers R` as a `Subring K` equals `R ⊓ (integralClosure ℤ K).toSubring`. -/
@[simp] theorem interRingOfIntegers_toSubring (R : Subring K) [IsFractionRing R K] :
    (interRingOfIntegers R).toSubalgebra.toSubring = R ⊓ (integralClosure ℤ K).toSubring := rfl

omit [NumberField K] in
/-- Canonical ring homomorphism `𝓞 K →+* integralClosure R K` for any subring `R ≤ K`. -/
def ringOfIntegersToIntegralClosure (R : Subring K) : 𝓞 K →+* integralClosure R K where
  toFun x := ⟨(x : K), ringOfIntegers_le_integralClosure_subring R x.2⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl

omit [NumberField K] in
@[simp, grind =] lemma coe_ringOfIntegersToIntegralClosure (R : Subring K) (x : 𝓞 K) :
    (ringOfIntegersToIntegralClosure R x : K) = (x : K) := rfl

/-- **Theorem (`\label{conductorOK}`, item 1)**: `c_{R ∩ 𝓞 K} = c_R ∩ 𝓞 K` as ideals of `𝓞 K`. -/
theorem conductor_interRingOfIntegers_eq (R : Subring K) [IsFractionRing R K] :
    (interRingOfIntegers R).conductor =
      (subringConductor R K).comap (ringOfIntegersToIntegralClosure R) := by
  ext x; rw [NumberFieldOrder.mem_conductor_iff, Ideal.mem_comap, mem_subringConductor_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy_mem : (y : K) ∈ ((integralClosure R K).toSubmodule.restrictScalars ℤ : Submodule ℤ K) :=
      y.2
    rw [integralClosure_subring_eq_mul_ringOfIntegers R] at hy_mem
    refine ⟨⟨(y : K) * (x : K), Submodule.mul_induction_on hy_mem (fun r hr z hz ↦ ?_)
      (fun _ _ hu hv ↦ by rw [add_mul]; exact R.add_mem hu hv)⟩, Subtype.ext rfl⟩
    rw [show (r * z) * (x : K) = r * ((x : K) * z) by ring]; exact R.mul_mem hr (h ⟨z, hz⟩).1
  · obtain ⟨r, hr⟩ := h (ringOfIntegersToIntegralClosure R y)
    have hrK : (r : K) = (y : K) * (x : K) := congrArg (Subtype.val : integralClosure R K → K) hr
    exact ⟨by rw [mul_comm, ← hrK]; exact r.2, (integralClosure ℤ K).mul_mem x.2 y.2⟩

/-- **Theorem (`\label{conductorOK}`, item 2, ideal form)**: extending `c_{R ∩ 𝓞 K}` recovers
`c_R`. -/
theorem map_conductor_interRingOfIntegers_eq (R : Subring K) [IsFractionRing R K] :
    (interRingOfIntegers R).conductor.map (ringOfIntegersToIntegralClosure R) =
      subringConductor R K := by
  let S := (integralClosure R K).toSubring
  let e : integralClosure R K ≃+* S := subalgebraEquivToSubring (integralClosure R K)
  let cS : Ideal S := (subringConductor R K).map e
  have hcomp : ((e : integralClosure R K →+* S).comp (ringOfIntegersToIntegralClosure R)) =
      ringOfIntegersInclusion S (ringOfIntegers_le_integralClosure_subring R) :=
    RingHom.ext fun _ ↦ rfl
  have hcomap : cS.comap (ringOfIntegersInclusion S (ringOfIntegers_le_integralClosure_subring R)) =
      (interRingOfIntegers R).conductor := by
    rw [conductor_interRingOfIntegers_eq, ← hcomp, ← Ideal.comap_comap]
    congr 1; exact Ideal.comap_map_of_bijective (e : integralClosure R K →+* S) e.bijective
  have hmap := map_comap_eq_of_isDedekindDomain S cS; rw [hcomap, ← hcomp, ← Ideal.map_map] at hmap
  have he_map := congrArg (Ideal.map (e.symm : S →+* integralClosure R K)) hmap
  have he_id : ((e.symm : S →+* integralClosure R K).comp (e : integralClosure R K →+* S)) =
      RingHom.id _ := RingHom.ext fun _ ↦ rfl
  rw [Ideal.map_map, he_id, Ideal.map_id] at he_map
  have he_cS : cS.map (e.symm : S →+* integralClosure R K) = subringConductor R K := by
    change ((subringConductor R K).map (e : integralClosure R K →+* S)).map
      (e.symm : S →+* integralClosure R K) = subringConductor R K
    rw [Ideal.map_map, he_id, Ideal.map_id]
  exact he_map.trans he_cS

/-- **Theorem (`\label{conductorOK}`, item 2, `ℤ`-submodule product form)**:
`c_{R ∩ 𝓞 K} · R = c_R` inside `K`. -/
theorem conductor_interRingOfIntegers_mul_subring_eq (R : Subring K) [IsFractionRing R K] :
    Submodule.map ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ)
        ((interRingOfIntegers R).conductor.restrictScalars ℤ) *
      R.toAddSubgroup.toIntSubmodule =
    Submodule.map ((Algebra.linearMap (integralClosure R K) K).restrictScalars ℤ)
      ((subringConductor R K).restrictScalars ℤ) := by
  let Lc := Submodule.map ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ)
    ((interRingOfIntegers R).conductor.restrictScalars ℤ)
  let LOK : Submodule ℤ K := (integralClosure ℤ K).toSubmodule
  let LRbar : Submodule ℤ K := (integralClosure R K).toSubmodule.restrictScalars ℤ
  let LcR := Submodule.map ((Algebra.linearMap (integralClosure R K) K).restrictScalars ℤ)
    ((subringConductor R K).restrictScalars ℤ)
  have hLc_mul_OK : Lc * LOK = Lc := by
    refine le_antisymm (Submodule.mul_le.mpr fun a ha b hb ↦ ?_) fun a ha ↦ ?_
    · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha; let y : 𝓞 K := ⟨b, hb⟩
      refine Submodule.mem_map.mpr ⟨x * y, (interRingOfIntegers R).conductor.mul_mem_right _ hx, ?_⟩
      change ((x * y : 𝓞 K) : K) = (x : K) * b
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul]; rfl
    · simpa only [mul_one] using Submodule.mul_mem_mul ha
        (show (1 : K) ∈ LOK from (integralClosure ℤ K).one_mem)
  have hLc_mul_Rbar : Lc * LRbar = LcR := by
    have hmap := map_conductor_interRingOfIntegers_eq R
    have hLcR_eq : Lc * LRbar = Submodule.span ℤ ((Lc : Set K) * (LRbar : Set K)) := by
      conv_lhs => rw [← Submodule.span_eq Lc, ← Submodule.span_eq LRbar]
      exact Submodule.span_mul_span ℤ (Lc : Set K) (LRbar : Set K)
    rw [hLcR_eq]; refine le_antisymm (Submodule.span_le.mpr ?_) fun a ha ↦ ?_
    · rintro _ ⟨a, ha, b, hb, rfl⟩; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
      have hmem : ringOfIntegersToIntegralClosure R x * ⟨b, hb⟩ ∈ subringConductor R K :=
        hmap ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)
      refine Submodule.mem_map.mpr ⟨⟨b, hb⟩ * ringOfIntegersToIntegralClosure R x, ?_,
        by simp [mul_comm]⟩
      change ⟨b, hb⟩ * ringOfIntegersToIntegralClosure R x ∈ subringConductor R K
      rwa [mul_comm]
    · obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp ha
      have hz' : z ∈ (interRingOfIntegers R).conductor.map (ringOfIntegersToIntegralClosure R) :=
        hmap ▸ hz
      have hsmul : ∀ (s : integralClosure R K) {u : K},
          u ∈ Submodule.span ℤ ((Lc : Set K) * (LRbar : Set K)) →
          (s : K) * u ∈ Submodule.span ℤ ((Lc : Set K) * (LRbar : Set K)) := fun s u hu ↦ by
        refine Submodule.span_induction (fun _ ⟨a, ha, b, hb, hab⟩ ↦ ?_) (by simp)
          (fun _ _ _ _ hu₁ hu₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ hu₁ hu₂)
          (fun n _ _ hu₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ n hu₁) hu
        rw [← hab, mul_left_comm]
        exact Submodule.subset_span ⟨a, ha, (s : K) * b, (integralClosure R K).mul_mem s.2 hb, rfl⟩
      have hsub : ∀ w ∈ (interRingOfIntegers R).conductor.map (ringOfIntegersToIntegralClosure R),
          (w : K) ∈ Submodule.span ℤ ((Lc : Set K) * (LRbar : Set K)) := fun w hw ↦ by
        rw [Ideal.map] at hw; induction hw using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨x, hx, rfl⟩ := hu
          exact Submodule.subset_span ⟨(x : K), Submodule.mem_map.mpr ⟨x, hx, rfl⟩, 1,
            (integralClosure R K).one_mem, mul_one _⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ hu hv => simpa only [Subalgebra.coe_add] using Submodule.add_mem _ hu hv
        | smul s u _ hu =>
          change ((s * u : integralClosure R K) : K) ∈ _; rw [Subalgebra.coe_mul]; exact hsmul s hu
      exact hsub z hz'
  calc Lc * R.toAddSubgroup.toIntSubmodule
      = (Lc * LOK) * R.toAddSubgroup.toIntSubmodule := by rw [hLc_mul_OK]
    _ = Lc * (R.toAddSubgroup.toIntSubmodule * LOK) := by rw [mul_assoc, mul_comm LOK]
    _ = Lc * LRbar := by rw [← integralClosure_subring_eq_mul_ringOfIntegers R]
    _ = LcR := hLc_mul_Rbar

/-- For `R : Subring K` with `[IsFractionRing R K]`, `(interRingOfIntegers R).index ∈ c_R ∩ R`. -/
theorem natCast_index_interRingOfIntegers_mem_subringConductorContraction (R : Subring K)
    [IsFractionRing R K] : ((interRingOfIntegers R).index : R) ∈ subringConductorContraction R K :=
  (conductor_interRingOfIntegers_eq R ▸ Ideal.mem_comap).mp
    (interRingOfIntegers R).natCast_index_mem_conductor

/-- For `R : Subring K` with `[IsFractionRing R K]`, `subringConductorContraction R K ≠ ⊥`. -/
theorem subringConductorContraction_ne_bot (R : Subring K) [IsFractionRing R K] :
    subringConductorContraction R K ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨((interRingOfIntegers R).index : R),
    natCast_index_interRingOfIntegers_mem_subringConductorContraction R,
    Nat.cast_ne_zero.mpr (interRingOfIntegers R).index_ne_zero⟩

/-- For `R : Subring K` with `[IsFractionRing R K]`, `subringConductor R K ≠ ⊥`. -/
theorem subringConductor_ne_bot (R : Subring K) [IsFractionRing R K] :
    subringConductor R K ≠ ⊥ := fun hbot ↦
  subringConductorContraction_ne_bot R <| by
    rw [subringConductorContraction_def, hbot]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (integralClosure R K))

/-- For `R : Subring K` with `[IsFractionRing R K]`, `integralClosure R K` is finite over `R`. -/
theorem module_finite_integralClosure_of_isFractionRing (R : Subring K) [IsFractionRing R K] :
    Module.Finite R (integralClosure R K) := by
  let O := interRingOfIntegers R
  have hmem := natCast_index_interRingOfIntegers_mem_subringConductorContraction R
  have hmul : ∀ y : integralClosure R K, ((O.index : ℕ) : K) * (y : K) ∈ R := fun y ↦ by
    obtain ⟨c, hc⟩ := mem_subringConductorContraction_iff.mp hmem y
    rw [← show (c : K) = ((O.index : ℕ) : K) * (y : K) from congrArg Subtype.val hc]
    exact c.2
  let φ : integralClosure R K →ₗ[R] R :=
    { toFun := fun y ↦ ⟨((O.index : ℕ) : K) * (y : K), hmul y⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r u ↦ Subtype.ext (by
        change ((O.index : ℕ) : K) * ((r : K) * (u : K)) =
          (r : K) * (((O.index : ℕ) : K) * (u : K)); ring) }
  have : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  exact Module.Finite.of_injective φ fun _ _ huv ↦ Subtype.ext <|
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr O.index_ne_zero) (congrArg Subtype.val huv)

private lemma exists_ringOfIntegers_sub_mem_subringConductor (R : Subring K) [IsFractionRing R K]
    (x : integralClosure R K) :
    ∃ m : 𝓞 K, ringOfIntegersToIntegralClosure R m - x ∈ subringConductor R K := by
  let S := (integralClosure R K).toSubring
  let e : integralClosure R K ≃+* S := subalgebraEquivToSubring (integralClosure R K)
  let cS : Ideal S := (subringConductor R K).map e
  have he_id : ((e.symm : S →+* integralClosure R K).comp (e : integralClosure R K →+* S)) =
      RingHom.id _ := RingHom.ext fun _ ↦ rfl
  have hcS_back : cS.map (e.symm : S →+* integralClosure R K) = subringConductor R K := by
    change ((subringConductor R K).map (e : integralClosure R K →+* S)).map
      (e.symm : S →+* integralClosure R K) = subringConductor R K
    rw [Ideal.map_map, he_id, Ideal.map_id]
  have hcS_ne : cS ≠ ⊥ := fun hbot ↦ subringConductor_ne_bot R <| by
    rw [← hcS_back, hbot, Ideal.map_bot]
  obtain ⟨m, hm⟩ := quotientComap_surjective S hcS_ne (Ideal.Quotient.mk cS (e x))
  have hdiff_cR := Ideal.mem_map_of_mem (e.symm : S →+* integralClosure R K)
    (Ideal.Quotient.eq.mp hm)
  change (e.symm : S →+* integralClosure R K)
      (ringOfIntegersInclusion S (ringOfIntegers_le_integralClosure_subring R) m - e x) ∈
      cS.map (e.symm : S →+* integralClosure R K) at hdiff_cR
  rw [hcS_back, map_sub] at hdiff_cR; exact ⟨m, hdiff_cR⟩

/-- **Theorem (`\label{conductorOK}`, item 3)**: `(R ∩ 𝓞 K) ⧸ c_{R ∩ 𝓞 K}_contraction ≃+*
R ⧸ c_R_contraction`. -/
noncomputable def quotientConductorEquiv (R : Subring K) [IsFractionRing R K] :
    ((interRingOfIntegers R).toSubalgebra ⧸ (interRingOfIntegers R).conductorContraction) ≃+*
      (R ⧸ subringConductorContraction R K) := by
  let O := interRingOfIntegers R
  let ι : O.toSubalgebra →+* R :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcomap : (subringConductorContraction R K).comap ι = O.conductorContraction := by
    ext x; rw [Ideal.mem_comap, mem_subringConductorContraction_iff,
      NumberFieldOrder.mem_conductorContraction_iff]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h (ringOfIntegersToIntegralClosure R y)
      refine ⟨?_, (integralClosure ℤ K).mul_mem (O.le_ringOfIntegers x.2) y.2⟩
      rw [← show (c : K) = (x : K) * (y : K) from congrArg Subtype.val hc]; exact c.2
    · have hy_mem :
          (y : K) ∈ ((integralClosure R K).toSubmodule.restrictScalars ℤ : Submodule ℤ K) := y.2
      rw [integralClosure_subring_eq_mul_ringOfIntegers R] at hy_mem
      refine ⟨⟨(x : K) * (y : K), Submodule.mul_induction_on hy_mem (fun r hr z hz ↦ ?_)
        (fun _ _ hu hv ↦ by rw [mul_add]; exact R.add_mem hu hv)⟩, Subtype.ext rfl⟩
      rw [show (x : K) * (r * z) = r * ((x : K) * z) by ring]; exact R.mul_mem hr (h ⟨z, hz⟩).1
  let φ : O.toSubalgebra →+* R ⧸ subringConductorContraction R K :=
    (Ideal.Quotient.mk (subringConductorContraction R K)).comp ι
  have hker : RingHom.ker φ = O.conductorContraction := by
    rw [← hcomap]; ext x; simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨m, hm⟩ := exists_ringOfIntegers_sub_mem_subringConductor R
      (algebraMap R (integralClosure R K) x)
    obtain ⟨r, hr⟩ := subringConductor_subset_range hm
    have hrK : (m : K) - (x : K) = (r : K) :=
      (congrArg (Subtype.val : integralClosure R K → K) hr).symm
    have hmR : (m : K) ∈ R := by convert R.add_mem (hrK ▸ r.2) x.2 using 1; ring
    refine ⟨⟨(m : K), hmR, m.2⟩, ?_⟩
    change Ideal.Quotient.mk _ (ι ⟨(m : K), hmR, m.2⟩) = Ideal.Quotient.mk _ x
    rw [Ideal.Quotient.eq]; exact hm
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp, grind =] lemma quotientConductorEquiv_mk (R : Subring K) [IsFractionRing R K]
    (x : (interRingOfIntegers R).toSubalgebra) :
    quotientConductorEquiv R (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ⟨x.1, x.2.1⟩ := rfl

/-- **Theorem (`\label{conductorOK}`, item 4)**: `𝓞 K ⧸ (R ∩ 𝓞 K) ≃ₗ[ℤ] (\overline{R} ⧸ R)`. -/
noncomputable def quotientIntegralClosureEquiv (R : Subring K) [IsFractionRing R K] :
    (𝓞 K ⧸ (interRingOfIntegers R).toRingOfIntegers.toSubmodule) ≃ₗ[ℤ]
      (integralClosure R K ⧸ (1 : Submodule R (integralClosure R K)).restrictScalars ℤ) := by
  let O := interRingOfIntegers R
  let Rsub : Submodule ℤ (integralClosure R K) :=
    (1 : Submodule R (integralClosure R K)).restrictScalars ℤ
  let f : 𝓞 K →ₗ[ℤ] integralClosure R K :=
    (ringOfIntegersToIntegralClosure R).toIntAlgHom.toLinearMap
  let g : 𝓞 K →ₗ[ℤ] integralClosure R K ⧸ Rsub := Rsub.mkQ.comp f
  have hker : LinearMap.ker g = O.toRingOfIntegers.toSubmodule := by
    ext m; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.mem_one,
      Subalgebra.mem_toSubmodule, O.mem_toRingOfIntegers, mem_interRingOfIntegers_iff]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hmR, _⟩ ↦ ⟨⟨(m : K), hmR⟩, Subtype.ext rfl⟩⟩
    refine ⟨?_, m.2⟩; rw [← show (r : K) = (m : K) from congrArg Subtype.val hr]; exact r.2
  have hsurj : Function.Surjective g := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, hm⟩ := exists_ringOfIntegers_sub_mem_subringConductor R x
    obtain ⟨r, hr⟩ := subringConductor_subset_range hm
    refine ⟨m, ?_⟩; rw [show g m = Submodule.Quotient.mk (f m) from rfl, Submodule.Quotient.eq]
    change f m - x ∈ Rsub; rw [Submodule.restrictScalars_mem, Submodule.mem_one]; exact ⟨r, hr⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective g hsurj)

@[simp, grind =] lemma quotientIntegralClosureEquiv_mk (R : Subring K) [IsFractionRing R K]
    (m : 𝓞 K) :
    quotientIntegralClosureEquiv R (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (ringOfIntegersToIntegralClosure R m) := rfl

/-- Cardinality of `\overline{R} ⧸ R`: `Nat.card (\overline{R} ⧸ R) =
(interRingOfIntegers R).index`. -/
theorem natCard_quotient_integralClosure_eq_index (R : Subring K) [IsFractionRing R K] :
    Nat.card (integralClosure R K ⧸ (1 : Submodule R (integralClosure R K)).restrictScalars ℤ) =
      (interRingOfIntegers R).index := by
  rw [← Nat.card_congr (quotientIntegralClosureEquiv R).toEquiv, NumberFieldOrder.index_def]
end OrderConductorAndTheoremOK

section NumberFieldSingularLocus

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The singular locus `S(R)` of nonzero primes `ρ` with `Localization.AtPrime ρ.asIdeal` not a
DVR. -/
def singularPrimes : Set (HeightOneSpectrum R) :=
  {ρ : HeightOneSpectrum R | ¬ IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal)}

/-- Definitional characterization of `singularPrimes`. -/
lemma singularPrimes_def :
    singularPrimes R =
      {ρ : HeightOneSpectrum R | ¬ IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal)} := rfl
variable {R}

@[simp, grind =] lemma mem_singularPrimes_iff {ρ : HeightOneSpectrum R} :
    ρ ∈ singularPrimes R ↔ ¬ IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) := Iff.rfl

@[grind =] lemma notMem_singularPrimes_iff {ρ : HeightOneSpectrum R} :
    ρ ∉ singularPrimes R ↔ IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) := not_not


variable {K : Type*} [Field K] [NumberField K]

/-- **Repaired DVR criterion for Proposition `\label{conductor}`**: `Localization.AtPrime ρ.asIdeal`
is a discrete valuation ring iff `¬ subringConductorContraction R K ≤ ρ.asIdeal`. -/
theorem isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le
    (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R) :
    IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) ↔
      ¬ subringConductorContraction R K ≤ ρ.asIdeal := by
  let _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  let _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  let _ : Module.Finite R (integralClosure R K) := module_finite_integralClosure_of_isFractionRing R
  rw [← isIntegrallyClosed_localizationAtPrime_iff (K := K) ρ]
  let Aₘ := Localization.AtPrime ρ.asIdeal
  let _ : IsNoetherianRing Aₘ :=
    IsLocalization.isNoetherianRing ρ.asIdeal.primeCompl Aₘ inferInstance
  let _ : Ring.DimensionLEOne Aₘ :=
    Ring.DimensionLEOne.localization Aₘ ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField Aₘ := IsLocalization.AtPrime.not_isField R ρ.ne_bot Aₘ
  refine ⟨fun _ ↦ inferInstance, fun hIC ↦ ?_⟩
  have huniq : ∃! P : Ideal Aₘ, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨IsLocalRing.maximalIdeal Aₘ,
      ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf, inferInstance⟩,
      fun P ⟨hP0, hPp⟩ ↦ IsLocalRing.eq_maximalIdeal (hPp.isMaximal hP0)⟩
  have htfae : (IsIntegrallyClosed Aₘ ∧ ∃! P : Ideal Aₘ, P ≠ ⊥ ∧ P.IsPrime) ↔
      IsDiscreteValuationRing Aₘ := (IsDiscreteValuationRing.TFAE Aₘ hnf).out 4 1
  exact htfae.mp ⟨hIC, huniq⟩

/-- Membership in `singularPrimes R` is equivalent to
`subringConductorContraction R K ≤ ρ.asIdeal`. -/
theorem mem_singularPrimes_iff_subringConductorContraction_le (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) :
    ρ ∈ singularPrimes R ↔ subringConductorContraction R K ≤ ρ.asIdeal := by
  rw [mem_singularPrimes_iff,
    isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le R ρ, not_not]

/-- **Finiteness of `S(R)`**: `singularPrimes R` is finite for `R : Subring K` with `Frac(R) = K`.
-/
theorem finite_singularPrimes (R : Subring K) [IsFractionRing R K] : (singularPrimes R).Finite := by
  let _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : Finite (R ⧸ subringConductorContraction R K) :=
    finite_quotient_of_ne_bot (subringConductorContraction_ne_bot R)
  refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
    ((Ideal.finite_setOfPred_isMaximal_and_le (subringConductorContraction R K)).subset
      fun _ ⟨ρ, hρ, hreq⟩ ↦ hreq ▸ ⟨ρ.isPrime.isMaximal ρ.ne_bot,
        (mem_singularPrimes_iff_subringConductorContraction_le R ρ).mp hρ⟩)
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)

/-- `singularPrimes R` packaged as a `Finset (HeightOneSpectrum R)`. -/
noncomputable def singularPrimesFinset (R : Subring K) [IsFractionRing R K] :
    Finset (HeightOneSpectrum R) := (finite_singularPrimes R).toFinset

/-- Definitional characterization of `singularPrimesFinset`. -/
lemma singularPrimesFinset_def (R : Subring K) [IsFractionRing R K] :
    singularPrimesFinset R = (finite_singularPrimes R).toFinset := rfl

@[simp, grind =] lemma mem_singularPrimesFinset_iff (R : Subring K) [IsFractionRing R K]
    {ρ : HeightOneSpectrum R} : ρ ∈ singularPrimesFinset R ↔ ρ ∈ singularPrimes R :=
  Set.Finite.mem_toFinset _

@[simp] lemma coe_singularPrimesFinset (R : Subring K) [IsFractionRing R K] :
    (singularPrimesFinset R : Set (HeightOneSpectrum R)) = singularPrimes R :=
  Set.Finite.coe_toFinset _

private lemma localSubringAt_eq_of_isDiscreteValuationRing_of_le (R : Subring K)
    [IsFractionRing R K] {ρ : HeightOneSpectrum R}
    (hdvr : IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal))
    {v : HeightOneSpectrum (𝓞 K)} (hle : localSubringAt R K ρ ≤ localSubringAt (𝓞 K) K v) :
    localSubringAt R K ρ = localSubringAt (𝓞 K) K v := by
  let _ : IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) := hdvr
  let _ : IsDiscreteValuationRing (localSubringAt R K ρ) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (localSubringAtEquiv R K ρ).symm
  have _ : IsFractionRing (localSubringAt R K ρ) K :=
    isFractionRing_ofField_submonoid ρ.asIdeal.primeCompl_le_nonZeroDivisors
  let V : ValuationSubring K :=
    { localSubringAt R K ρ with
      mem_or_inv_mem' := fun x ↦ (ValuationRing.isInteger_or_isInteger (localSubringAt R K ρ) x).imp
        (fun ⟨y, hy⟩ ↦ hy ▸ y.2) (fun ⟨y, hy⟩ ↦ hy ▸ y.2) }
  let W : ValuationSubring K := (v.valuation K).valuationSubring
  have hVW : V.toSubring ≤ W.toSubring := by rwa [← localSubringAt_eq_valuationSubring (𝓞 K) K v]
  have _ : IsLocalRing W.toSubring := W.isLocalRing
  have _ : IsDiscreteValuationRing W.toSubring :=
    have _ : IsDiscreteValuationRing (localSubringAt (𝓞 K) K v) :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (localSubringAtEquiv (𝓞 K) K v).symm
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (RingEquiv.subringCongr (localSubringAt_eq_valuationSubring (𝓞 K) K v))
  let f := Subring.inclusion hVW
  let P : Ideal V.toSubring := (IsLocalRing.maximalIdeal W.toSubring).comap f
  have hP_ne_bot : P ≠ ⊥ := by
    obtain ⟨π, hπ_max, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (IsDiscreteValuationRing.not_a_field W.toSubring)
    have hπK0 : (π : K) ≠ 0 := fun h0 ↦ hπ0 (Subtype.ext h0)
    rcases V.mem_or_inv_mem (π : K) with hπV | hπinvV
    · refine (Submodule.ne_bot_iff _).mpr ⟨⟨(π : K), hπV⟩, ?_,
        fun h0 ↦ hπK0 (congrArg Subtype.val h0)⟩
      change f ⟨(π : K), hπV⟩ ∈ IsLocalRing.maximalIdeal W.toSubring
      rwa [show f ⟨(π : K), hπV⟩ = π from Subtype.ext rfl]
    · exact False.elim <| (IsLocalRing.mem_maximalIdeal π).mp hπ_max <|
        isUnit_iff_exists_inv.mpr ⟨⟨(π : K)⁻¹, hVW hπinvV⟩, Subtype.ext (mul_inv_cancel₀ hπK0)⟩
  have hP_eq_max : P = IsLocalRing.maximalIdeal V.toSubring :=
    ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime V.toSubring).mp
      inferInstance).2.unique ⟨hP_ne_bot, Ideal.comap_isPrime f _⟩
      ⟨IsDiscreteValuationRing.not_a_field V.toSubring, inferInstance⟩
  have hdom : V.toLocalSubring ≤ W.toLocalSubring := ⟨hVW, ⟨fun {a} ha ↦ by
    by_contra ha_not
    have ha_max : a ∈ IsLocalRing.maximalIdeal V.toSubring :=
      (IsLocalRing.mem_maximalIdeal a).mpr ha_not
    rw [← hP_eq_max] at ha_max; exact (IsLocalRing.mem_maximalIdeal (f a)).mp ha_max ha⟩⟩
  exact (congrArg LocalSubring.toSubring (V.isMax_toLocalSubring.eq_of_le hdom)).trans
    (localSubringAt_eq_valuationSubring (𝓞 K) K v).symm

/-- **Ostrowski characterization of `singularPrimes R`**:
`ρ ∈ singularPrimes R ↔ ∃ v, R_ρ < (𝓞 K)_v`. -/
theorem mem_singularPrimes_iff_exists_localSubringAt_lt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : ρ ∈ singularPrimes R ↔
      ∃ v : HeightOneSpectrum (𝓞 K), localSubringAt R K ρ < localSubringAt (𝓞 K) K v := by
  refine ⟨fun hρ ↦ ?_, fun ⟨v, hlt⟩ hdvr ↦
    hlt.ne (localSubringAt_eq_of_isDiscreteValuationRing_of_le R hdvr hlt.le)⟩
  obtain ⟨v, hv_fib⟩ := primeFiberOK_nonempty R ρ
  refine ⟨v, lt_of_le_of_ne ((mem_primeFiberOK_iff_localSubringAt_le R ρ v).mp hv_fib)
    fun heq ↦ hρ ?_⟩
  have _ : IsDiscreteValuationRing (localSubringAt (𝓞 K) K v) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (localSubringAtEquiv (𝓞 K) K v).symm
  have _ : IsDiscreteValuationRing (localSubringAt R K ρ) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.subringCongr heq.symm)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (localSubringAtEquiv R K ρ)

/-- Outside `singularPrimes R`, the fiber `primeFiber R K ρ` is a subsingleton (`|ρ̄| = 1`). -/
theorem subsingleton_primeFiber_of_notMem_singularPrimes (R : Subring K) [IsFractionRing R K]
    {ρ : HeightOneSpectrum R} (hρ : ρ ∉ singularPrimes R) : (primeFiber R K ρ).Subsingleton := by
  have hdvr := notMem_singularPrimes_iff.mp hρ; intro w₁ hw₁ w₂ hw₂
  let v₁ := underRingOfIntegers (integralClosure R K).toSubring w₁
  let v₂ := underRingOfIntegers (integralClosure R K).toSubring w₂
  have heq₁ := localSubringAt_eq_of_isDiscreteValuationRing_of_le R hdvr
    ((mem_primeFiberOK_iff_localSubringAt_le R ρ v₁).mp ⟨w₁, hw₁, rfl⟩)
  have heq₂ := localSubringAt_eq_of_isDiscreteValuationRing_of_le R hdvr
    ((mem_primeFiberOK_iff_localSubringAt_le R ρ v₂).mp ⟨w₂, hw₂, rfl⟩)
  have hov (v : HeightOneSpectrum (𝓞 K)) : overringOfPrimes K {v} = localSubringAt (𝓞 K) K v := by
    rw [overringOfPrimes_eq_iInf]; exact le_antisymm (iInf₂_le v (Set.mem_singleton v))
      (le_iInf₂ fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ le_rfl)
  have hS_eq : overringOfPrimes K {v₁} = overringOfPrimes K {v₂} := by
    rw [hov v₁, hov v₂, heq₁.symm.trans heq₂]
  have hset_eq : ({v₁} : Set (HeightOneSpectrum (𝓞 K))) = {v₂} :=
    OrderDual.toDual.injective ((dedekindOverringOrderIso K).symm.injective (Subtype.ext hS_eq))
  exact under_ringOfIntegers_injective (integralClosure R K).toSubring
    (Set.singleton_eq_singleton_iff.mp hset_eq)
end NumberFieldSingularLocus

section ConductorLocalization
section GeneralDomain
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Inclusion `S⁻¹ c_R ≤ c_{S⁻¹ R}` holds unconditionally on base-ring contractions. -/
theorem map_subringConductorContraction_le (J : Submonoid R) (hJ : J ≤ R⁰) :
    let RJ := Localization.subalgebra.ofField K J hJ
    (subringConductorContraction R K).map (algebraMap R RJ) ≤ subringConductorContraction RJ K := by
  intro RJ; let _ := TauCeti.integralClosureMapAlgebra R K RJ K
  have hloc := isLocalization_integralClosure_ofField (K := K) J hJ
  rw [Ideal.map_le_iff_le_comap]; intro r hr
  rw [Ideal.mem_comap, mem_subringConductorContraction_iff]; intro y
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (integralClosure R K) J) y
  obtain ⟨j, hj, hsj⟩ := s.2; obtain ⟨c, hc⟩ := mem_subringConductorContraction_iff.mp hr a
  have hsK : (y : K) * algebraMap R K j = (a : K) := by
    simpa only [Subalgebra.coe_mul, ← hsj, TauCeti.coe_algebraMap_integralClosureMapAlgebra,
      Subalgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] using
      congrArg (Subtype.val : integralClosure RJ K → K) hs
  have hjK0 : algebraMap R K j ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero (hJ hj))
  have hcK : algebraMap R K c = algebraMap R K r * (a : K) := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using
      congrArg (Subtype.val : integralClosure R K → K) hc
  refine ⟨⟨algebraMap R K c * (algebraMap R K j)⁻¹, c, j, hj, rfl⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  change algebraMap R K c * (algebraMap R K j)⁻¹ = algebraMap R K r * (y : K)
  rw [hcK, ← hsK, mul_assoc, mul_inv_cancel_right₀ hjK0]

/-- **Theorem (`\label{conductorlocalization}`, contraction form)**: when `integralClosure R K` is
finite over `R`, `S⁻¹ (c_R ∩ R) = c_{S⁻¹ R} ∩ S⁻¹ R`. -/
theorem subringConductorContraction_localization_eq (J : Submonoid R) (hJ : J ≤ R⁰)
    [Module.Finite R (integralClosure R K)] :
    let RJ := Localization.subalgebra.ofField K J hJ
    subringConductorContraction RJ K = (subringConductorContraction R K).map (algebraMap R RJ) := by
  intro RJ; refine le_antisymm ?_ (map_subringConductorContraction_le J hJ); intro τ hτ
  obtain ⟨r₀, j₀, hj₀, hτ_eq⟩ := τ.2
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := integralClosure R K); classical
  have hj₀0 : algebraMap R K j₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero (hJ hj₀))
  have hmul : ∀ x : S, ∃ b : R, ∃ s : J,
      algebraMap R K r₀ * (x.1 : K) = algebraMap R K b * (algebraMap R K s.1)⁻¹ := fun x ↦ by
    obtain ⟨c, hc⟩ := (mem_subringConductorContraction_iff.mp hτ)
      ⟨(x.1 : K), IsIntegral.tower_top (R := R) x.1.2⟩
    obtain ⟨a, s, hs, hcs⟩ := c.2
    have hcK : (c : K) = (τ : K) * (x.1 : K) :=
      congrArg (Subtype.val : integralClosure RJ K → K) hc
    refine ⟨j₀ * a, ⟨s, hs⟩, ?_⟩; rw [map_mul, mul_assoc, ← hcs, hcK, hτ_eq]; field_simp
  choose b s hs_eq using hmul
  have hr_mem := mul_prod_mem_subringConductorContraction_of_fg hS hJ r₀ b s hs_eq
  let s_prod : R := j₀ * ∏ x : S, (s x).1
  let u_inv : RJ := ⟨(algebraMap R K s_prod)⁻¹, 1, s_prod,
    J.mul_mem hj₀ (Submonoid.prod_mem _ fun x _ ↦ (s x).2), by simp⟩
  have hτ_fac : τ = u_inv * algebraMap R RJ (r₀ * ∏ x : S, (s x).1) := by
    apply Subtype.ext
    have hprod0 : algebraMap R K (∏ x : S, (s x).1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero (hJ (Submonoid.prod_mem _ fun x _ ↦ (s x).2)))
    change (τ : K) = (algebraMap R K (j₀ * ∏ x : S, (s x).1))⁻¹ *
      algebraMap R K (r₀ * ∏ x : S, (s x).1)
    rw [hτ_eq, map_mul, map_mul]; field_simp
  exact hτ_fac ▸ Ideal.mul_mem_left _ u_inv (Ideal.mem_map_of_mem _ hr_mem)

/-- **Theorem (`\label{conductorlocalization}`, extension-ideal form)**: when `integralClosure R K`
is finite over `R`, `S⁻¹ c_R = c_{S⁻¹ R}`. -/
theorem subringConductor_localization_eq (J : Submonoid R) (hJ : J ≤ R⁰)
    [Module.Finite R (integralClosure R K)] :
    let RJ := Localization.subalgebra.ofField K J hJ
    let _ := TauCeti.integralClosureMapAlgebra R K RJ K
    subringConductor RJ K =
      (subringConductor R K).map (algebraMap (integralClosure R K) (integralClosure RJ K)) := by
  intro RJ; let Rbar := integralClosure R K; let _ := TauCeti.integralClosureMapAlgebra R K RJ K
  have hcomm (r : R) : algebraMap Rbar (integralClosure RJ K) (algebraMap R Rbar r) =
      algebraMap RJ (integralClosure RJ K) (algebraMap R RJ r) := Subtype.ext rfl
  have hcontr := subringConductorContraction_localization_eq (K := K) J hJ
  have hmap_le : (subringConductor R K).map (algebraMap Rbar (integralClosure RJ K)) ≤
      subringConductor RJ K := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    obtain ⟨r, rfl⟩ := subringConductor_subset_range hx
    rw [Ideal.mem_comap, hcomm r, ← Ideal.mem_comap, ← subringConductorContraction_def, hcontr]
    exact Ideal.mem_map_of_mem _ hx
  refine le_antisymm (fun y hy ↦ ?_) hmap_le
  obtain ⟨rJ, rfl⟩ := subringConductor_subset_range hy
  have hrJ_contr : rJ ∈ subringConductorContraction RJ K := hy; rw [hcontr] at hrJ_contr
  refine Submodule.span_induction (p := fun z _ ↦ algebraMap RJ (integralClosure RJ K) z ∈
      (subringConductor R K).map (algebraMap Rbar (integralClosure RJ K)))
    (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Ideal.add_mem _ hu hv)
    (fun _ _ _ hu ↦ by rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_left _ _ hu)
    hrJ_contr
  obtain ⟨r, hr, rfl⟩ := hz; exact hcomm r ▸ Ideal.mem_map_of_mem _ hr
end GeneralDomain

section NumberFieldLocalization
variable {K : Type*} [Field K] [NumberField K]

/-- **Theorem (`\label{conductorlocalization}` for number fields, contraction form)**. -/
theorem subringConductorContraction_localization_eq_of_numberField (R : Subring K)
    [IsFractionRing R K] (J : Submonoid R) (hJ : J ≤ R⁰) :
    let RJ := Localization.subalgebra.ofField K J hJ
    subringConductorContraction RJ K = (subringConductorContraction R K).map (algebraMap R RJ) :=
  have := module_finite_integralClosure_of_isFractionRing R
  subringConductorContraction_localization_eq J hJ

/-- **Theorem (`\label{conductorlocalization}` for number fields, extension-ideal form)**. -/
theorem subringConductor_localization_eq_of_numberField (R : Subring K) [IsFractionRing R K]
    (J : Submonoid R) (hJ : J ≤ R⁰) :
    let RJ := Localization.subalgebra.ofField K J hJ
    let _ := TauCeti.integralClosureMapAlgebra R K RJ K
    subringConductor RJ K =
      (subringConductor R K).map (algebraMap (integralClosure R K) (integralClosure RJ K)) :=
  have := module_finite_integralClosure_of_isFractionRing R
  subringConductor_localization_eq J hJ
end NumberFieldLocalization
end ConductorLocalization

section ErratumCounterexample

private lemma primitiveRoot_four_sq {K : Type*} [CommRing K] [IsDomain K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
    (by linear_combination hζ.pow_eq_one : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0)).resolve_left
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))))

private lemma int_add_mul_primitiveRoot_four_eq_zero {K : Type*} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 4) {a b : ℤ}
    (h : (a : K) + (b : K) * ζ = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hb; have hbK : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hζq : ζ = algebraMap ℚ K ((-a : ℚ) / b) := by
      rw [map_div₀, map_neg, eq_ratCast, eq_ratCast, Rat.cast_intCast, Rat.cast_intCast]
      field_simp; linear_combination h
    have hq_sq : ((-a : ℚ) / b) ^ 2 = -1 := by
      apply FaithfulSMul.algebraMap_injective ℚ K
      rw [map_pow, ← hζq, primitiveRoot_four_sq hζ, map_neg, map_one]
    nlinarith [sq_nonneg ((-a : ℚ) / b)]
  subst hb0; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h; exact ⟨h, rfl⟩

private lemma cyclotomic_four_ringOfIntegers_repr {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) (y : 𝓞 K) :
    ∃ a b : ℤ, (y : K) = a + b * ζ := by
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (K := K) hζ
  obtain ⟨w, hw⟩ := hIC.isIntegral_iff.mp y.isIntegral_coe
  have hwK : (w : K) = (y : K) := hw; rw [← hwK]
  refine Algebra.adjoin_induction
    (fun z hz ↦ ⟨0, 1, by rw [Set.mem_singleton_iff.mp hz]; simp⟩) (fun n ↦ ⟨n, 0, by simp⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hu⟩ ⟨a₂, b₂, hv⟩ ↦
      ⟨a₁ + a₂, b₁ + b₂, by push_cast; rw [hu, hv]; ring⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hu⟩ ⟨a₂, b₂, hv⟩ ↦
      ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + a₂ * b₁, by
        push_cast; rw [hu, hv]; linear_combination (b₁ * b₂ : K) * primitiveRoot_four_sq hζ⟩) w.2

private lemma adjoin_two_mul_eq_intAddMulOrder {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) :
    (Algebra.adjoin ℤ ({2 * ζ} : Set K)).toSubring =
      (intAddMulOrder K 2).toSubalgebra.toSubring := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · change x ∈ (intAddMulOrder K 2).toSubalgebra
    refine Algebra.adjoin_induction (fun z hz ↦ ?_)
      (fun n ↦ NumberFieldOrder.mem_intAddMulOrder.mpr ⟨n, 0, by simp⟩)
      (fun _ _ _ _ hu hv ↦ Subalgebra.add_mem _ hu hv)
      (fun _ _ _ _ hu hv ↦ Subalgebra.mul_mem _ hu hv) hx
    rw [Set.mem_singleton_iff.mp hz]
    have hcoe : (hζ.toInteger : K) = ζ := rfl
    exact NumberFieldOrder.mem_intAddMulOrder.mpr ⟨0, hζ.toInteger, by rw [hcoe]; simp⟩
  · obtain ⟨m, y, rfl⟩ := NumberFieldOrder.mem_intAddMulOrder.mp hx
    obtain ⟨a, b, hy⟩ := cyclotomic_four_ringOfIntegers_repr hζ y
    have hdecomp : (m : K) + 2 * (y : K) = ((m + 2 * a : ℤ) : K) + (b : K) * (2 * ζ) := by
      rw [hy]; push_cast; ring
    change (m : K) + 2 * (y : K) ∈ Algebra.adjoin ℤ ({2 * ζ} : Set K); rw [hdecomp]
    exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.self_mem_adjoin_singleton _ _))

private lemma erratum_of_isCyclotomicExtension {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) :
    let R : Subring K := (Algebra.adjoin ℤ ({2 * ζ} : Set K)).toSubring
    ∃ _ : IsFractionRing R K,
      (∃ ρ₂ : HeightOneSpectrum R,
        subringConductorContraction R K ≤ ρ₂.asIdeal ∧
          ¬ IsDiscreteValuationRing (Localization.AtPrime ρ₂.asIdeal)) ∧
      (∃ ρ₃ : HeightOneSpectrum R,
        ¬ subringConductorContraction R K ≤ ρ₃.asIdeal ∧
          IsDiscreteValuationRing (Localization.AtPrime ρ₃.asIdeal)) := by
  intro R; let O := intAddMulOrder K 2
  have hR_eq : R = O.toSubalgebra.toSubring := adjoin_two_mul_eq_intAddMulOrder hζ
  let eO : R ≃+* O.toSubalgebra :=
    (RingEquiv.subringCongr hR_eq).trans (subalgebraEquivToSubring O.toSubalgebra).symm
  have hR_frac : IsFractionRing R K := IsFractionRing.of_field R K fun z ↦
    let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := O.toSubalgebra) z
    ⟨eO.symm a, eO.symm b, hab.symm⟩
  have hK2 : Module.finrank ℚ K = 2 := by rw [IsCyclotomicExtension.Rat.finrank 4 K]; decide
  have h2_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hR_repr : ∀ x : R, ∃ a b : ℤ, (x : K) = a + b * (2 * ζ) := fun x ↦ by
    obtain ⟨m, y, hxy⟩ := NumberFieldOrder.mem_intAddMulOrder.mp
      ((SetLike.ext_iff.mp hR_eq (x : K)).mp x.2)
    obtain ⟨a, b, hyK⟩ := cyclotomic_four_ringOfIntegers_repr hζ y
    exact ⟨m + 2 * a, b, by rw [hxy, hyK]; push_cast; ring⟩
  have h2_mem_cond : (2 : R) ∈ subringConductorContraction R K := by
    rw [mem_subringConductorContraction_iff]; intro y
    have hyK : (y : K) ∈ integralClosure ℤ K := by
      have hyR : (y : K) ∈ (integralClosure R K).toSubring := y.2
      rw [show (integralClosure R K).toSubring = (integralClosure ℤ K).toSubring from
        (congrArg (fun S : Subring K ↦ (integralClosure S K).toSubring) hR_eq).trans
          (integralClosure_toSubring_eq O)] at hyR; exact hyR
    exact ⟨⟨(2 : K) * (y : K), (SetLike.ext_iff.mp hR_eq ((2 : K) * (y : K))).mpr
      (NumberFieldOrder.mem_intAddMulOrder.mpr ⟨0, ⟨(y : K), hyK⟩, by simp⟩)⟩, Subtype.ext rfl⟩
  let P₂ : Ideal R := (TauCeti.GlobalNumberFields.singularPrime K 2 2).comap eO
  have hP₂_sing := NumberFieldOrder.isSingularPrime_singularPrime (K := K) hK2 (f := 2) (p := 2)
    (by norm_num)
  have hP₂_prime : P₂.IsPrime :=
    have := ((O.isSingularPrime_iff).mp hP₂_sing).2.1; Ideal.comap_isPrime eO _
  have hP₂_ne : P₂ ≠ ⊥ := fun hbot ↦ by
    have h2_mem : (2 : R) ∈ P₂ := by
      rw [Ideal.mem_comap]; change eO 2 ∈ TauCeti.GlobalNumberFields.singularPrime K 2 2
      rw [map_ofNat]; exact (NumberFieldOrder.mem_singularPrime_iff hK2).mpr ⟨1, 0, by simp; rfl⟩
    rw [hbot, Ideal.mem_bot] at h2_mem
    exact (by norm_num : (2 : K) ≠ 0) (congrArg (Subtype.val : R → K) h2_mem)
  let ρ₂ : HeightOneSpectrum R := ⟨P₂, hP₂_prime, hP₂_ne⟩
  have hρ₂_le : subringConductorContraction R K ≤ ρ₂.asIdeal := fun r hr ↦ by
    obtain ⟨a, b, har⟩ := hR_repr r
    obtain ⟨c, hc⟩ := mem_subringConductorContraction_iff.mp hr
      ⟨ζ, ringOfIntegers_le_integralClosure_subring R hζ.toInteger.2⟩
    obtain ⟨p, q, hcpq⟩ := hR_repr c
    have hcK : (c : K) = (r : K) * ζ := congrArg (Subtype.val : integralClosure R K → K) hc
    have hlin : ((p + 2 * b : ℤ) : K) + ((2 * q - a : ℤ) : K) * ζ = 0 := by
      rw [hcpq, har] at hcK; push_cast
      linear_combination hcK + (2 * b : K) * primitiveRoot_four_sq hζ
    have ha_eq : a = 2 * q := by linarith [(int_add_mul_primitiveRoot_four_eq_zero hζ hlin).2]
    rw [Ideal.mem_comap]
    refine (NumberFieldOrder.mem_singularPrime_iff hK2).mpr ⟨q, b • hζ.toInteger, ?_⟩
    have hz_coe : (hζ.toInteger : K) = ζ := rfl
    change (r : K) = (2 : K) * (q : K) + (2 : K) * ((b • hζ.toInteger : 𝓞 K) : K)
    rw [har, ha_eq, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap, hz_coe]; push_cast; ring
  let P₃ : Ideal R := Ideal.span {(3 : R)}
  have h3_ne0 : (3 : R) ≠ 0 := fun h0 ↦
    (by norm_num : (3 : K) ≠ 0) (congrArg (Subtype.val : R → K) h0)
  have hP₃_prime : P₃.IsPrime := by
    rw [Ideal.span_singleton_prime h3_ne0]; refine ⟨h3_ne0, fun h3u ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp h3u; obtain ⟨a, b, hab⟩ := hR_repr w
      have h1 : ((3 * a - 1 : ℤ) : K) + ((6 * b : ℤ) : K) * ζ = 0 := by
        have hwK : (3 : K) * (w : K) = 1 := congrArg (Subtype.val : R → K) hw
        rw [hab] at hwK; push_cast; linear_combination hwK
      have h0 := (int_add_mul_primitiveRoot_four_eq_zero hζ h1).1; omega
    · obtain ⟨z, hxyz⟩ := hxy; obtain ⟨a, b, hx⟩ := hR_repr x
      obtain ⟨c, d, hy⟩ := hR_repr y; obtain ⟨e, f, hz⟩ := hR_repr z
      have hmulK : (x : K) * (y : K) = (3 : K) * (z : K) := congrArg (Subtype.val : R → K) hxyz
      have hlin : ((a * c - 4 * b * d - 3 * e : ℤ) : K) +
          ((2 * (a * d + b * c - 3 * f) : ℤ) : K) * ζ = 0 := by
        rw [hx, hy, hz] at hmulK; push_cast
        linear_combination hmulK - (4 * b * d : K) * primitiveRoot_four_sq hζ
      have hcoeff := int_add_mul_primitiveRoot_four_eq_zero hζ hlin
      have hnorm : (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2) = 3 * (3 * e ^ 2 + 12 * f ^ 2) := by
        have hc1 : a * c - 4 * b * d = 3 * e := by linarith [hcoeff.1]
        have hc2 : a * d + b * c = 3 * f := by linarith [hcoeff.2]
        linear_combination (a * c - 4 * b * d + 3 * e) * hc1 + 4 * (a * d + b * c + 3 * f) * hc2
      have hzmod : ((a : ZMod 3) ^ 2 + 4 * (b : ZMod 3) ^ 2) *
          ((c : ZMod 3) ^ 2 + 4 * (d : ZMod 3) ^ 2) = 0 := by
        have hc := congrArg (Int.cast : ℤ → ZMod 3) hnorm; push_cast at hc
        simpa [show (3 : ZMod 3) = 0 by decide] using hc
      have hzmod_pair : ∀ u v : ZMod 3, u ^ 2 + 4 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
      have mem_three : ∀ {t : R} {p q : ℤ}, (t : K) = p + q * (2 * ζ) →
          (p : ZMod 3) = 0 → (q : ZMod 3) = 0 → (3 : R) ∣ t := fun {t p q} ht hp hq ↦ by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hp hq
        obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq
        have hz_coe : (hζ.toInteger : K) = ζ := rfl
        have hq_coe : ((q' • hζ.toInteger : 𝓞 K) : K) = (q' : K) * ζ := by
          rw [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast,
            ← RingOfIntegers.coe_eq_algebraMap, hz_coe]
        have hmem : ((p' : K) + (q' : K) * (2 * ζ)) ∈ R :=
          (SetLike.ext_iff.mp hR_eq _).mpr <| NumberFieldOrder.mem_intAddMulOrder.mpr
            ⟨p', q' • hζ.toInteger, by rw [hq_coe]; ring⟩
        refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
        change (t : K) = (3 : K) * ((p' : K) + (q' : K) * (2 * ζ)); rw [ht]; push_cast; ring
      rcases mul_eq_zero.mp hzmod with hab0 | hcd0
      · exact Or.inl (mem_three hx (hzmod_pair _ _ hab0).1 (hzmod_pair _ _ hab0).2)
      · exact Or.inr (mem_three hy (hzmod_pair _ _ hcd0).1 (hzmod_pair _ _ hcd0).2)
  let ρ₃ : HeightOneSpectrum R := ⟨P₃, hP₃_prime, mt Ideal.span_singleton_eq_bot.mp h3_ne0⟩
  have hρ₃_not_le : ¬ subringConductorContraction R K ≤ ρ₃.asIdeal := fun hle ↦ by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hle h2_mem_cond)
    obtain ⟨a, b, hab⟩ := hR_repr w
    have hlin : ((2 - 3 * a : ℤ) : K) + ((-6 * b : ℤ) : K) * ζ = 0 := by
      have hwK : (2 : K) = (3 : K) * (w : K) := congrArg (Subtype.val : R → K) hw
      rw [hab] at hwK; push_cast; linear_combination hwK
    have h0 := (int_add_mul_primitiveRoot_four_eq_zero hζ hlin).1; omega
  exact ⟨hR_frac, ⟨ρ₂, hρ₂_le, fun hdvr ↦
      ((isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le
        R ρ₂).mp hdvr) hρ₂_le⟩,
    ⟨ρ₃, hρ₃_not_le,
      (isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le
        R ρ₃).mpr hρ₃_not_le⟩⟩

/-- **Erratum 2 counterexample (`Part1-FTO.tex`, line 419)**: in `CyclotomicField 4 ℚ`
with `R = ℤ[2i]` (`Algebra.adjoin ℤ {2 * ζ}`), both directions of "`R_ρ` is a DVR iff `c_R ⊆ ρ`"
fail: at `ρ₂ = (2, 2i)`, `c_R ∩ R ≤ ρ₂` yet `R_{ρ₂}` is not a DVR; at `ρ₃ = (3)`,
`¬ c_R ∩ R ≤ ρ₃` yet `R_{ρ₃}` is a DVR. -/
theorem erratum_conductor_dvr_counterexample :
    ∃ (ζ : CyclotomicField 4 ℚ), IsPrimitiveRoot ζ 4 ∧
      let R : Subring (CyclotomicField 4 ℚ) := (Algebra.adjoin ℤ ({2 * ζ} : Set _)).toSubring
      ∃ _ : IsFractionRing R (CyclotomicField 4 ℚ),
        (∃ ρ₂ : HeightOneSpectrum R,
          subringConductorContraction R (CyclotomicField 4 ℚ) ≤ ρ₂.asIdeal ∧
            ¬ IsDiscreteValuationRing (Localization.AtPrime ρ₂.asIdeal)) ∧
        (∃ ρ₃ : HeightOneSpectrum R,
          ¬ subringConductorContraction R (CyclotomicField 4 ℚ) ≤ ρ₃.asIdeal ∧
            IsDiscreteValuationRing (Localization.AtPrime ρ₃.asIdeal)) := by
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
    have halg : CyclotomicField.algebra 4 ℚ = DivisionRing.toRatAlgebra := by
      apply Algebra.algebra_ext; intro q
      exact RingHom.congr_fun (Subsingleton.elim (CyclotomicField.algebra 4 ℚ).algebraMap
        DivisionRing.toRatAlgebra.algebraMap) q
    exact halg ▸ CyclotomicField.isCyclotomicExtension 4 ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField 4 ℚ)
    (Set.mem_singleton 4) (by norm_num)
  exact ⟨ζ, hζ, erratum_of_isCyclotomicExtension hζ⟩
end ErratumCounterexample

end Papers.arxiv_2606_10521
