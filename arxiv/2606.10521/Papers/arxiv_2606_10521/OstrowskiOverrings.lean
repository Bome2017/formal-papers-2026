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

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2606_10521.SubringsAndDedekind
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Ostrowski Overring Correspondence and Ideal Extension-Contraction

Formalization of Section 2, Part 2 (lines 280–325) of `Part1-FTO.tex`
(`arXiv:2606.10521v1`). All declarations live inside `namespace Papers.arxiv_2606_10521`.

## Main declarations

- `ringOfIntegers_le_of_isDedekindDomain`, `ringOfIntegersInclusion`, `underRingOfIntegers`,
  `valuation_underRingOfIntegers_eq`, `localSubringAt_eq_of_isDedekindDomain`,
  `under_ringOfIntegers_injective`, `integralClosure_subring_eq_mul_ringOfIntegers`,
  `isDedekindDomain_subring_iff_ringOfIntegers_le`, `primeComplSubmonoid`, `overringOfPrimes`,
  `primesOfOverring`, `dedekindOverringOrderIso`: Ostrowski overring correspondence for Dedekind
  subrings of a number field `K`.
- `comap_ne_bot_of_ne_bot`, `count_normalizedFactors_comap_eq`,
  `count_normalizedFactors_comap_eq_zero`, `map_comap_eq_of_isDedekindDomain`,
  `quotientComap_surjective`, `absNorm_comap_eq_natCard_quotient`, `quotientComapEquivQuotient`:
  ideal extension, contraction, prime-factor multiplicity, norm, and quotient correspondence
  between `𝓞 K` and Dedekind overrings.

## Source correspondence

- Ostrowski overring correspondence (`\label{ROK}` and surrounding discussion, lines 280–316):
  `ringOfIntegers_le_of_isDedekindDomain`, `ringOfIntegersInclusion`, `underRingOfIntegers`,
  `valuation_underRingOfIntegers_eq`, `localSubringAt_eq_of_isDedekindDomain`,
  `under_ringOfIntegers_injective`, `integralClosure_subring_eq_mul_ringOfIntegers`,
  `isDedekindDomain_subring_iff_ringOfIntegers_le`, `primeComplSubmonoid`, `overringOfPrimes`,
  `primesOfOverring`, `dedekindOverringOrderIso`.
- `\label{Idealupdown}` (lines 318–325): `comap_ne_bot_of_ne_bot`,
  `count_normalizedFactors_comap_eq`, `count_normalizedFactors_comap_eq_zero`,
  `map_comap_eq_of_isDedekindDomain`, `quotientComap_surjective`,
  `absNorm_comap_eq_natCard_quotient`, `quotientComapEquivQuotient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

section OstrowskiCorrespondence


variable {K : Type*} [Field K]

private lemma isIntegral_subring_of_isIntegral_int {S : Subring K} {x : K}
    (hx : IsIntegral ℤ x) : IsIntegral S x := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map (Int.castRingHom S), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap S K).comp (Int.castRingHom S) = algebraMap ℤ K := RingHom.ext_int _ _
  rwa [hcomp]

/-- Any Dedekind domain `S ≤ K` with fraction field `K` contains the ring of integers
`(integralClosure ℤ K).toSubring`. -/
theorem ringOfIntegers_le_of_isDedekindDomain (S : Subring K)
    [IsDedekindDomain S] [IsFractionRing S K] : (integralClosure ℤ K).toSubring ≤ S := by
  intro x hx
  have hxS : IsIntegral S x := isIntegral_subring_of_isIntegral_int hx
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance hxS
  exact hy ▸ y.2

/-- The canonical inclusion `𝓞 K →+* S` when `(integralClosure ℤ K).toSubring ≤ S`. -/
def ringOfIntegersInclusion (S : Subring K) (hS : (integralClosure ℤ K).toSubring ≤ S) :
    𝓞 K →+* S :=
  (algebraMap (𝓞 K) K).codRestrict S (fun x ↦ hS x.2)

/-- Definitional characterization of `ringOfIntegersInclusion`. -/
lemma ringOfIntegersInclusion_def (S : Subring K) (hS : (integralClosure ℤ K).toSubring ≤ S) :
    ringOfIntegersInclusion S hS = (algebraMap (𝓞 K) K).codRestrict S (fun x ↦ hS x.2) :=
  rfl

/-- Coercing `ringOfIntegersInclusion S hS x` back to `K` gives `(x : K)`. -/
@[simp, grind =] lemma coe_ringOfIntegersInclusion (S : Subring K)
    (hS : (integralClosure ℤ K).toSubring ≤ S) (x : 𝓞 K) :
    (ringOfIntegersInclusion S hS x : K) = (x : K) :=
  rfl

variable [NumberField K]

/-- Contracting a nonzero ideal `I` of an overring `S` of `𝓞 K` inside `K` gives a nonzero
ideal of `𝓞 K`. -/
theorem comap_ne_bot_of_ne_bot (S : Subring K) (hS : (integralClosure ℤ K).toSubring ≤ S)
    {I : Ideal S} (hI : I ≠ ⊥) :
    I.comap (ringOfIntegersInclusion S hS) ≠ ⊥ := by
  obtain ⟨s, hsI, hs0⟩ := I.ne_bot_iff.mp hI
  obtain ⟨a, b, hb, hs_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (s : K)
  have hb0 : (b : K) ≠ 0 :=
    (map_ne_zero_iff _ (RingOfIntegers.coe_injective)).mpr (nonZeroDivisors.ne_zero hb)
  have hsK0 : (s : K) ≠ 0 := fun h ↦ hs0 (Subtype.ext h)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at hs_eq
    exact hsK0 hs_eq.symm
  have habs : ringOfIntegersInclusion S hS a = ringOfIntegersInclusion S hS b * s := by
    apply Subtype.ext
    rw [Subring.coe_mul, coe_ringOfIntegersInclusion, coe_ringOfIntegersInclusion, ← hs_eq,
      mul_div_cancel₀ _ hb0]
  intro hbot
  have ha_mem : a ∈ I.comap (ringOfIntegersInclusion S hS) := by
    rw [Ideal.mem_comap, habs]
    exact I.mul_mem_left _ hsI
  exact ha0 (Ideal.mem_bot.mp (hbot ▸ ha_mem))

/-- The height-one prime ideal of `𝓞 K` lying under a height-one prime ideal `p` of a Dedekind
subring `S ≤ K` with fraction field `K`. -/
noncomputable def underRingOfIntegers (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (p : IsDedekindDomain.HeightOneSpectrum S) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  IsDedekindDomain.HeightOneSpectrum.comapOfNeBot
    (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))
    p (comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) p.ne_bot)

/-- Definitional characterization of `underRingOfIntegers`. -/
lemma underRingOfIntegers_def (S : Subring K) [IsDedekindDomain S] [IsFractionRing S K]
    (p : IsDedekindDomain.HeightOneSpectrum S) :
    underRingOfIntegers S p = IsDedekindDomain.HeightOneSpectrum.comapOfNeBot
      (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))
      p (comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) p.ne_bot) :=
  rfl

/-- The underlying ideal of `underRingOfIntegers S p` is the contraction of `p.asIdeal` to
`𝓞 K`. -/
@[simp, grind =] lemma underRingOfIntegers_asIdeal (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (p : IsDedekindDomain.HeightOneSpectrum S) :
    (underRingOfIntegers S p).asIdeal =
      p.asIdeal.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) :=
  IsDedekindDomain.HeightOneSpectrum.comapOfNeBot_asIdeal _ _ _

/-- The adic valuation on `K` induced by `underRingOfIntegers S p` agrees with the adic
valuation induced by `p`. -/
theorem valuation_underRingOfIntegers_eq (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (p : IsDedekindDomain.HeightOneSpectrum S) :
    (underRingOfIntegers S p).valuation K = p.valuation K := by
  refine Valuation.eq_valuation_of_forall_mem_asIdeal_iff (p.valuation_surjective K) fun r ↦ ?_
  rw [underRingOfIntegers_asIdeal, Ideal.mem_comap, ← p.valuation_lt_one_iff_mem (K := K)]
  rfl

/-- For a Dedekind subring `S ≤ K` with fraction field `K` and a nonzero prime `p` of `S`,
`localSubringAt S K p` equals `localSubringAt (𝓞 K) K (underRingOfIntegers S p)` and
their adic valuations on `K` agree. -/
theorem localSubringAt_eq_of_isDedekindDomain (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (p : IsDedekindDomain.HeightOneSpectrum S) :
    localSubringAt S K p =
      localSubringAt (𝓞 K) K (underRingOfIntegers S p) ∧
        (underRingOfIntegers S p).valuation K = p.valuation K := by
  refine ⟨?_, valuation_underRingOfIntegers_eq S p⟩
  rw [localSubringAt_eq_valuationSubring,
    localSubringAt_eq_valuationSubring, valuation_underRingOfIntegers_eq S p]

/-- Contraction of nonzero prime ideals `underRingOfIntegers S : HeightOneSpectrum S →
HeightOneSpectrum (𝓞 K)` is injective. -/
theorem under_ringOfIntegers_injective (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] : Function.Injective (underRingOfIntegers S) := by
  intro p₁ p₂ h
  apply IsDedekindDomain.HeightOneSpectrum.valuation_injective (R := S) K
  rw [← valuation_underRingOfIntegers_eq S p₁, ← valuation_underRingOfIntegers_eq S p₂, h]

private lemma isFractionRing_of_ringOfIntegers_le (S : Subring K)
    (hS : (integralClosure ℤ K).toSubring ≤ S) : IsFractionRing S K := by
  refine IsFractionRing.of_field S K fun z ↦ ?_
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  refine ⟨⟨(a : K), hS a.2⟩, ⟨(b : K), hS b.2⟩, ?_⟩
  exact hab.symm

private lemma isDedekindDomain_of_ringOfIntegers_le (S : Subring K)
    (hS : (integralClosure ℤ K).toSubring ≤ S) : IsDedekindDomain S := by
  let _ : IsFractionRing S K := isFractionRing_of_ringOfIntegers_le S hS
  let _ : IsNoetherianRing S := isNoetherianRing_of_subring_numberField S
  let _ : Ring.DimensionLEOne S := dimensionLEOne_of_subring_numberField S
  let A : Subalgebra (𝓞 K) K :=
    { S with algebraMap_mem' := fun r ↦ hS r.2 }
  have hIC : IsIntegrallyClosed S :=
    (Subalgebra.isIntegrallyClosed_overring A).of_equiv (RingEquiv.subringCongr rfl)
  exact (isDedekindDomain_iff S K).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun {_} ↦ (isIntegrallyClosed_iff K).mp hIC⟩

/-- A subring `S ≤ K` with fraction field `K` is a Dedekind domain if and only if it contains
the ring of integers `(integralClosure ℤ K).toSubring`. -/
theorem isDedekindDomain_subring_iff_ringOfIntegers_le (S : Subring K) [IsFractionRing S K] :
    IsDedekindDomain S ↔ (integralClosure ℤ K).toSubring ≤ S :=
  ⟨fun _ ↦ ringOfIntegers_le_of_isDedekindDomain S,
    fun hS ↦ isDedekindDomain_of_ringOfIntegers_le S hS⟩

/-- For any subring `R` of a number field `K`, the integral closure of `R` in `K` equals the
`ℤ`-submodule product `R * 𝓞 K`. -/
theorem integralClosure_subring_eq_mul_ringOfIntegers (R : Subring K) :
    ((integralClosure R K).toSubmodule.restrictScalars ℤ : Submodule ℤ K) =
      R.toAddSubgroup.toIntSubmodule * (integralClosure ℤ K).toSubmodule := by
  let M : Submodule ℤ K := R.toAddSubgroup.toIntSubmodule * (integralClosure ℤ K).toSubmodule
  let S : Subring K :=
    { carrier := M
      one_mem' := by
        change (1 : K) ∈ M
        simpa only [mul_one] using
          Submodule.mul_mem_mul (show (1 : K) ∈ R.toAddSubgroup.toIntSubmodule from R.one_mem)
            (show (1 : K) ∈ (integralClosure ℤ K).toSubmodule from
              (integralClosure ℤ K).one_mem)
      mul_mem' := fun {a b} ha hb ↦ by
        change a * b ∈ M
        refine Submodule.mul_induction_on ha (fun r hr y hy ↦ ?_)
          (fun _ _ h₁ h₂ ↦ ?_)
        · refine Submodule.mul_induction_on hb (fun r' hr' y' hy' ↦ ?_)
            (fun _ _ h₁ h₂ ↦ ?_)
          · have hrr' : r * r' ∈ R.toAddSubgroup.toIntSubmodule := R.mul_mem hr hr'
            have hyy' : y * y' ∈ (integralClosure ℤ K).toSubmodule :=
              (integralClosure ℤ K).mul_mem hy hy'
            have heq : (r * y) * (r' * y') = (r * r') * (y * y') := by ring
            rw [heq]
            exact Submodule.mul_mem_mul hrr' hyy'
          · rw [mul_add]
            exact M.add_mem h₁ h₂
        · rw [add_mul]
          exact M.add_mem h₁ h₂
      zero_mem' := M.zero_mem
      add_mem' := fun ha hb ↦ M.add_mem ha hb
      neg_mem' := fun ha ↦ M.neg_mem ha }
  have hOK_le : (integralClosure ℤ K).toSubring ≤ S := fun y hy ↦ by
    change y ∈ M
    simpa only [one_mul] using
      Submodule.mul_mem_mul (show (1 : K) ∈ R.toAddSubgroup.toIntSubmodule from R.one_mem)
        (show y ∈ (integralClosure ℤ K).toSubmodule from hy)
  have hR_le : R ≤ S := fun r hr ↦ by
    change r ∈ M
    simpa only [mul_one] using
      Submodule.mul_mem_mul (show r ∈ R.toAddSubgroup.toIntSubmodule from hr)
        (show (1 : K) ∈ (integralClosure ℤ K).toSubmodule from (integralClosure ℤ K).one_mem)
  have hS_frac : IsFractionRing S K := isFractionRing_of_ringOfIntegers_le S hOK_le
  have hS_dd : IsDedekindDomain S := isDedekindDomain_of_ringOfIntegers_le S hOK_le
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨p, hpm, hp⟩ := hx
    have hxS : IsIntegral S x := by
      refine ⟨p.map (Subring.inclusion hR_le), hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance hxS
    exact hy ▸ y.2
  · intro x hx
    refine Submodule.mul_induction_on hx (fun r hr y hy ↦ ?_)
      (fun _ _ h₁ h₂ ↦ (integralClosure R K).add_mem h₁ h₂)
    have hr_int : IsIntegral R r := ⟨Polynomial.X - Polynomial.C ⟨r, hr⟩,
      Polynomial.monic_X_sub_C _, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        exact sub_self r⟩
    have hy_int : IsIntegral R y := isIntegral_subring_of_isIntegral_int hy
    exact (integralClosure R K).mul_mem hr_int hy_int

variable (K) in
/-- The submonoid `J_M = {x ∈ 𝓞 K | x ≠ 0 ∧ ∀ v ∈ M, x ∉ v}` of nonzero algebraic integers
avoiding all primes in `M`. -/
def primeComplSubmonoid (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submonoid (𝓞 K) where
  carrier := {x : 𝓞 K | x ≠ 0 ∧ ∀ v ∈ M, x ∉ v.asIdeal}
  mul_mem' ha hb := ⟨mul_ne_zero ha.1 hb.1,
    fun v hv hab ↦ (v.isPrime.mem_or_mem hab).elim (ha.2 v hv) (hb.2 v hv)⟩
  one_mem' := ⟨one_ne_zero, fun v _ h1 ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)⟩

/-- Membership in `primeComplSubmonoid K M`. -/
@[simp, grind =] lemma mem_primeComplSubmonoid_iff
    {M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {x : 𝓞 K} :
    x ∈ primeComplSubmonoid K M ↔ x ≠ 0 ∧ ∀ v ∈ M, x ∉ v.asIdeal :=
  Iff.rfl

/-- Every element of `primeComplSubmonoid K M` is a non-zero-divisor in `𝓞 K`. -/
lemma primeComplSubmonoid_le_nonZeroDivisors
    (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    primeComplSubmonoid K M ≤ (𝓞 K)⁰ :=
  fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero hx.1

variable (K) in
/-- The Dedekind overring `J_M⁻¹ 𝓞 K ⊆ K` attached to a subset `M` of nonzero prime ideals of
`𝓞 K`. -/
noncomputable def overringOfPrimes (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Subring K :=
  (Localization.subalgebra.ofField K (primeComplSubmonoid K M)
    (primeComplSubmonoid_le_nonZeroDivisors M)).toSubring

/-- Definitional characterization of `overringOfPrimes`. -/
lemma overringOfPrimes_def (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    overringOfPrimes K M = (Localization.subalgebra.ofField K (primeComplSubmonoid K M)
      (primeComplSubmonoid_le_nonZeroDivisors M)).toSubring :=
  rfl

/-- Membership in `overringOfPrimes K M`. -/
@[simp, grind =] lemma mem_overringOfPrimes_iff
    {M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {x : K} :
    x ∈ overringOfPrimes K M ↔
      ∃ a : 𝓞 K, ∃ s ∈ primeComplSubmonoid K M,
        x = algebraMap (𝓞 K) K a * (algebraMap (𝓞 K) K s)⁻¹ :=
  ⟨fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩, fun ⟨a, s, hs, hx⟩ ↦ ⟨a, s, hs, hx⟩⟩

/-- Every `overringOfPrimes K M` contains the ring of integers `(integralClosure ℤ K).toSubring`. -/
theorem ringOfIntegers_le_overringOfPrimes
    (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (integralClosure ℤ K).toSubring ≤ overringOfPrimes K M := by
  intro x hx
  exact mem_overringOfPrimes_iff.mpr ⟨⟨x, hx⟩, 1, (primeComplSubmonoid K M).one_mem, by simp⟩

/-- `K` is the fraction field of `overringOfPrimes K M`. -/
instance isFractionRing_overringOfPrimes
    (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsFractionRing (overringOfPrimes K M) K :=
  isFractionRing_of_ringOfIntegers_le _ (ringOfIntegers_le_overringOfPrimes M)

/-- `overringOfPrimes K M` is a Dedekind domain. -/
theorem isDedekindDomain_overringOfPrimes
    (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsDedekindDomain (overringOfPrimes K M) :=
  isDedekindDomain_of_ringOfIntegers_le _ (ringOfIntegers_le_overringOfPrimes M)

private lemma exists_generator_pow_of_ne_bot (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥) :
    ∃ (n : ℕ) (s : 𝓞 K), 0 < n ∧ s ≠ 0 ∧ I ^ n = Ideal.span {s} := by
  let c : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  let n : ℕ := orderOf c
  have hn_pos : 0 < n := orderOf_pos_iff.mpr (isOfFinOrder_of_finite c)
  have hmk_one : ClassGroup.mk0
      (⟨I ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hI0)⟩ : (Ideal (𝓞 K))⁰) = 1 := by
    have hpow : (⟨I ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hI0)⟩ :
        (Ideal (𝓞 K))⁰) = (⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩ : (Ideal (𝓞 K))⁰) ^ n :=
      Subtype.ext rfl
    rw [hpow, map_pow]
    exact pow_orderOf_eq_one c
  have hprinc : Submodule.IsPrincipal (I ^ n) :=
    (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hI0))).mp hmk_one
  refine ⟨n, Submodule.IsPrincipal.generator (I ^ n), hn_pos, ?_,
    (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  intro h0
  exact pow_ne_zero n hI0 (by
    rw [← Submodule.IsPrincipal.span_singleton_generator (I ^ n), h0]; simp)

/-- `overringOfPrimes K M` coincides with the intersection of the localizations of `𝓞 K` at all
primes `v ∈ M`. -/
theorem overringOfPrimes_eq_iInf (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    overringOfPrimes K M =
      ⨅ v ∈ M, localSubringAt (𝓞 K) K v := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun v hv x hx ↦ ?_
    obtain ⟨a, s, hs, rfl⟩ := mem_overringOfPrimes_iff.mp hx
    exact mem_localSubringAt_iff.mpr ⟨a, s, hs.2 v hv, rfl⟩
  · intro x hx
    rw [Subring.mem_iInf] at hx
    have hx_val : ∀ v ∈ M, v.valuation K x ≤ 1 := fun v hv ↦ by
      have hxv := Subring.mem_iInf.mp (hx v) hv
      rwa [localSubringAt_eq_valuationSubring] at hxv
    let I : Ideal (𝓞 K) := Algebra.denIdeal K x
    have hI0 : I ≠ ⊥ := Algebra.denIdeal_ne_bot K (𝓞 K)⁰ x
    obtain ⟨n, s, hn_pos, hs0, hs_span⟩ := exists_generator_pow_of_ne_bot I hI0
    have hs_mem_I : s ∈ I := Ideal.pow_le_self hn_pos.ne'
      (hs_span ▸ Ideal.mem_span_singleton_self s)
    have hs_not_mem : ∀ v ∈ M, s ∉ v.asIdeal := fun v hv hs_v ↦
      IsDedekindDomain.denIdeal_not_le K (hx_val v hv)
        (v.isPrime.le_of_pow_le (hs_span ▸ (Ideal.span_singleton_le_iff_mem _).mpr hs_v))
    obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hs_mem_I
    have hsK0 : algebraMap (𝓞 K) K s ≠ 0 :=
      (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hs0
    refine mem_overringOfPrimes_iff.mpr ⟨a, s, ⟨hs0, hs_not_mem⟩, ?_⟩
    calc x = algebraMap (𝓞 K) K s * x * (algebraMap (𝓞 K) K s)⁻¹ := by
          rw [mul_assoc, mul_comm x _, ← mul_assoc, mul_inv_cancel₀ hsK0, one_mul]
      _ = algebraMap (𝓞 K) K a * (algebraMap (𝓞 K) K s)⁻¹ := by rw [ha]

/-- The set of height-one primes of `𝓞 K` lying under the nonzero prime ideals of a Dedekind
subring `S ≤ K` with fraction field `K`. -/
noncomputable def primesOfOverring (S : Subring K) [IsDedekindDomain S] [IsFractionRing S K] :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  Set.range (underRingOfIntegers S)

/-- Definitional characterization of `primesOfOverring`. -/
lemma primesOfOverring_def (S : Subring K) [IsDedekindDomain S] [IsFractionRing S K] :
    primesOfOverring S = Set.range (underRingOfIntegers S) :=
  rfl

/-- A height-one prime `v` of `𝓞 K` lies in `primesOfOverring S` if and only if
`S ≤ localSubringAt (𝓞 K) K v`. -/
theorem mem_primesOfOverring_iff (S : Subring K) [IsDedekindDomain S] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v ∈ primesOfOverring S ↔ S ≤ localSubringAt (𝓞 K) K v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    rw [← (localSubringAt_eq_of_isDedekindDomain S p).1]
    exact fun x hx ↦ algebraMap_mem_localSubringAt p ⟨x, hx⟩
  · intro hS_le
    have hval : ∀ s : S, v.valuation K (algebraMap S K s) ≤ 1 := fun s ↦ by
      have hs := hS_le s.2
      rwa [localSubringAt_eq_valuationSubring] at hs
    let P : Ideal S := Valuation.centerIdeal S (v.valuation K) hval
    have hP_prime : P.IsPrime := Valuation.isPrime_centerIdeal hval
    have hP_ne : P ≠ ⊥ := Valuation.centerIdeal_ne_bot hval
    let p : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hP_prime, hP_ne⟩
    refine ⟨p, ?_⟩
    ext r
    simp only [underRingOfIntegers_asIdeal, Ideal.mem_comap, p, P, Valuation.mem_centerIdeal]
    change v.valuation K (algebraMap (𝓞 K) K r) < 1 ↔ r ∈ v.asIdeal
    exact v.valuation_lt_one_iff_mem r

/-- Reconstructing a Dedekind subring `S ≤ K` with fraction field `K` from `primesOfOverring S`
recovers `S`. -/
@[simp] theorem overringOfPrimes_primesOfOverring (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] :
    overringOfPrimes K (primesOfOverring S) = S := by
  rw [overringOfPrimes_eq_iInf]
  refine le_antisymm ?_ (le_iInf₂ fun v hv ↦ (mem_primesOfOverring_iff S v).mp hv)
  conv_rhs => rw [← iInf_localSubringAt_eq_self S]
  refine le_iInf fun p ↦ ?_
  rw [(localSubringAt_eq_of_isDedekindDomain S p).1]
  exact iInf₂_le (underRingOfIntegers S p) ⟨p, rfl⟩

/-- The set of primes attached to `overringOfPrimes K M` equals `M`. -/
@[simp] theorem primesOfOverring_overringOfPrimes
    (M : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    let _ := isDedekindDomain_overringOfPrimes M
    primesOfOverring (overringOfPrimes K M) = M := by
  let _ := isDedekindDomain_overringOfPrimes M
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hvM
    have hle : overringOfPrimes K M ≤ localSubringAt (𝓞 K) K v :=
      (mem_primesOfOverring_iff _ v).mp hv
    obtain ⟨n, π, hn_pos, hπ0, hπ_span⟩ := exists_generator_pow_of_ne_bot v.asIdeal v.ne_bot
    have hπ_mem : π ∈ v.asIdeal := Ideal.pow_le_self hn_pos.ne'
      (hπ_span ▸ Ideal.mem_span_singleton_self π)
    have hπ_not_mem : ∀ w ∈ M, π ∉ w.asIdeal := fun w hw hπw ↦ by
      have hvw : v = w := IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top
          (w.isPrime.le_of_pow_le (hπ_span ▸ (Ideal.span_singleton_le_iff_mem _).mpr hπw)))
      exact hvM (hvw ▸ hw)
    have hinv_mem : (algebraMap (𝓞 K) K π)⁻¹ ∈ overringOfPrimes K M :=
      mem_overringOfPrimes_iff.mpr ⟨1, π, ⟨hπ0, hπ_not_mem⟩, by simp⟩
    have hval_le : v.valuation K (algebraMap (𝓞 K) K π)⁻¹ ≤ 1 := by
      have := hle hinv_mem
      rwa [localSubringAt_eq_valuationSubring] at this
    have hval_lt : v.valuation K (algebraMap (𝓞 K) K π) < 1 :=
      (v.valuation_lt_one_iff_mem π).mpr hπ_mem
    have hval_ne : v.valuation K (algebraMap (𝓞 K) K π) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hπ0)
    rw [map_inv₀] at hval_le
    exact (one_lt_inv₀ (zero_lt_iff.mpr hval_ne) |>.mpr hval_lt).not_ge hval_le
  · refine (mem_primesOfOverring_iff _ v).mpr ?_
    rw [overringOfPrimes_eq_iInf]
    exact iInf₂_le v hv

variable (K) in
/-- Ostrowski's order isomorphism between Dedekind subrings `S ≤ K` with fraction field `K`
and the dual lattice of subsets of `HeightOneSpectrum (𝓞 K)`. -/
noncomputable def dedekindOverringOrderIso :
    {S : Subring K // IsDedekindDomain S ∧ IsFractionRing S K} ≃o
      (Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))ᵒᵈ where
  toFun S :=
    let _ := S.2.1
    let _ := S.2.2
    OrderDual.toDual (primesOfOverring S.1)
  invFun M :=
    let _ := isDedekindDomain_overringOfPrimes (OrderDual.ofDual M)
    ⟨overringOfPrimes K (OrderDual.ofDual M), inferInstance, inferInstance⟩
  left_inv S := by
    let _ := S.2.1
    let _ := S.2.2
    exact Subtype.ext (overringOfPrimes_primesOfOverring S.1)
  right_inv M := by
    exact congrArg OrderDual.toDual (primesOfOverring_overringOfPrimes (OrderDual.ofDual M))
  map_rel_iff' {S₁ S₂} := by
    let _ := S₁.2.1
    let _ := S₁.2.2
    let _ := S₂.2.1
    let _ := S₂.2.2
    change primesOfOverring S₂.1 ⊆ primesOfOverring S₁.1 ↔ S₁.1 ≤ S₂.1
    refine ⟨fun hsub ↦ ?_, fun hle v hv ↦ ?_⟩
    · calc S₁.1 = overringOfPrimes K (primesOfOverring S₁.1) :=
            (overringOfPrimes_primesOfOverring S₁.1).symm
        _ = ⨅ v ∈ primesOfOverring S₁.1, localSubringAt (𝓞 K) K v :=
            overringOfPrimes_eq_iInf _
        _ ≤ ⨅ v ∈ primesOfOverring S₂.1, localSubringAt (𝓞 K) K v :=
            biInf_mono hsub
        _ = overringOfPrimes K (primesOfOverring S₂.1) := (overringOfPrimes_eq_iInf _).symm
        _ = S₂.1 := overringOfPrimes_primesOfOverring S₂.1
    · rw [mem_primesOfOverring_iff] at hv ⊢
      exact hle.trans hv

/-- Evaluating `dedekindOverringOrderIso K` on a Dedekind subring `S ≤ K` gives
`OrderDual.toDual (primesOfOverring S)`. -/
@[simp, grind =] lemma dedekindOverringOrderIso_apply (S : Subring K)
    [hS1 : IsDedekindDomain S] [hS2 : IsFractionRing S K] :
    dedekindOverringOrderIso K ⟨S, hS1, hS2⟩ = OrderDual.toDual (primesOfOverring S) :=
  rfl

/-- Evaluating the inverse of `dedekindOverringOrderIso K` on `M` gives `overringOfPrimes K`. -/
@[simp, grind =] lemma coe_dedekindOverringOrderIso_symm_apply
    (M : (Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))ᵒᵈ) :
    ((dedekindOverringOrderIso K).symm M : Subring K) =
      overringOfPrimes K (OrderDual.ofDual M) :=
  rfl


end OstrowskiCorrespondence

section IdealUpDown


variable {K : Type*} [Field K] [NumberField K]

private lemma map_asIdeal_eq_top_of_notMem_primesOfOverring (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ primesOfOverring S) :
    v.asIdeal.map (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) = ⊤ := by
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  let _ : Algebra (𝓞 K) S := ι.toAlgebra
  have : IsScalarTower (𝓞 K) S K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hnot_le : ¬ S ≤ localSubringAt (𝓞 K) K v := by
    rwa [← mem_primesOfOverring_iff S v]
  obtain ⟨b, hbS, hbv⟩ := Set.not_subset.mp hnot_le
  rw [SetLike.mem_coe, localSubringAt_eq_valuationSubring,
    ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff, not_le] at hbv
  exact IsDedekindDomain.HeightOneSpectrum.map_asIdeal_eq_top_of_one_lt_valuation (B := S) v
    (b := ⟨b, hbS⟩) hbv

private lemma map_denIdeal_eq_top_of_isDedekindDomain (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (x : S) :
    (Algebra.denIdeal (R := 𝓞 K) K (x : K)).map
      (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) = ⊤ := by
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  by_contra h
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ h
  have hD_ne : Algebra.denIdeal (R := 𝓞 K) K (x : K) ≠ ⊥ :=
    Algebra.denIdeal_ne_bot K (𝓞 K)⁰ (x : K)
  have hP_ne : P ≠ ⊥ := by
    intro hP0
    have hcomap_le : Algebra.denIdeal (R := 𝓞 K) K (x : K) ≤ P.comap ι :=
      Ideal.le_comap_map.trans (Ideal.comap_mono hle)
    rw [hP0, Ideal.comap_bot_of_injective ι (fun _ _ hab ↦
      RingOfIntegers.coe_injective (congrArg (Subtype.val : S → K) hab))] at hcomap_le
    exact hD_ne (le_bot_iff.mp hcomap_le)
  let p : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hP_max.isPrime, hP_ne⟩
  let v := underRingOfIntegers S p
  have hval : v.valuation K (x : K) ≤ 1 := by
    rw [valuation_underRingOfIntegers_eq S p]
    exact p.valuation_le_one x
  have hD_le : Algebra.denIdeal (R := 𝓞 K) K (x : K) ≤ v.asIdeal := by
    rw [underRingOfIntegers_asIdeal]
    exact Ideal.le_comap_map.trans (Ideal.comap_mono hle)
  exact IsDedekindDomain.denIdeal_not_le K hval hD_le

/-- Every ideal `I` of a Dedekind subring `S ≤ K` with fraction field `K` is generated by its
contraction `I ∩ 𝓞 K`. -/
theorem map_comap_eq_of_isDedekindDomain (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (I : Ideal S) :
    (I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))).map
      (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) = I := by
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  have key (d : 𝓞 K) (hd : d ∈ Algebra.denIdeal (R := 𝓞 K) K (x : K)) :
      ι d * x ∈ (I.comap ι).map ι := by
    obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hd
    have hι : ι d * x = ι a := Subtype.ext (by
      rw [Subring.coe_mul, coe_ringOfIntegersInclusion, coe_ringOfIntegersInclusion, ha])
    have ha_mem : a ∈ I.comap ι := by
      rw [Ideal.mem_comap, ← hι]
      exact I.mul_mem_left _ hx
    exact hι ▸ Ideal.mem_map_of_mem ι ha_mem
  have hsub : (Algebra.denIdeal (R := 𝓞 K) K (x : K)).map ι ≤ ((I.comap ι).map ι).colon {x} :=
    Ideal.map_le_iff_le_comap.mpr fun d hd ↦ by
      simpa only [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul] using key d hd
  have hmtop := map_denIdeal_eq_top_of_isDedekindDomain S x
  have h1 : (1 : S) * x ∈ (I.comap ι).map ι := by
    simpa only [smul_eq_mul] using
      Submodule.mem_colon_singleton.mp (hsub (hmtop.ge Submodule.mem_top))
  simpa using h1

private lemma comap_le_pow_iff_le_pow (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] (I : Ideal S) (p : IsDedekindDomain.HeightOneSpectrum S) (k : ℕ) :
    I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) ≤
        (underRingOfIntegers S p).asIdeal ^ k ↔
      I ≤ p.asIdeal ^ k := by
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · have hmap := Ideal.map_mono (f := ι) h
    rw [map_comap_eq_of_isDedekindDomain S I, underRingOfIntegers_asIdeal, Ideal.map_pow] at hmap
    exact hmap.trans (Ideal.pow_right_mono Ideal.map_comap_le k)
  · rw [← (underRingOfIntegers S p).intValuation_le_pow_iff_mem,
      ← (underRingOfIntegers S p).valuation_of_algebraMap (K := K),
      valuation_underRingOfIntegers_eq S p]
    change p.valuation K (algebraMap S K (ι a)) ≤ _
    rw [p.valuation_of_algebraMap, p.intValuation_le_pow_iff_mem]
    exact h ha

/-- For a nonzero ideal `I` of a Dedekind subring `S ≤ K` with fraction field `K`, the
multiplicity of `underRingOfIntegers S p` in the prime factorization of `I ∩ 𝓞 K` equals
the multiplicity of `p` in `I`. -/
theorem count_normalizedFactors_comap_eq (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum S) :
    (UniqueFactorizationMonoid.normalizedFactors
        (I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)))).count
        (underRingOfIntegers S p).asIdeal =
      (UniqueFactorizationMonoid.normalizedFactors I).count p.asIdeal := by
  classical
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  have hI_comap : I.comap ι ≠ ⊥ :=
    comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) hI
  set n := (UniqueFactorizationMonoid.normalizedFactors I).count p.asIdeal
  have hle : I ≤ p.asIdeal ^ n := by
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero n p.ne_bot) hI,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.irreducible,
      normalize_eq, Multiset.nsmul_singleton, Multiset.le_iff_count]
    intro q
    rw [Multiset.count_replicate]
    split_ifs with hq
    · subst hq; rfl
    · exact Nat.zero_le _
  have hlt : ¬ I ≤ p.asIdeal ^ (n + 1) := by
    intro h
    have hdvd := Ideal.dvd_iff_le.mpr h
    have hle_cnt := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero (n + 1) p.ne_bot) hI).mp hdvd
    have hcnt := (Multiset.le_iff_count.mp hle_cnt) p.asIdeal
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.irreducible,
      normalize_eq, Multiset.nsmul_singleton, Multiset.count_replicate_self] at hcnt
    omega
  rw [← comap_le_pow_iff_le_pow S I p n] at hle
  rw [← comap_le_pow_iff_le_pow S I p (n + 1)] at hlt
  exact Ideal.count_normalizedFactors_eq hle hlt

/-- Primes of `𝓞 K` outside the image of `underRingOfIntegers S` have multiplicity `0` in
`I ∩ 𝓞 K`. -/
theorem count_normalizedFactors_comap_eq_zero (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ primesOfOverring S) :
    (UniqueFactorizationMonoid.normalizedFactors
        (I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)))).count
        v.asIdeal = 0 := by
  classical
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  have hI_comap : I.comap ι ≠ ⊥ :=
    comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) hI
  by_contra hne
  have hdvd : v.asIdeal ∣ I.comap ι :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne))
  obtain ⟨J, hJ⟩ := hdvd
  have hJ0 : J ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mul_bot] at hJ
    exact hI_comap hJ
  have hmap : I = J.map ι := by
    calc I = (I.comap ι).map ι := (map_comap_eq_of_isDedekindDomain S I).symm
      _ = (v.asIdeal * J).map ι := by rw [hJ]
      _ = v.asIdeal.map ι * J.map ι := Ideal.map_mul ι v.asIdeal J
      _ = ⊤ * J.map ι := by rw [map_asIdeal_eq_top_of_notMem_primesOfOverring S hv]
      _ = J.map ι := Ideal.top_mul _
  have hJ_le : J ≤ I.comap ι := by
    rw [hmap]
    exact Ideal.le_comap_map
  have h_eq : v.asIdeal * J = J :=
    le_antisymm Ideal.mul_le_right (hJ ▸ hJ_le)
  have hcnt := congrArg (fun L : Ideal (𝓞 K) ↦
    (UniqueFactorizationMonoid.normalizedFactors L).count v.asIdeal) h_eq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul v.ne_bot hJ0, Multiset.count_add,
    UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible, normalize_eq,
    Multiset.count_singleton_self] at hcnt
  omega

/-- For a nonzero ideal `I` of a Dedekind subring `S ≤ K` with fraction field `K`, the map
`𝓞 K →+* S ⧸ I` is surjective. -/
theorem quotientComap_surjective (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk I).comp
      (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))) := by
  classical
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  intro q
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  let D : Ideal (𝓞 K) := Algebra.denIdeal (R := 𝓞 K) K (s : K)
  let J : Ideal (𝓞 K) := I.comap ι
  have hcop : IsCoprime D J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hJ_ne : J ≠ ⊥ := comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) hI
    have hM_ne : M ≠ ⊥ := fun h0 ↦ hJ_ne (le_bot_iff.mp (h0 ▸ (le_sup_right.trans hle)))
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨M, hM_max.isPrime, hM_ne⟩
    have hv_mem : v ∈ primesOfOverring S := by
      by_contra hv_not
      have hcnt := count_normalizedFactors_comap_eq_zero S hI hv_not
      have hdvd : v.asIdeal ∣ J := Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)
      have hmem := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hJ_ne).mpr
        ⟨v.prime, hdvd⟩
      exact (Multiset.count_pos.mpr hmem).ne' hcnt
    have hS_le := (mem_primesOfOverring_iff S v).mp hv_mem
    have hval_le : v.valuation K (s : K) ≤ 1 := by
      have := hS_le s.2
      rwa [localSubringAt_eq_valuationSubring] at this
    exact IsDedekindDomain.denIdeal_not_le K hval_le (le_sup_left.trans hle)
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  obtain ⟨b, hbD, j, hjJ, hbj⟩ := Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top :
    (1 : 𝓞 K) ∈ D ⊔ J)
  obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hbD
  refine ⟨a, ?_⟩
  change Ideal.Quotient.mk I (ι a) = Ideal.Quotient.mk I s
  symm
  rw [Ideal.Quotient.eq]
  have hιa : ι a = ι b * s := Subtype.ext (by
    rw [Subring.coe_mul, coe_ringOfIntegersInclusion, coe_ringOfIntegersInclusion, ha])
  have h1 : (1 : S) = ι b + ι j := by
    simpa only [← map_add, map_one] using congrArg ι hbj.symm
  have hsub : s - ι a = ι j * s := by
    calc s - ι a = (1 - ι b) * s := by rw [hιa]; ring
      _ = ι j * s := by rw [h1, add_sub_cancel_left]
  rw [hsub]
  exact I.mul_mem_right s hjJ

/-- For any nonzero ideal `I` of a Dedekind subring `S ≤ K` with fraction field `K`,
`𝓞 K ⧸ (I ∩ 𝓞 K) ≃+* S ⧸ I`. -/
noncomputable def quotientComapEquivQuotient (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥) :
    (𝓞 K ⧸ I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))) ≃+*
      (S ⧸ I) :=
  let ι := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  let φ : 𝓞 K →+* S ⧸ I := (Ideal.Quotient.mk I).comp ι
  have hker : RingHom.ker φ = I.comap ι := by
    ext a
    simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientComap_surjective S hI))

/-- Evaluating `quotientComapEquivQuotient S hI` on the residue of `a : 𝓞 K` gives the
residue of `a` in `S ⧸ I`. -/
@[simp, grind =] lemma quotientComapEquivQuotient_mk (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥) (a : 𝓞 K) :
    quotientComapEquivQuotient S hI (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk I (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S) a) :=
  rfl

/-- Evaluating the inverse of `quotientComapEquivQuotient S hI` on the residue of `a : 𝓞 K`
returns the residue of `a` in `𝓞 K ⧸ (I ∩ 𝓞 K)`. -/
@[simp, grind =] lemma quotientComapEquivQuotient_symm_mk (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥) (a : 𝓞 K) :
    (quotientComapEquivQuotient S hI).symm
        (Ideal.Quotient.mk I
          (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S) a)) =
      Ideal.Quotient.mk _ a := by
  rw [← quotientComapEquivQuotient_mk S hI a, (quotientComapEquivQuotient S hI).symm_apply_apply]

/-- For a nonzero ideal `I` of a Dedekind subring `S ≤ K` with fraction field `K`,
`Ideal.absNorm (I ∩ 𝓞 K) = Nat.card (S ⧸ I)`. -/
theorem absNorm_comap_eq_natCard_quotient (S : Subring K) [IsDedekindDomain S]
    [IsFractionRing S K] {I : Ideal S} (hI : I ≠ ⊥) :
    Ideal.absNorm (I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S))) =
      Nat.card (S ⧸ I) := by
  have hne : I.comap (ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)) ≠ ⊥ :=
    comap_ne_bot_of_ne_bot S (ringOfIntegers_le_of_isDedekindDomain S) hI
  rw [Ideal.absNorm_of_ne_bot hne, Submodule.cardQuot_apply]
  exact Nat.card_congr (quotientComapEquivQuotient S hI).toEquiv


end IdealUpDown

end Papers.arxiv_2606_10521
