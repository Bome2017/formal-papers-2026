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

public import Papers.arxiv_2606_10521.ConductorAndLocalization

import PaperLib.RingTheory.Ideal.PrimaryDecomposition
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.Ideal.Quotient.Semilocal

/-!
# Irreducible Orders, First Decomposition, and Separation Lemma 1

Formalization of Section 3, Part 2 (lines 476–580 of
`Part1-FTO.tex`, `arXiv:2606.10521v1`) inside
`namespace Papers.arxiv_2606_10521`: irreducible domains/orders (`IsIrreducibleDomain`,
`IsIrreducibleOrder`, `singularPrimesOrderFinset`), First Decomposition (`orderComponent`,
`eq_integralClosure_inf_iInf_singularPrimes`, `toRingOfIntegers_eq_iInf_orderComponent`,
`isIrreducibleOrder_orderComponent`), and Separation Lemma 1 (`isCoprime_conductor_orderComponent`,
`conductor_eq_prod_orderComponent`, `index_eq_prod_orderComponent`). Separation Lemma 2, the
Euclid property, and the Fundamental Theorem of Orders live in
`Papers.arxiv_2606_10521.FundamentalTheoremOfOrders`.

Source correspondence: lines 476–483 (`IsIrreducibleDomain`, `IsIrreducibleOrder`);
`\label{FirstDecomp}` 484–496 (`eq_integralClosure_inf_iInf_singularPrimes`, `orderComponent`);
`\label{SEPARATION LEMMA}` 499–580 (`conductor_eq_prod_orderComponent`,
`index_eq_prod_orderComponent`). Source discrepancies: none for lines 476–580.
-/

public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped NumberField nonZeroDivisors Pointwise

section Helpers

private def toSubalgebraEquivToSubring {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) : O.toSubalgebra ≃+* O.toSubalgebra.toSubring where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- `K` is the fraction field of `O.toSubalgebra.toSubring` for any order `O`. -/
theorem isFractionRing_toSubring {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) : IsFractionRing O.toSubalgebra.toSubring K :=
  IsFractionRing.of_field O.toSubalgebra.toSubring K fun z ↦
    let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := O.toSubalgebra) z
    ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, hab.symm⟩

/-- `K` is the fraction field of `localSubringAt R K ρ`. -/
theorem isFractionRing_localSubringAt {R : Type*} (K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (ρ : HeightOneSpectrum R) :
    IsFractionRing (localSubringAt R K ρ) K :=
  IsFractionRing.of_field _ K fun z ↦
    let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R) z
    ⟨⟨algebraMap R K a, algebraMap_mem_localSubringAt ρ a⟩,
      ⟨algebraMap R K b, algebraMap_mem_localSubringAt ρ b⟩, hab.symm⟩

/-- If `r ∈ ρ.asIdeal` is nonzero, then `(algebraMap R K r)⁻¹ ∉ localSubringAt R K ρ`. -/
theorem inv_notMem_localSubringAt_of_mem {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ρ : HeightOneSpectrum R} {r : R} (hr0 : r ≠ 0)
    (hr : r ∈ ρ.asIdeal) : (algebraMap R K r)⁻¹ ∉ localSubringAt R K ρ := by
  rintro ⟨a, s, hs, has⟩
  have h1 := congrArg (· * (algebraMap R K r * algebraMap R K s)) has
  have hr_ne : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
  have hs_ne : algebraMap R K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr fun h0 ↦ hs (h0 ▸ ρ.asIdeal.zero_mem)
  field_simp at h1
  exact hs (IsFractionRing.injective R K (h1.trans (by rw [mul_comm, ← map_mul])) ▸
    ρ.asIdeal.mul_mem_left a hr)

/-- Distinct height-one primes of `R` have distinct localizations inside `K`. -/
theorem localSubringAt_injective {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : Function.Injective (localSubringAt R K) := by
  intro ρ₁ ρ₂ h; ext x; by_cases hx0 : x = 0
  · subst hx0; simp
  · have hiff (ρ : HeightOneSpectrum R) :
        x ∈ ρ.asIdeal ↔ (algebraMap R K x)⁻¹ ∉ localSubringAt R K ρ :=
      ⟨inv_notMem_localSubringAt_of_mem hx0, fun hn ↦ by_contra fun hx ↦
        hn (mem_localSubringAt_iff.mpr ⟨1, x, hx, by simp⟩)⟩
    rw [hiff ρ₁, hiff ρ₂, h]

private lemma false_of_add_eq_one_mem_ideal {K : Type*} [Field K] {A : Subalgebra ℤ K}
    {P : Ideal A} (hP : P.IsPrime) {r₁ r₂ : 𝓞 K} (hr12 : r₁ + r₂ = 1)
    {h₁ : (r₁ : K) ∈ A} {h₂ : (r₂ : K) ∈ A}
    (hm₁ : (⟨(r₁ : K), h₁⟩ : A) ∈ P) (hm₂ : (⟨(r₂ : K), h₂⟩ : A) ∈ P) : False :=
  hP.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
    convert P.add_mem hm₁ hm₂ using 1
    exact Subtype.ext (congrArg (Subtype.val : 𝓞 K → K) hr12.symm))

private lemma existsUnique_iff_card_toFinset_eq_one {α : Type*} (s : Set α) (hs : s.Finite) :
    (∃! x, x ∈ s) ↔ hs.toFinset.card = 1 := by
  simp only [Finset.card_eq_one, Finset.ext_iff, Finset.mem_singleton, hs.mem_toFinset]
  exact ⟨fun ⟨a, ha, hu⟩ ↦ ⟨a, fun b ↦ ⟨fun hb ↦ hu b hb, (· ▸ ha)⟩⟩,
    fun ⟨a, h⟩ ↦ ⟨a, (h a).mpr rfl, fun b hb ↦ (h b).mp hb⟩⟩

end Helpers

section IrreducibleDomainsAndOrders

section Domain
variable (R : Type*) [CommRing R] [IsDomain R]
/-- An integral domain `R` is irreducible if it has a unique singular prime ideal (`|S(R)| = 1`).
-/
def IsIrreducibleDomain : Prop := ∃! ρ : HeightOneSpectrum R, ρ ∈ singularPrimes R
/-- Definitional characterization of `IsIrreducibleDomain`. -/
lemma isIrreducibleDomain_def :
    IsIrreducibleDomain R = (∃! ρ : HeightOneSpectrum R, ρ ∈ singularPrimes R) := Eq.refl _
variable {R}
/-- Characterization of `IsIrreducibleDomain R`. -/
@[simp, grind =] lemma isIrreducibleDomain_iff :
    IsIrreducibleDomain R ↔ ∃! ρ : HeightOneSpectrum R, ρ ∈ singularPrimes R := Iff.rfl
/-- Explicit non-DVR characterization of `IsIrreducibleDomain R`. -/
theorem isIrreducibleDomain_iff_existsUnique_not_dvr :
    IsIrreducibleDomain R ↔
      ∃! ρ : HeightOneSpectrum R, ¬ IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) :=
  Iff.rfl
end Domain

section NumberFieldSubring
variable {K : Type*} [Field K] [NumberField K]

/-- For a subring `R ≤ K` with `Frac(R) = K`,
`IsIrreducibleDomain R ↔ (singularPrimesFinset R).card = 1`. -/
theorem isIrreducibleDomain_iff_card_singularPrimesFinset_eq_one (R : Subring K)
    [IsFractionRing R K] : IsIrreducibleDomain R ↔ (singularPrimesFinset R).card = 1 :=
  existsUnique_iff_card_toFinset_eq_one (singularPrimes R) (finite_singularPrimes R)

/-- An order `O : NumberFieldOrder K` is irreducible if `O.toSubalgebra` is an irreducible
domain. -/
def IsIrreducibleOrder (O : NumberFieldOrder K) : Prop := IsIrreducibleDomain O.toSubalgebra
/-- Definitional characterization of `IsIrreducibleOrder`. -/
lemma isIrreducibleOrder_def (O : NumberFieldOrder K) :
    IsIrreducibleOrder O = IsIrreducibleDomain O.toSubalgebra := Eq.refl _
/-- Characterization of `IsIrreducibleOrder O`. -/
@[simp, grind =] lemma isIrreducibleOrder_iff (O : NumberFieldOrder K) :
    IsIrreducibleOrder O ↔ IsIrreducibleDomain O.toSubalgebra := Iff.rfl
private lemma moduleFinite_integralClosure_order (O : NumberFieldOrder K) :
    Module.Finite O.toSubalgebra (integralClosure O.toSubalgebra K) :=
  have _ : Module.Finite ℤ (integralClosure O.toSubalgebra K) := Module.Finite.equiv
    ({ (integralClosureEquiv O).symm.toAddEquiv with map_smul' := fun _ _ ↦ by simp } :
      𝓞 K ≃ₗ[ℤ] integralClosure O.toSubalgebra K)
  Module.Finite.of_restrictScalars_finite ℤ O.toSubalgebra (integralClosure O.toSubalgebra K)

/-- For a nonzero prime `ρ` of an order `O`, `Localization.AtPrime ρ.asIdeal` is a DVR iff
`¬ O.conductorContraction ≤ ρ.asIdeal`. -/
theorem isDiscreteValuationRing_localizationAtPrime_order_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) ↔
      ¬ O.conductorContraction ≤ ρ.asIdeal := by
  have _ := moduleFinite_integralClosure_order O
  rw [← subringConductorContraction_eq_conductorContraction O,
    ← isIntegrallyClosed_localizationAtPrime_iff (K := K) ρ]
  let Aₘ := Localization.AtPrime ρ.asIdeal
  let _ : IsNoetherianRing Aₘ :=
    IsLocalization.isNoetherianRing ρ.asIdeal.primeCompl Aₘ inferInstance
  let _ : Ring.DimensionLEOne Aₘ :=
    Ring.DimensionLEOne.localization Aₘ ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField Aₘ := IsLocalization.AtPrime.not_isField O.toSubalgebra ρ.ne_bot Aₘ
  have htfae : (IsIntegrallyClosed Aₘ ∧ ∃! P : Ideal Aₘ, P ≠ ⊥ ∧ P.IsPrime) ↔
      IsDiscreteValuationRing Aₘ := (IsDiscreteValuationRing.TFAE Aₘ hnf).out 4 1
  exact ⟨fun _ ↦ inferInstance, fun hIC ↦ htfae.mp ⟨hIC, IsLocalRing.maximalIdeal Aₘ,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf, inferInstance⟩,
    fun _ ⟨hP0, hPp⟩ ↦ IsLocalRing.eq_maximalIdeal (hPp.isMaximal hP0)⟩⟩

/-- Membership of `ρ : HeightOneSpectrum O.toSubalgebra` in `singularPrimes O.toSubalgebra` is
equivalent to `O.conductorContraction ≤ ρ.asIdeal`. -/
theorem mem_singularPrimes_order_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    ρ ∈ singularPrimes O.toSubalgebra ↔ O.conductorContraction ≤ ρ.asIdeal := by
  rw [mem_singularPrimes_iff, isDiscreteValuationRing_localizationAtPrime_order_iff O ρ, not_not]

/-- Membership of `ρ` in `singularPrimes O.toSubalgebra` is equivalent to `O.IsSingularPrime`. -/
theorem mem_singularPrimes_order_iff_isSingularPrime (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    ρ ∈ singularPrimes O.toSubalgebra ↔ O.IsSingularPrime ρ.asIdeal := by
  rw [mem_singularPrimes_order_iff, O.isSingularPrime_iff]
  exact ⟨fun h ↦ ⟨ρ.ne_bot, ρ.isPrime, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- The singular locus `singularPrimes O.toSubalgebra` of an order `O` is finite. -/
theorem finite_singularPrimes_order (O : NumberFieldOrder K) :
    (singularPrimes O.toSubalgebra).Finite :=
  have _ : Finite (O.toSubalgebra ⧸ O.conductorContraction) :=
    O.finite_quotient_of_ne_bot O.conductorContraction_ne_bot
  Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
    ((Ideal.finite_setOfPred_isMaximal_and_le O.conductorContraction).subset
      fun _ ⟨ρ, hρ, hreq⟩ ↦ hreq ▸ ⟨O.isMaximal_of_isPrime_ne_bot ρ.ne_bot,
        (mem_singularPrimes_order_iff O ρ).mp hρ⟩) (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)

/-- `singularPrimes O.toSubalgebra` packaged as a `Finset`. -/
noncomputable def singularPrimesOrderFinset (O : NumberFieldOrder K) :
    Finset (HeightOneSpectrum O.toSubalgebra) := (finite_singularPrimes_order O).toFinset
/-- Definitional characterization of `singularPrimesOrderFinset`. -/
lemma singularPrimesOrderFinset_def (O : NumberFieldOrder K) :
    singularPrimesOrderFinset O = (finite_singularPrimes_order O).toFinset := Eq.refl _
@[simp, grind =] lemma mem_singularPrimesOrderFinset_iff (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} :
    ρ ∈ singularPrimesOrderFinset O ↔ ρ ∈ singularPrimes O.toSubalgebra :=
  Set.Finite.mem_toFinset _
@[simp] lemma coe_singularPrimesOrderFinset (O : NumberFieldOrder K) :
    (singularPrimesOrderFinset O : Set (HeightOneSpectrum O.toSubalgebra)) =
      singularPrimes O.toSubalgebra := Set.Finite.coe_toFinset _
private lemma isDVR_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (e : A ≃+* B) [IsDiscreteValuationRing A] : IsDiscreteValuationRing B :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
private noncomputable def heightOneSpectrumOrderEquivSubring (O : NumberFieldOrder K) :
    HeightOneSpectrum O.toSubalgebra ≃ HeightOneSpectrum O.toSubalgebra.toSubring :=
  let e := toSubalgebraEquivToSubring O
  { toFun := fun ρ ↦ ⟨ρ.asIdeal.comap e.symm.toRingHom, Ideal.comap_isPrime _ _,
      fun h ↦ ρ.ne_bot <| le_bot_iff.mp fun x hx ↦ e.injective <| by
        simpa using Ideal.mem_bot.mp (h ▸ (hx : e x ∈ ρ.asIdeal.comap e.symm.toRingHom))⟩
    invFun := fun ρ' ↦ ⟨ρ'.asIdeal.comap e.toRingHom, Ideal.comap_isPrime _ _,
      fun h ↦ ρ'.ne_bot <| le_bot_iff.mp fun y hy ↦ by
        obtain ⟨x, rfl⟩ := e.surjective y
        simpa using Ideal.mem_bot.mp (h ▸ (hy : x ∈ ρ'.asIdeal.comap e.toRingHom))⟩
    left_inv := fun _ ↦ HeightOneSpectrum.ext (by ext _; rfl)
    right_inv := fun _ ↦ HeightOneSpectrum.ext (by ext _; rfl) }
private lemma localSubringAt_heightOneSpectrumOrderEquivSubring (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    let _ := isFractionRing_toSubring O
    localSubringAt O.toSubalgebra.toSubring K (heightOneSpectrumOrderEquivSubring O ρ) =
      localSubringAt O.toSubalgebra K ρ := by
  let _ := isFractionRing_toSubring O; ext x; simp only [mem_localSubringAt_iff]
  constructor <;> rintro ⟨a, s, hs, hx⟩ <;> exact ⟨⟨a.1, a.2⟩, ⟨s.1, s.2⟩, hs, hx⟩
private lemma mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    let _ := isFractionRing_toSubring O
    heightOneSpectrumOrderEquivSubring O ρ ∈ singularPrimes O.toSubalgebra.toSubring ↔
      ρ ∈ singularPrimes O.toSubalgebra := by
  let _ := isFractionRing_toSubring O
  have e : Localization.AtPrime (heightOneSpectrumOrderEquivSubring O ρ).asIdeal ≃+*
      Localization.AtPrime ρ.asIdeal :=
    (localSubringAtEquiv O.toSubalgebra.toSubring K _).symm.trans
      ((RingEquiv.subringCongr (localSubringAt_heightOneSpectrumOrderEquivSubring O ρ)).trans
        (localSubringAtEquiv O.toSubalgebra K ρ))
  simp only [mem_singularPrimes_iff]
  exact not_congr ⟨fun _ ↦ isDVR_of_ringEquiv e, fun _ ↦ isDVR_of_ringEquiv e.symm⟩

/-- `singularPrimesFinset O.toSubalgebra.toSubring` has the same cardinality as
`singularPrimesOrderFinset O`. -/
theorem card_singularPrimesFinset_toSubring_eq (O : NumberFieldOrder K) :
    let _ := isFractionRing_toSubring O
    (singularPrimesFinset O.toSubalgebra.toSubring).card =
      (singularPrimesOrderFinset O).card := by
  let _ := isFractionRing_toSubring O; let f := heightOneSpectrumOrderEquivSubring O
  refine Finset.card_bij (fun ρ' _ ↦ f.symm ρ') (fun ρ' hρ' ↦ ?_)
    (fun _ _ _ _ h ↦ f.symm.injective h) (fun ρ hρ ↦ ⟨f ρ, (mem_singularPrimesFinset_iff _).mpr
      ((mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff O ρ).mpr
        ((mem_singularPrimesOrderFinset_iff O).mp hρ)), f.symm_apply_apply ρ⟩)
  rw [mem_singularPrimesOrderFinset_iff]
  simpa [f] using (mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff O (f.symm ρ')).mp
    ((mem_singularPrimesFinset_iff _).mp hρ')

/-- `IsIrreducibleOrder O` iff `(singularPrimesOrderFinset O).card = 1`. -/
theorem isIrreducibleOrder_iff_card_singularPrimesOrderFinset_eq_one (O : NumberFieldOrder K) :
    IsIrreducibleOrder O ↔ (singularPrimesOrderFinset O).card = 1 :=
  existsUnique_iff_card_toFinset_eq_one (singularPrimes O.toSubalgebra)
    (finite_singularPrimes_order O)

/-- `IsIrreducibleOrder O` iff `(singularPrimesFinset O.toSubalgebra.toSubring).card = 1`. -/
theorem isIrreducibleOrder_iff_card_singularPrimesFinset_eq_one (O : NumberFieldOrder K) :
    let _ := isFractionRing_toSubring O
    IsIrreducibleOrder O ↔ (singularPrimesFinset O.toSubalgebra.toSubring).card = 1 := by
  dsimp only; rw [card_singularPrimesFinset_toSubring_eq,
    isIrreducibleOrder_iff_card_singularPrimesOrderFinset_eq_one]
end NumberFieldSubring

/-- The maximal order has no singular primes. -/
theorem singularPrimes_maximalNumberFieldOrder (K : Type*) [Field K] [NumberField K] :
    singularPrimes (maximalNumberFieldOrder K).toSubalgebra = ∅ := by
  ext ρ; simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_singularPrimes_order_iff,
    (maximalNumberFieldOrder K).conductorContraction_eq_top_iff.mpr rfl, top_le_iff]
  exact ρ.isPrime.ne_top

section NumberFieldSubring
variable {K : Type*} [Field K] [NumberField K]

/-- An order has nonempty singular locus iff it is not the maximal order. -/
theorem singularPrimes_order_nonempty_iff (O : NumberFieldOrder K) :
    (singularPrimes O.toSubalgebra).Nonempty ↔ O ≠ maximalNumberFieldOrder K := by
  refine ⟨fun ⟨ρ, hρ⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; rw [singularPrimes_maximalNumberFieldOrder] at hρ; exact hρ
  · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (mt O.conductorContraction_eq_top_iff.mp hne)
    exact ⟨⟨M, hM.isPrime, fun h0 ↦ O.conductorContraction_ne_bot (le_bot_iff.mp (h0 ▸ hle))⟩,
      (mem_singularPrimes_order_iff O _).mpr hle⟩

private lemma exists_ne_heightOneSpectrum_order (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) : ∃ ρ' : HeightOneSpectrum O.toSubalgebra, ρ' ≠ ρ := by
  have prime_above (p : ℕ) (hp : p.Prime) :
      ∃ τ : HeightOneSpectrum O.toSubalgebra, (p : O.toSubalgebra) ∈ τ.asIdeal := by
    have htop : Ideal.span {(p : O.toSubalgebra)} ≠ ⊤ := fun h1 ↦ by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp h1)
      have huK : algebraMap ℚ K (p : ℚ)⁻¹ = u := by
        rw [map_inv₀, eq_ratCast, Rat.cast_natCast]
        exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hu).symm).symm
      obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
        ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := K)).mp (huK ▸ O.isIntegral u))
      have hpq : (p : ℤ) * q = 1 := by exact_mod_cast (show (p : ℚ) * (q : ℚ) = 1 by
        rw [← eq_intCast (algebraMap ℤ ℚ) q, hq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)])
      exact hp.not_dvd_one
        ⟨q.natAbs, by simpa [Int.natAbs_mul] using (congrArg Int.natAbs hpq).symm⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ htop
    exact ⟨⟨M, hM.isPrime, (Submodule.ne_bot_iff _).mpr ⟨_, hle (Ideal.mem_span_singleton_self _),
      fun h0 ↦ hp.ne_zero (Nat.cast_eq_zero.mp (congrArg Subtype.val h0))⟩⟩,
      hle (Ideal.mem_span_singleton_self _)⟩
  obtain ⟨τ₂, h2⟩ := prime_above 2 Nat.prime_two; obtain ⟨τ₃, h3⟩ := prime_above 3 Nat.prime_three
  by_cases h : τ₂ = ρ
  · refine ⟨τ₃, fun heq ↦ τ₂.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
    subst h; exact (by norm_num : ((3 : ℕ) : O.toSubalgebra) - 2 = 1) ▸
      τ₂.asIdeal.sub_mem (heq ▸ h3) h2
  · exact ⟨τ₂, h⟩

/-- Equivalent "all other localizations are DVRs" characterization of `IsIrreducibleOrder`. -/
theorem isIrreducibleOrder_iff_existsUnique_forall_ne_dvr (O : NumberFieldOrder K) :
    IsIrreducibleOrder O ↔
      ∃! ρ : HeightOneSpectrum O.toSubalgebra,
        ∀ ρ' : HeightOneSpectrum O.toSubalgebra,
          ρ' ≠ ρ → IsDiscreteValuationRing (Localization.AtPrime ρ'.asIdeal) := by
  classical
  rw [isIrreducibleOrder_iff, isIrreducibleDomain_iff]
  refine ⟨fun ⟨ρ, hρ, huniq⟩ ↦ ⟨ρ, fun ρ' hne ↦ by_contra fun hdvr ↦ hne (huniq ρ' hdvr),
      fun τ hτ ↦ by_contra fun hne ↦ hρ (hτ ρ (Ne.symm hne))⟩,
    fun ⟨ρ, hρ, huniq⟩ ↦ ⟨ρ, fun hdvr ↦ ?_, fun τ hτ ↦ by_contra fun hne ↦ hτ (hρ τ hne)⟩⟩
  obtain ⟨ρ', hne⟩ := exists_ne_heightOneSpectrum_order O ρ
  exact hne (huniq ρ' fun τ _ ↦ by_contra fun hnot ↦
    if hτρ : τ = ρ then hnot (hτρ ▸ hdvr) else hnot (hρ τ hτρ))

/-- Every irreducible order is strictly smaller than the maximal order. -/
theorem IsIrreducibleOrder.ne_maximalNumberFieldOrder {O : NumberFieldOrder K}
    (hO : IsIrreducibleOrder O) : O ≠ maximalNumberFieldOrder K :=
  let ⟨ρ, hρ, _⟩ := (isIrreducibleOrder_iff O).mp hO
  (singularPrimes_order_nonempty_iff O).mp ⟨ρ, hρ⟩

/-- Every irreducible order has `O.toSubalgebra < (maximalNumberFieldOrder K).toSubalgebra`. -/
theorem IsIrreducibleOrder.toSubalgebra_lt_maximal {O : NumberFieldOrder K}
    (hO : IsIrreducibleOrder O) : O.toSubalgebra < (maximalNumberFieldOrder K).toSubalgebra := by
  rw [maximalNumberFieldOrder_toSubalgebra]
  exact lt_of_le_of_ne O.le_ringOfIntegers fun heq ↦ hO.ne_maximalNumberFieldOrder
    (NumberFieldOrder.ext (heq.trans (maximalNumberFieldOrder_toSubalgebra K).symm))

/-- If `O` is irreducible and `ρ ∈ singularPrimes O.toSubalgebra`, then
`singularPrimesOrderFinset O = {ρ}`. -/
theorem IsIrreducibleOrder.singularPrimesOrderFinset_eq_singleton {O : NumberFieldOrder K}
    (hO : IsIrreducibleOrder O) {ρ : HeightOneSpectrum O.toSubalgebra}
    (hρ : ρ ∈ singularPrimes O.toSubalgebra) : singularPrimesOrderFinset O = {ρ} := by
  obtain ⟨τ, hτ, huniq⟩ := (isIrreducibleOrder_iff O).mp hO; obtain rfl : ρ = τ := huniq ρ hρ
  ext σ; rw [mem_singularPrimesOrderFinset_iff, Finset.mem_singleton]
  exact ⟨fun hσ ↦ huniq σ hσ, (· ▸ hτ)⟩

end NumberFieldSubring

end IrreducibleDomainsAndOrders

section FirstDecomposition

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma mem_localSubringAt_of_notMem_singularPrimes_of_isIntegral (R : Subring K)
    [IsFractionRing R K] {ρ : HeightOneSpectrum R} (hρ : ρ ∉ singularPrimes R)
    {x : K} (hx : IsIntegral R x) : x ∈ localSubringAt R K ρ := by
  let _ : IsDiscreteValuationRing (Localization.AtPrime ρ.asIdeal) :=
    notMem_singularPrimes_iff.mp hρ
  have hIC : IsIntegrallyClosed (localSubringAt R K ρ) :=
    (inferInstance : IsIntegrallyClosed (Localization.AtPrime ρ.asIdeal)).of_equiv
      (localSubringAtEquiv R K ρ).symm
  have _ : IsFractionRing (localSubringAt R K ρ) K := isFractionRing_localSubringAt K ρ
  obtain ⟨p, hpm, hp⟩ := hx
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp hIC
    ⟨p.map (Subring.inclusion fun _ h ↦ algebraMap_mem_localSubringAt ρ ⟨_, h⟩), hpm.map _,
      by rwa [Polynomial.eval₂_map]⟩
  exact hy ▸ y.2

omit [NumberField K] in
/-- **First Decomposition (`\label{FirstDecomp}`, unconditional form)**:
`R = \overline{R} ∩ ⋂_{ρ ∈ S(R)} R_ρ`. -/
theorem eq_integralClosure_inf_iInf_singularPrimes (R : Subring K) [IsFractionRing R K] :
    R = (integralClosure R K).toSubring ⊓ ⨅ ρ ∈ singularPrimes R, localSubringAt R K ρ := by
  refine le_antisymm (le_inf (fun x hx ↦ Subalgebra.algebraMap_mem (integralClosure R K) ⟨x, hx⟩)
      (le_iInf₂ fun ρ _ x hx ↦ algebraMap_mem_localSubringAt ρ ⟨x, hx⟩)) fun x hx ↦ ?_
  rw [Subring.mem_inf, Subring.mem_iInf] at hx
  rw [← iInf_localSubringAt_eq_self R, Subring.mem_iInf]
  intro ρ; by_cases hρ : ρ ∈ singularPrimes R
  · exact Subring.mem_iInf.mp (hx.2 ρ) hρ
  · exact mem_localSubringAt_of_notMem_singularPrimes_of_isIntegral R hρ hx.1

omit [NumberField K] in
/-- **First Decomposition**: when `S(R)` is nonempty,
`R = ⋂_{ρ ∈ S(R)} (R_ρ ∩ \overline{R})`. -/
theorem eq_iInf_singularPrimes_inter_integralClosure (R : Subring K) [IsFractionRing R K]
    (hne : (singularPrimes R).Nonempty) :
    R = ⨅ ρ ∈ singularPrimes R, (localSubringAt R K ρ ⊓ (integralClosure R K).toSubring) := by
  conv_lhs => rw [eq_integralClosure_inf_iInf_singularPrimes R]
  ext x; simp only [Subring.mem_inf, Subring.mem_iInf]
  obtain ⟨ρ₀, hρ₀⟩ := hne
  exact ⟨fun ⟨hx₁, hx₂⟩ ρ hρ ↦ ⟨hx₂ ρ hρ, hx₁⟩, fun h ↦ ⟨(h ρ₀ hρ₀).2, fun ρ hρ ↦ (h ρ hρ).1⟩⟩

/-- The `ρ`-local order component `O_ρ ∩ 𝓞 K` associated to a nonzero prime `ρ` of `O`. -/
noncomputable def orderComponent (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) : NumberFieldOrder K :=
  let _ := isFractionRing_localSubringAt K ρ
  interRingOfIntegers (localSubringAt O.toSubalgebra K ρ)
/-- Definitional characterization of `orderComponent`. -/
lemma orderComponent_def (O : NumberFieldOrder K) (ρ : HeightOneSpectrum O.toSubalgebra) :
    orderComponent O ρ =
      let _ := isFractionRing_localSubringAt K ρ
      interRingOfIntegers (localSubringAt O.toSubalgebra K ρ) := Eq.refl _
@[simp, grind =] lemma mem_orderComponent_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) {x : K} :
    x ∈ (orderComponent O ρ).toSubalgebra ↔
      x ∈ localSubringAt O.toSubalgebra K ρ ∧ x ∈ integralClosure ℤ K := by
  let _ := isFractionRing_localSubringAt K ρ
  rw [orderComponent_def]; exact mem_interRingOfIntegers_iff
lemma mem_orderComponent_toRingOfIntegers_iff (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) {x : 𝓞 K} :
    x ∈ (orderComponent O ρ).toRingOfIntegers ↔
      (x : K) ∈ localSubringAt O.toSubalgebra K ρ := by
  rw [mem_toRingOfIntegers, mem_orderComponent_iff]; exact ⟨(·.1), fun h ↦ ⟨h, x.2⟩⟩

/-- Every order is contained in each of its `orderComponent`s. -/
theorem le_orderComponent (O : NumberFieldOrder K) (ρ : HeightOneSpectrum O.toSubalgebra) :
    O.toSubalgebra ≤ (orderComponent O ρ).toSubalgebra := fun x hx ↦
  (mem_orderComponent_iff O ρ).mpr
    ⟨algebraMap_mem_localSubringAt ρ ⟨x, hx⟩, O.le_ringOfIntegers hx⟩

/-- For a regular prime `ρ ∉ singularPrimes O.toSubalgebra`, `orderComponent O ρ` is the maximal
order. -/
theorem orderComponent_eq_maximal_of_notMem {O : NumberFieldOrder K}
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∉ singularPrimes O.toSubalgebra) :
    orderComponent O ρ = maximalNumberFieldOrder K := by
  apply NumberFieldOrder.ext; rw [maximalNumberFieldOrder_toSubalgebra]; ext x
  rw [mem_orderComponent_iff]; refine ⟨(·.2), fun hx ↦ ⟨?_, hx⟩⟩
  let _ := isFractionRing_toSubring O
  rw [← localSubringAt_heightOneSpectrumOrderEquivSubring O ρ]
  exact mem_localSubringAt_of_notMem_singularPrimes_of_isIntegral O.toSubalgebra.toSubring
    ((mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff O ρ).not.mpr hρ)
    (ringOfIntegers_le_integralClosure_subring O.toSubalgebra.toSubring hx)

/-- **First Decomposition for orders**: for all `O : NumberFieldOrder K`,
`O.toRingOfIntegers = ⨅ ρ ∈ singularPrimes O.toSubalgebra, (orderComponent O ρ).toRingOfIntegers`.
-/
theorem toRingOfIntegers_eq_iInf_orderComponent (O : NumberFieldOrder K) :
    O.toRingOfIntegers =
      ⨅ ρ ∈ singularPrimes O.toSubalgebra, (orderComponent O ρ).toRingOfIntegers := by
  let _ := isFractionRing_toSubring O
  ext x; simp only [mem_toRingOfIntegers, Algebra.mem_iInf]
  rw [show (x : K) ∈ O.toSubalgebra ↔ (x : K) ∈ O.toSubalgebra.toSubring from Iff.rfl,
    eq_integralClosure_inf_iInf_singularPrimes O.toSubalgebra.toSubring, Subring.mem_inf]
  simp only [Subring.mem_iInf]; let f := heightOneSpectrumOrderEquivSubring O
  refine ⟨fun ⟨_, h⟩ ρ hρ ↦ ?_, fun h ↦
      ⟨ringOfIntegers_le_integralClosure_subring O.toSubalgebra.toSubring x.2, fun ρ' hρ' ↦ ?_⟩⟩
  · rw [mem_orderComponent_iff, ← localSubringAt_heightOneSpectrumOrderEquivSubring O ρ]
    exact ⟨h (f ρ) ((mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff O ρ).mpr hρ), x.2⟩
  · have hmem := (mem_orderComponent_iff O (f.symm ρ')).mp (h (f.symm ρ')
      ((mem_singularPrimes_heightOneSpectrumOrderEquivSubring_iff O (f.symm ρ')).mp
        (by simpa [f] using hρ')))
    rw [← localSubringAt_heightOneSpectrumOrderEquivSubring O (f.symm ρ')] at hmem
    simpa [f] using hmem.1

/-- When `O ≠ maximalNumberFieldOrder K`,
`O.toSubalgebra = ⨅ ρ ∈ singularPrimes O.toSubalgebra, (orderComponent O ρ).toSubalgebra`. -/
theorem toSubalgebra_eq_iInf_orderComponent (O : NumberFieldOrder K)
    (hne : (singularPrimes O.toSubalgebra).Nonempty) :
    O.toSubalgebra = ⨅ ρ ∈ singularPrimes O.toSubalgebra, (orderComponent O ρ).toSubalgebra := by
  ext x; simp only [Algebra.mem_iInf, mem_orderComponent_iff]
  obtain ⟨ρ₀, hρ₀⟩ := hne
  refine ⟨fun hx ρ _ ↦ ⟨algebraMap_mem_localSubringAt ρ ⟨x, hx⟩, O.le_ringOfIntegers hx⟩,
    fun h ↦ ?_⟩
  let xOK : 𝓞 K := ⟨x, (h ρ₀ hρ₀).2⟩
  refine (O.mem_toRingOfIntegers (x := xOK)).mp ?_
  rw [toRingOfIntegers_eq_iInf_orderComponent O]; simp only [Algebra.mem_iInf]
  exact fun ρ hρ ↦ (mem_orderComponent_toRingOfIntegers_iff O ρ).mpr (h ρ hρ).1

private lemma orderComponent_unique_singularPrime_aux (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    ∃ ρ' : HeightOneSpectrum (orderComponent O ρ).toSubalgebra,
      ρ' ∈ singularPrimes (orderComponent O ρ).toSubalgebra ∧
        localSubringAt (orderComponent O ρ).toSubalgebra K ρ' =
          localSubringAt O.toSubalgebra K ρ ∧
        ∀ τ : HeightOneSpectrum (orderComponent O ρ).toSubalgebra,
          τ ∈ singularPrimes (orderComponent O ρ).toSubalgebra → τ = ρ' := by
  let _ := isFractionRing_localSubringAt K ρ; rw [orderComponent_def O ρ]
  let R := localSubringAt O.toSubalgebra K ρ; let O' := interRingOfIntegers R
  have _ : IsLocalRing R := (localSubringAtEquiv O.toSubalgebra K ρ).symm.isLocalRing
  have hcond_ne_top : subringConductorContraction R K ≠ ⊤ := fun htop ↦ by
    have hnf : ¬ IsField R := fun hf ↦ IsLocalization.AtPrime.not_isField O.toSubalgebra ρ.ne_bot
      (Localization.AtPrime ρ.asIdeal)
      ((localSubringAtEquiv O.toSubalgebra K ρ).symm.toMulEquiv.isField hf)
    let τ_R : HeightOneSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance,
      IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf⟩
    let e_loc : R ≃+* Localization.AtPrime τ_R.asIdeal := (IsLocalization.atUnits R
      τ_R.asIdeal.primeCompl (S := Localization.AtPrime τ_R.asIdeal)
      fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp hs).toRingEquiv
    have : IsDiscreteValuationRing (Localization.AtPrime τ_R.asIdeal) :=
      (isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le
        R τ_R).mpr (by rw [htop, top_le_iff]; exact τ_R.isPrime.ne_top)
    have : IsDiscreteValuationRing R := isDVR_of_ringEquiv e_loc.symm
    exact hρ (isDVR_of_ringEquiv (localSubringAtEquiv O.toSubalgebra K ρ))
  let ι : O'.toSubalgebra →+* R :=
    { toFun := fun x ↦ ⟨x.1, (mem_interRingOfIntegers_iff.mp x.2).1⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcomap_cond : (subringConductorContraction R K).comap ι = O'.conductorContraction := by
    ext x; rw [Ideal.mem_comap, mem_subringConductorContraction_iff,
      NumberFieldOrder.mem_conductorContraction_iff]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h ⟨(y : K), IsIntegral.tower_top (R := ℤ) y.2⟩
      have hcK : (x : K) * (y : K) = (c : K) :=
        (congrArg (Subtype.val : integralClosure R K → K) hc).symm
      exact mem_interRingOfIntegers_iff.mpr
        ⟨hcK ▸ c.2, (integralClosure ℤ K).mul_mem (O'.le_ringOfIntegers x.2) y.2⟩
    · have hy : (y : K) ∈
          ((integralClosure R K).toSubmodule.restrictScalars ℤ : Submodule ℤ K) := y.2
      rw [integralClosure_subring_eq_mul_ringOfIntegers R] at hy
      exact ⟨⟨(x : K) * (y : K), Submodule.mul_induction_on hy (fun r hr z hz ↦ by
        rw [show (x : K) * (r * z) = r * ((x : K) * z) by ring]
        exact R.mul_mem hr (mem_interRingOfIntegers_iff.mp (h ⟨z, hz⟩)).1)
        (fun _ _ hu hv ↦ by rw [mul_add]; exact R.add_mem hu hv)⟩, Subtype.ext rfl⟩
  have hP'_cond : O'.conductorContraction ≤ (IsLocalRing.maximalIdeal R).comap ι :=
    hcomap_cond ▸ Ideal.comap_mono (IsLocalRing.le_maximalIdeal hcond_ne_top)
  let ρ' : HeightOneSpectrum O'.toSubalgebra := ⟨(IsLocalRing.maximalIdeal R).comap ι,
    Ideal.comap_isPrime ι _,
    fun h0 ↦ O'.conductorContraction_ne_bot (le_bot_iff.mp (h0 ▸ hP'_cond))⟩
  have hloc_eq : localSubringAt O'.toSubalgebra K ρ' = R := le_antisymm
    (fun _ ⟨a, s, hs, hx⟩ ↦ hx ▸ by
      obtain ⟨u, hu⟩ := Classical.by_contradiction fun hn ↦
        hs ((IsLocalRing.mem_maximalIdeal (ι s)).mpr hn)
      have huK : (s : K) * (u.inv : K) = 1 := by
        simpa [hu, ι] using congrArg (Subtype.val : R → K) u.mul_inv
      have hsK0 : (s : K) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at huK; exact zero_ne_one huK
      exact R.mul_mem (ι a).2 (show (s : K)⁻¹ ∈ R by
        rw [← one_mul (s : K)⁻¹, ← huK, mul_comm (s : K) _, mul_assoc,
          mul_inv_cancel₀ hsK0, mul_one]; exact u.inv.2))
    (fun _ ⟨a, s, hs, hx⟩ ↦ hx ▸ by
      have hle : O.toSubalgebra ≤ O'.toSubalgebra := fun y hy ↦ mem_interRingOfIntegers_iff.mpr
        ⟨algebraMap_mem_localSubringAt ρ ⟨y, hy⟩, O.le_ringOfIntegers hy⟩
      refine mem_localSubringAt_iff.mpr ⟨⟨a.1, hle a.2⟩, ⟨s.1, hle s.2⟩, fun hs' ↦ ?_, rfl⟩
      have hsK0 : (s : K) ≠ 0 := fun h0 ↦ hs ((Subtype.ext h0 : s = 0) ▸ ρ.asIdeal.zero_mem)
      exact (IsLocalRing.mem_maximalIdeal (ι ⟨s.1, hle s.2⟩)).mp hs' <| isUnit_iff_exists_inv.mpr
        ⟨⟨(s : K)⁻¹, mem_localSubringAt_iff.mpr ⟨1, s, hs, by simp⟩⟩,
          Subtype.ext (mul_inv_cancel₀ hsK0)⟩)
  have huniq (τ : HeightOneSpectrum O'.toSubalgebra)
      (hτ : τ ∈ singularPrimes O'.toSubalgebra) : τ = ρ' := HeightOneSpectrum.ext <| by
    let e := quotientConductorEquiv R
    let I_q := τ.asIdeal.map (Ideal.Quotient.mk O'.conductorContraction)
    have hτc : O'.conductorContraction ≤ τ.asIdeal := (mem_singularPrimes_order_iff O' τ).mp hτ
    have hIq : I_q.comap (Ideal.Quotient.mk O'.conductorContraction) = τ.asIdeal := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hτc]
    have : I_q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hτc)
    let Q := (I_q.comap e.symm.toRingHom).comap
      (Ideal.Quotient.mk (subringConductorContraction R K))
    have : (I_q.comap e.symm.toRingHom).IsPrime := Ideal.comap_isPrime e.symm.toRingHom _
    have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
    have hQ : Q = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal <|
      (Ideal.comap_isPrime _ _).isMaximal fun h0 ↦ subringConductorContraction_ne_bot R <|
        le_bot_iff.mp (h0 ▸ fun r hr ↦ by
          change Ideal.Quotient.mk _ r ∈ I_q.comap e.symm.toRingHom
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hr]; exact Ideal.zero_mem _)
    ext x; change x ∈ τ.asIdeal ↔ ι x ∈ IsLocalRing.maximalIdeal R
    rw [← hQ, ← hIq]; simp only [Ideal.mem_comap, Q, RingEquiv.toRingHom_eq_coe]
    change Ideal.Quotient.mk _ x ∈ I_q ↔
      e.symm (Ideal.Quotient.mk _ ⟨x.1, (mem_interRingOfIntegers_iff.mp x.2).1⟩) ∈ I_q
    rw [← quotientConductorEquiv_mk R x, e.symm_apply_apply]
  exact ⟨ρ', (mem_singularPrimes_order_iff O' ρ').mpr hP'_cond, hloc_eq, huniq⟩

/-- Each `orderComponent O ρ` for `ρ ∈ singularPrimes O.toSubalgebra` is an irreducible order. -/
theorem isIrreducibleOrder_orderComponent (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    IsIrreducibleOrder (orderComponent O ρ) :=
  let ⟨ρ', hρ', _, huniq⟩ := orderComponent_unique_singularPrime_aux O hρ; ⟨ρ', hρ', huniq⟩

/-- Each `orderComponent O ρ` (`ρ ∈ S(O)`) has a unique singular prime `ρ'`, and its localization
at `ρ'` equals `localSubringAt O.toSubalgebra K ρ`. -/
theorem existsUnique_singularPrime_orderComponent (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    ∃! ρ' : HeightOneSpectrum (orderComponent O ρ).toSubalgebra,
      ρ' ∈ singularPrimes (orderComponent O ρ).toSubalgebra ∧
        localSubringAt (orderComponent O ρ).toSubalgebra K ρ' =
          localSubringAt O.toSubalgebra K ρ :=
  let ⟨ρ', hρ', hloc, huniq⟩ := orderComponent_unique_singularPrime_aux O hρ
  ⟨ρ', ⟨hρ', hloc⟩, fun τ ⟨hτ, _⟩ ↦ huniq τ hτ⟩

end FirstDecomposition

section SeparationLemma1

variable {K : Type*} [Field K] [NumberField K]

private def iotaOK (O : NumberFieldOrder K) : O.toSubalgebra →+* 𝓞 K where
  toFun x := ⟨(x : K), O.le_ringOfIntegers x.2⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl
private lemma map_iotaOK_conductorContraction (O : NumberFieldOrder K) :
    O.conductorContraction.map (iotaOK O) = O.conductor :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ (O.mem_conductor_iff _).mpr
      fun y ↦ (O.mem_conductorContraction_iff).mp hx y)
    fun x hx ↦ Ideal.mem_map_of_mem (iotaOK O) (x := ⟨(x : K), O.conductor_le_order hx⟩)
      (O.mem_conductorContraction_iff.mpr ((O.mem_conductor_iff _).mp hx))
private lemma asIdeal_mem_minimalPrimes_conductorContraction (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    ρ.asIdeal ∈ O.conductorContraction.minimalPrimes :=
  ⟨⟨ρ.isPrime, (mem_singularPrimes_order_iff O ρ).mp hρ⟩, fun {Q} ⟨_hQp, hQc⟩ hle ↦
    ((O.isMaximal_of_isPrime_ne_bot (P := Q) fun h0 ↦ O.conductorContraction_ne_bot
      (le_bot_iff.mp (h0 ▸ hQc))).eq_of_le ρ.isPrime.ne_top hle).symm.le⟩
private lemma primary_decomposition_conductorContraction (O : NumberFieldOrder K) :
    let κ : HeightOneSpectrum O.toSubalgebra → Ideal O.toSubalgebra :=
      fun ρ ↦ (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra)
    (∀ ρ ∈ singularPrimes O.toSubalgebra, (κ ρ).IsPPrimary ρ.asIdeal) ∧
      (singularPrimesOrderFinset O : Set (HeightOneSpectrum O.toSubalgebra)).Pairwise
        (Function.onFun IsCoprime κ) ∧
      O.conductorContraction = ⨅ ρ : singularPrimesOrderFinset O, κ ρ.1 ∧
      O.conductorContraction = ∏ ρ ∈ singularPrimesOrderFinset O, κ ρ := by
  intro κ; obtain ⟨t, ht⟩ := Ideal.exists_isMinimalPrimaryDecomposition O.conductorContraction
  have hκ (ρ : HeightOneSpectrum O.toSubalgebra) (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
      κ ρ ∈ t ∧ (κ ρ).IsPPrimary ρ.asIdeal := by
    have hm := asIdeal_mem_minimalPrimes_conductorContraction O hρ
    obtain ⟨Q, ⟨hQt, hQr⟩, _⟩ := Ideal.existsUnique_mem_of_mem_minimalPrimes ht hm
    have hq : Q = κ ρ := Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes ht hm hQt hQr
    exact ⟨hq ▸ hQt, ⟨hq ▸ ht.primary hQt, hq ▸ hQr⟩⟩
  have hprim : ∀ ρ ∈ singularPrimes O.toSubalgebra, (κ ρ).IsPPrimary ρ.asIdeal :=
    fun ρ hρ ↦ (hκ ρ hρ).2
  have hpair : (singularPrimesOrderFinset O : Set (HeightOneSpectrum O.toSubalgebra)).Pairwise
      (Function.onFun IsCoprime κ) := fun ρ₁ h₁ ρ₂ h₂ hne ↦ by
    rw [Finset.mem_coe, mem_singularPrimesOrderFinset_iff] at h₁ h₂
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    by_contra hnt; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
    have hq (ρ : HeightOneSpectrum O.toSubalgebra) (hρ : ρ ∈ singularPrimes O.toSubalgebra)
        (hm : κ ρ ≤ M) : ρ.asIdeal = M := (O.isMaximal_of_isPrime_ne_bot ρ.ne_bot).eq_of_le
      hM.isPrime.ne_top ((hprim ρ hρ).radical_eq ▸ hM.isPrime.radical_le_iff.mpr hm)
    exact hne (HeightOneSpectrum.ext ((hq ρ₁ h₁ (le_sup_left.trans hle)).trans
      (hq ρ₂ h₂ (le_sup_right.trans hle)).symm))
  have hiInf : O.conductorContraction = ⨅ ρ : singularPrimesOrderFinset O, κ ρ.1 := by
    refine le_antisymm (le_iInf fun ρ ↦ ht.inf_eq ▸ Finset.inf_le
        (hκ ρ.1 ((mem_singularPrimesOrderFinset_iff O).mp ρ.2)).1) ?_
    rw [← ht.inf_eq]; refine Finset.le_inf fun Q hQ ↦ ?_
    have hle : O.conductorContraction ≤ Ideal.radical Q :=
      (ht.inf_eq.symm.trans_le (Finset.inf_le hQ)).trans Ideal.le_radical
    let ρ : HeightOneSpectrum O.toSubalgebra :=
      ⟨Ideal.radical Q, Ideal.isPrime_radical (ht.primary hQ),
        fun h0 ↦ O.conductorContraction_ne_bot (le_bot_iff.mp (h0 ▸ hle))⟩
    have hρ : ρ ∈ singularPrimes O.toSubalgebra := (mem_singularPrimes_order_iff O ρ).mpr hle
    have _ : ρ.asIdeal.IsPrime := ρ.isPrime
    rw [Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes ht
      (asIdeal_mem_minimalPrimes_conductorContraction O hρ) hQ rfl]
    exact iInf_le (fun σ : singularPrimesOrderFinset O ↦ κ σ.1)
      ⟨ρ, (mem_singularPrimesOrderFinset_iff O).mpr hρ⟩
  exact ⟨hprim, hpair, hiInf,
    by rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair, iInf_subtype', hiInf]⟩
private def localSubringHom (O : NumberFieldOrder K) (ρ : HeightOneSpectrum O.toSubalgebra) :
    O.toSubalgebra →+* localSubringAt O.toSubalgebra K ρ where
  toFun x := ⟨(x : K), algebraMap_mem_localSubringAt ρ x⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl
private lemma comap_map_localSubringHom_eq_saturationBy (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) (J : Ideal O.toSubalgebra) :
    (J.map (localSubringHom O ρ)).comap (localSubringHom O ρ) =
      J.saturationBy ρ.asIdeal.primeCompl := by
  let e := localSubringAtEquiv O.toSubalgebra K ρ
  rw [← Ideal.comap_map_algebraMap_eq_saturationBy ρ.asIdeal.primeCompl
      (Localization.AtPrime ρ.asIdeal) J, ← show e.toRingHom.comp (localSubringHom O ρ) =
        algebraMap O.toSubalgebra (Localization.AtPrime ρ.asIdeal) from
        RingHom.ext fun x ↦ localSubringAtEquiv_algebraMap ρ x,
    ← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
omit [NumberField K] in
private lemma mem_subringConductorContraction_congr {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A K] [Algebra B K] (f : A ≃+* B)
    (hf : ∀ z : A, algebraMap B K (f z) = algebraMap A K z) {x : A}
    (hx : x ∈ subringConductorContraction A K) : f x ∈ subringConductorContraction B K :=
  mem_subringConductorContraction_iff.mpr fun y ↦ by
    obtain ⟨p, hpm, hp⟩ := y.2
    have hcomp : (algebraMap A K).comp f.symm.toRingHom = algebraMap B K := RingHom.ext fun z ↦ by
      change algebraMap A K (f.symm z) = algebraMap B K z; rw [← hf, f.apply_symm_apply]
    obtain ⟨c, hc⟩ := mem_subringConductorContraction_iff.mp hx
      ⟨(y : K), ⟨p.map f.symm.toRingHom, hpm.map _, by rwa [Polynomial.eval₂_map, hcomp]⟩⟩
    refine ⟨f c, Subtype.ext ?_⟩; change algebraMap B K (f c) = algebraMap B K (f x) * (y : K)
    rw [hf, hf]; exact congrArg (Subtype.val : integralClosure A K → K) hc
private lemma map_localSubringHom_saturationBy (O : NumberFieldOrder K)
    (ρ : HeightOneSpectrum O.toSubalgebra) :
    Ideal.map (localSubringHom O ρ)
        (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra) =
      subringConductorContraction (localSubringAt O.toSubalgebra K ρ) K := by
  let R := localSubringAt O.toSubalgebra K ρ
  let RJ :=
    Localization.subalgebra.ofField K ρ.asIdeal.primeCompl ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have _ := moduleFinite_integralClosure_order O
  let e : RJ ≃+* R := ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hR_cond :
      subringConductorContraction R K = (subringConductorContraction RJ K).map e.toRingHom := by
    ext x; rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hx ↦ ⟨e.symm x, mem_subringConductorContraction_congr e.symm (fun _ ↦ rfl) hx,
        e.apply_symm_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ mem_subringConductorContraction_congr e (fun _ ↦ rfl) hz⟩
  rw [hR_cond, subringConductorContraction_localization_eq (K := K) ρ.asIdeal.primeCompl
      ρ.asIdeal.primeCompl_le_nonZeroDivisors,
    subringConductorContraction_eq_conductorContraction O, Ideal.map_map,
    show e.toRingHom.comp (algebraMap O.toSubalgebra RJ) = localSubringHom O ρ from
      RingHom.ext fun _ ↦ Subtype.ext rfl]
  refine le_antisymm ?_ (Ideal.map_mono (Submodule.le_saturationBy _ _))
  rw [← comap_map_localSubringHom_eq_saturationBy O ρ O.conductorContraction]
  exact Ideal.map_comap_le
private noncomputable def quotientSaturationByEquivQuotientLocal (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    (O.toSubalgebra ⧸
        (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra)) ≃+*
      (localSubringAt O.toSubalgebra K ρ ⧸
        subringConductorContraction (localSubringAt O.toSubalgebra K ρ) K) := by
  let R := localSubringAt O.toSubalgebra K ρ
  let κ : Ideal O.toSubalgebra := O.conductorContraction.saturationBy ρ.asIdeal.primeCompl
  have hκ : κ.IsPPrimary ρ.asIdeal := (primary_decomposition_conductorContraction O).1 ρ hρ
  rw [← map_localSubringHom_saturationBy O ρ]
  let φ : O.toSubalgebra →+* R ⧸ κ.map (localSubringHom O ρ) :=
    (Ideal.Quotient.mk (κ.map (localSubringHom O ρ))).comp (localSubringHom O ρ)
  have hker : RingHom.ker φ = κ := by
    ext x; rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ (κ.map (localSubringHom O ρ)).comap (localSubringHom O ρ) ↔ x ∈ κ
    rw [comap_map_localSubringHom_eq_saturationBy,
      Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hκ.isSaturatedBy_primeCompl]
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, s, hs, hzx⟩ := mem_localSubringAt_iff.mp z.2
    have hsup : κ ⊔ Ideal.span {s} = ⊤ := by
      by_contra hnt; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
      have hMeq : ρ.asIdeal = M := (O.isMaximal_of_isPrime_ne_bot ρ.ne_bot).eq_of_le
        hM.isPrime.ne_top (hκ.radical_eq ▸ hM.isPrime.radical_le_iff.mpr (le_sup_left.trans hle))
      exact hs (hMeq ▸ (le_sup_right.trans hle) (Ideal.mem_span_singleton_self s))
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (hsup.symm ▸ Submodule.mem_top : (1 : O.toSubalgebra) ∈ κ ⊔ Ideal.span {s})
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    let s_inv : R := ⟨(s : K)⁻¹, mem_localSubringAt_iff.mpr ⟨1, s, hs, by simp⟩⟩
    have hsK0 : (s : K) ≠ 0 := fun h0 ↦ hs ((Subtype.ext h0 : s = 0) ▸ ρ.asIdeal.zero_mem)
    have hdiff : localSubringHom O ρ (a * b) - z = s_inv * localSubringHom O ρ (-(a * u)) :=
      Subtype.ext <| by
        have huvK : (u : K) + (s : K) * (b : K) = 1 := by
          simpa [mul_comm] using congrArg (Subtype.val : O.toSubalgebra → K) huv
        have huK : (u : K) = 1 - (s : K) * (b : K) := by linear_combination huvK
        change (a : K) * (b : K) - (z : K) = (s : K)⁻¹ * (-((a : K) * (u : K)))
        change (z : K) = (a : K) * (s : K)⁻¹ at hzx; rw [hzx, huK]; field_simp [hsK0]; ring
    refine ⟨a * b, ?_⟩
    change Ideal.Quotient.mk _ (localSubringHom O ρ (a * b)) = Ideal.Quotient.mk _ z
    rw [Ideal.Quotient.eq, hdiff]
    exact Ideal.mul_mem_left _ s_inv (Ideal.mem_map_of_mem _ (κ.neg_mem (κ.mul_mem_left a hu)))
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- **Quotient CRT isomorphism in Separation Lemma 1**:
`O ⧸ O.conductorContraction ≃+* ∀ ρ : singularPrimesOrderFinset O, (orderComponent O ρ) ⧸ ...`.
-/
noncomputable def quotientConductorEquivPiOrderComponent (O : NumberFieldOrder K) :
    (O.toSubalgebra ⧸ O.conductorContraction) ≃+*
      ∀ ρ : singularPrimesOrderFinset O,
        (orderComponent O ρ.1).toSubalgebra ⧸ (orderComponent O ρ.1).conductorContraction := by
  have hpd := primary_decomposition_conductorContraction O
  refine ((Ideal.quotEquivOfEq hpd.2.2.1).trans (Ideal.quotientInfRingEquivPiQuotient _
    fun (ρ₁ ρ₂ : singularPrimesOrderFinset O) hne ↦ hpd.2.1 ρ₁.2 ρ₂.2 (mt Subtype.ext hne))).trans
    (RingEquiv.piCongrRight fun ρ ↦ ?_)
  let _ := isFractionRing_localSubringAt K ρ.1; rw [orderComponent_def O ρ.1]
  exact (quotientSaturationByEquivQuotientLocal O
    ((mem_singularPrimesOrderFinset_iff O).mp ρ.2)).trans
    (quotientConductorEquiv (localSubringAt O.toSubalgebra K ρ.1)).symm

private lemma map_iotaOK_saturationBy_eq_conductor_orderComponent (O : NumberFieldOrder K)
    {ρ : HeightOneSpectrum O.toSubalgebra} (hρ : ρ ∈ singularPrimes O.toSubalgebra) :
    Ideal.map (iotaOK O)
        (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra) =
      (orderComponent O ρ).conductor := by
  let κ : Ideal O.toSubalgebra := O.conductorContraction.saturationBy ρ.asIdeal.primeCompl
  let J : Ideal (𝓞 K) := κ.map (iotaOK O); let R := localSubringAt O.toSubalgebra K ρ
  let _ : IsFractionRing R K := isFractionRing_localSubringAt K ρ
  have hκ_prim : κ.IsPPrimary ρ.asIdeal := (primary_decomposition_conductorContraction O).1 ρ hρ
  have hκ_map := map_localSubringHom_saturationBy O ρ
  have hJ_le : J ≤ (orderComponent O ρ).conductor := by
    rw [orderComponent_def O ρ, conductor_interRingOfIntegers_eq R]
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ mem_subringConductor_iff.mpr fun y ↦ ?_
    obtain ⟨c, hc⟩ :=
      mem_subringConductorContraction_iff.mp (hκ_map ▸ Ideal.mem_map_of_mem _ hx) y
    have hcK : (c : K) = (x : K) * (y : K) :=
      congrArg (Subtype.val : integralClosure R K → K) hc
    exact ⟨c, Subtype.ext <| by change (c : K) = (y : K) * (x : K); rw [hcK, mul_comm]⟩
  let S : Subring K := (integralClosure R K).toSubring
  have _ : IsDedekindDomain S := isDedekindDomain_integralClosure_of_isFractionRing R
  have _ : IsFractionRing S K := instIsFractionRingIntegralClosureSubring R
  let ι_S := ringOfIntegersInclusion S (ringOfIntegers_le_of_isDedekindDomain S)
  let e : integralClosure R K ≃+* S := ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hsub_cond : subringConductor R K =
      (subringConductorContraction R K).map (algebraMap R (integralClosure R K)) :=
    le_antisymm (fun _ hx ↦ let ⟨_, hr⟩ := subringConductor_subset_range hx; hr ▸
      Ideal.mem_map_of_mem _ (by rwa [subringConductorContraction_def, Ideal.mem_comap, hr]))
      (Ideal.map_le_iff_le_comap.mpr fun _ hr ↦ hr)
  have hmap_eq : J.map ι_S = (orderComponent O ρ).conductor.map ι_S := by
    rw [show J = κ.map (iotaOK O) from rfl, Ideal.map_map,
      ← show (e.toRingHom.comp (algebraMap R (integralClosure R K))).comp
        (localSubringHom O ρ) = ι_S.comp (iotaOK O) from RingHom.ext fun _ ↦ Subtype.ext rfl,
      ← Ideal.map_map, ← Ideal.map_map, hκ_map, ← hsub_cond,
      ← map_conductor_interRingOfIntegers_eq R, Ideal.map_map,
      show e.toRingHom.comp (ringOfIntegersToIntegralClosure R) = ι_S from
        RingHom.ext fun _ ↦ Subtype.ext rfl, ← orderComponent_def O ρ]
  have hJ_ne : J ≠ ⊥ := fun h0 ↦ O.conductor_ne_bot <| le_bot_iff.mp <| by
    rw [← h0, ← map_iotaOK_conductorContraction O]
    exact Ideal.map_mono (Submodule.le_saturationBy _ _)
  have hι_inj : Function.Injective ι_S :=
    fun _ _ h ↦ RingOfIntegers.coe_injective (congrArg (Subtype.val : S → K) h)
  have hcomap_J_ne : (J.map ι_S).comap ι_S ≠ ⊥ := comap_ne_bot_of_ne_bot S
    (ringOfIntegers_le_of_isDedekindDomain S) fun h0 ↦ hJ_ne <| le_bot_iff.mp <| by
      have := Ideal.le_comap_map (f := ι_S) (I := J)
      rwa [h0, Ideal.comap_bot_of_injective _ hι_inj] at this
  have hprimes_S (v : HeightOneSpectrum (𝓞 K)) (hv : J ≤ v.asIdeal) : v ∈ primesOfOverring S := by
    have hce : v.asIdeal.comap (iotaOK O) = ρ.asIdeal :=
      ((O.isMaximal_of_isPrime_ne_bot ρ.ne_bot).eq_of_le (Ideal.comap_isPrime _ _).ne_top
        (hκ_prim.radical_eq ▸ (Ideal.comap_isPrime _ _).radical_le_iff.mpr
          (Ideal.map_le_iff_le_comap.mp hv))).symm
    have hR_le : R ≤ localSubringAt (𝓞 K) K v := fun _ ⟨a, s, hs, hx⟩ ↦ hx ▸
      mem_localSubringAt_iff.mpr
        ⟨iotaOK O a, iotaOK O s, fun hsv ↦ hs (hce ▸ Ideal.mem_comap.mpr hsv), rfl⟩
    have hIC_v : IsIntegrallyClosed (localSubringAt (𝓞 K) K v) :=
      (inferInstance : IsIntegrallyClosed (Localization.AtPrime v.asIdeal)).of_equiv
        (localSubringAtEquiv (𝓞 K) K v).symm
    have _ := isFractionRing_localSubringAt K v
    exact (mem_primesOfOverring_iff S v).mpr fun _ ⟨p, hpm, hp⟩ ↦ by
      obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp hIC_v
        ⟨p.map (Subring.inclusion hR_le), hpm.map _, by rwa [Polynomial.eval₂_map]⟩
      rw [← hy]; exact y.2
  have hcomap_le : (J.map ι_S).comap ι_S ≤ J := by
    classical
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ_ne hcomap_J_ne,
      Multiset.le_iff_count]
    intro q; by_cases hq0 : (UniqueFactorizationMonoid.normalizedFactors J).count q = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor _
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero hq0)))
      let v : HeightOneSpectrum (𝓞 K) := ⟨q, Ideal.isPrime_of_prime hqp, hqp.ne_zero⟩
      set n := (UniqueFactorizationMonoid.normalizedFactors J).count v.asIdeal
      have hv_pow : J ≤ v.asIdeal ^ n := by
        rw [← Ideal.dvd_iff_le,
          UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero n v.ne_bot) hJ_ne, Multiset.le_iff_count]
        intro r; rw [UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible, normalize_eq,
          Multiset.nsmul_singleton, Multiset.count_replicate]
        split_ifs with hr <;> [exact hr ▸ le_rfl; exact Nat.zero_le _]
      obtain ⟨p, hp⟩ :=
        hprimes_S v (hv_pow.trans (Ideal.pow_le_self (Nat.pos_of_ne_zero hq0).ne'))
      have hJm : J.map ι_S ≠ ⊥ :=
        fun h0 ↦ hcomap_J_ne (by rw [h0, Ideal.comap_bot_of_injective _ hι_inj])
      have hcp := Multiset.le_iff_count.mp
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero n p.ne_bot) hJm).mp <| Ideal.dvd_iff_le.mpr <|
          (Ideal.map_mono hv_pow).trans <| (Ideal.map_pow ι_S v.asIdeal n).trans_le <|
          Ideal.pow_right_mono (show v.asIdeal.map ι_S ≤ p.asIdeal by
            rw [← hp, underRingOfIntegers_asIdeal]; exact Ideal.map_comap_le) n) p.asIdeal
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible p.irreducible, normalize_eq,
        Multiset.nsmul_singleton, Multiset.count_replicate_self] at hcp
      exact hcp.trans_eq (hp ▸ count_normalizedFactors_comap_eq S hJm p).symm
  exact le_antisymm hJ_le (Ideal.le_comap_map.trans (hmap_eq ▸ hcomap_le))

/-- **Separation Lemma 1 (coprimality of component conductors)**: distinct singular primes of `O`
yield `orderComponent`s with coprime conductors. -/
theorem isCoprime_conductor_orderComponent (O : NumberFieldOrder K)
    {ρ₁ ρ₂ : HeightOneSpectrum O.toSubalgebra}
    (hρ₁ : ρ₁ ∈ singularPrimes O.toSubalgebra) (hρ₂ : ρ₂ ∈ singularPrimes O.toSubalgebra)
    (hne : ρ₁ ≠ ρ₂) :
    IsCoprime (orderComponent O ρ₁).conductor (orderComponent O ρ₂).conductor := by
  have hcop := (primary_decomposition_conductorContraction O).2.1
    ((mem_singularPrimesOrderFinset_iff O).mpr hρ₁)
    ((mem_singularPrimesOrderFinset_iff O).mpr hρ₂) hne
  rw [← map_iotaOK_saturationBy_eq_conductor_orderComponent O hρ₁,
    ← map_iotaOK_saturationBy_eq_conductor_orderComponent O hρ₂, Ideal.isCoprime_iff_sup_eq,
    ← Ideal.map_sup, (Ideal.isCoprime_iff_sup_eq.mp hcop), Ideal.map_top]

/-- **Separation Lemma 1 (conductor product formula)**:
`O.conductor = ∏ ρ ∈ singularPrimesOrderFinset O, (orderComponent O ρ).conductor`. -/
theorem conductor_eq_prod_orderComponent (O : NumberFieldOrder K) :
    O.conductor = ∏ ρ ∈ singularPrimesOrderFinset O, (orderComponent O ρ).conductor := by
  rw [← map_iotaOK_conductorContraction O, (primary_decomposition_conductorContraction O).2.2.2]
  have hmap_prod (s : Finset (HeightOneSpectrum O.toSubalgebra)) :
      Ideal.map (iotaOK O) (∏ ρ ∈ s,
        (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra)) =
      ∏ ρ ∈ s, Ideal.map (iotaOK O)
        (O.conductorContraction.saturationBy ρ.asIdeal.primeCompl : Ideal O.toSubalgebra) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]
  rw [hmap_prod]
  exact Finset.prod_congr rfl fun ρ hρ ↦ map_iotaOK_saturationBy_eq_conductor_orderComponent O
    ((mem_singularPrimesOrderFinset_iff O).mp hρ)

private lemma natCard_quotient_conductor_eq (O : NumberFieldOrder K) :
    Nat.card (O.toSubalgebra ⧸ O.conductorContraction) * O.index =
      Nat.card (𝓞 K ⧸ O.conductor) := by
  let S : Submodule ℤ (𝓞 K) := O.toRingOfIntegers.toSubmodule
  let T : Submodule ℤ (𝓞 K) := O.conductor.restrictScalars ℤ
  have hmul := Submodule.card_quotient_mul_card_quotient S T
    (fun _ hx ↦ O.conductor_le_toRingOfIntegers hx)
  let f : O.toSubalgebra →+ ↥(Submodule.map T.mkQ S) :=
    { toFun := fun x ↦ ⟨T.mkQ (O.toRingOfIntegersEquiv.symm x).1,
        Submodule.mem_map.mpr ⟨_, (O.toRingOfIntegersEquiv.symm x).2, rfl⟩⟩
      map_zero' := Subtype.ext (by change T.mkQ _ = 0; simp)
      map_add' := fun a b ↦ Subtype.ext (by
        change T.mkQ (O.toRingOfIntegersEquiv.symm (a + b)).1 = _ + _
        rw [RingEquiv.map_add, Subalgebra.coe_add, map_add]) }
  have hsurj : Function.Surjective f := fun ⟨_, y, hy, rfl⟩ ↦ ⟨O.toRingOfIntegersEquiv ⟨y, hy⟩,
    Subtype.ext (by
      change T.mkQ (O.toRingOfIntegersEquiv.symm _).1 = T.mkQ y
      rw [O.toRingOfIntegersEquiv.symm_apply_apply])⟩
  have hker : AddMonoidHom.ker f = O.conductorContraction.toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
    change T.mkQ (O.toRingOfIntegersEquiv.symm x).1 = 0 ↔ x ∈ O.conductorContraction
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hc := (SetLike.ext_iff.mp O.comap_toRingOfIntegersEquiv_conductorContraction
      (O.toRingOfIntegersEquiv.symm x)).symm
    simp only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply] at hc; exact hc
  have hcard := Nat.card_congr (((AddEquiv.refl _ : (O.toSubalgebra ⧸ O.conductorContraction) ≃+
    (O.toSubalgebra ⧸ O.conductorContraction.toAddSubgroup)).trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj))).toEquiv)
  rwa [← hcard, ← O.index_def] at hmul

/-- **Separation Lemma 1 (index product formula)**:
`O.index = ∏ ρ ∈ singularPrimesOrderFinset O, (orderComponent O ρ).index`. -/
theorem index_eq_prod_orderComponent (O : NumberFieldOrder K) :
    O.index = ∏ ρ ∈ singularPrimesOrderFinset O, (orderComponent O ρ).index := by
  have hpair : Pairwise (Function.onFun IsCoprime fun ρ : singularPrimesOrderFinset O ↦
      (orderComponent O ρ.1).conductor) := fun ρ₁ ρ₂ hne ↦
    isCoprime_conductor_orderComponent O ((mem_singularPrimesOrderFinset_iff O).mp ρ₁.2)
      ((mem_singularPrimesOrderFinset_iff O).mp ρ₂.2) (fun h ↦ hne (Subtype.ext h))
  have hcond :
      O.conductor = ⨅ ρ : singularPrimesOrderFinset O, (orderComponent O ρ.1).conductor := by
    rw [conductor_eq_prod_orderComponent O, Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (fun ρ₁ h₁ ρ₂ h₂ hne ↦ isCoprime_conductor_orderComponent O
        ((mem_singularPrimesOrderFinset_iff O).mp h₁)
        ((mem_singularPrimesOrderFinset_iff O).mp h₂) hne), iInf_subtype']
  have _ (ρ : singularPrimesOrderFinset O) : Finite ((orderComponent O ρ.1).toSubalgebra ⧸
      (orderComponent O ρ.1).conductorContraction) :=
    (orderComponent O ρ.1).finite_quotient_of_ne_bot
      (orderComponent O ρ.1).conductorContraction_ne_bot
  have _ (ρ : singularPrimesOrderFinset O) : Finite (𝓞 K ⧸ (orderComponent O ρ.1).conductor) :=
    Ring.HasFiniteQuotients.finiteQuotient (orderComponent O ρ.1).conductor_ne_bot
  let c (ρ : HeightOneSpectrum O.toSubalgebra) : ℕ :=
    Nat.card ((orderComponent O ρ).toSubalgebra ⧸ (orderComponent O ρ).conductorContraction)
  have hcard : Nat.card (O.toSubalgebra ⧸ O.conductorContraction) =
      ∏ ρ ∈ singularPrimesOrderFinset O, c ρ := by
    rw [Nat.card_congr (quotientConductorEquivPiOrderComponent O).toEquiv, Nat.card_pi,
      Finset.prod_coe_sort (singularPrimesOrderFinset O) c]
  have hprod_eq : (∏ ρ ∈ singularPrimesOrderFinset O, c ρ) * O.index =
      (∏ ρ ∈ singularPrimesOrderFinset O, c ρ) *
        (∏ ρ ∈ singularPrimesOrderFinset O, (orderComponent O ρ).index) := by
    conv_lhs =>
      rw [← hcard, natCard_quotient_conductor_eq O, Nat.card_congr
        ((Ideal.quotEquivOfEq hcond).trans (Ideal.quotientInfRingEquivPiQuotient _ hpair)).toEquiv,
        Nat.card_pi, Finset.prod_coe_sort (singularPrimesOrderFinset O)
          (fun ρ ↦ Nat.card (𝓞 K ⧸ (orderComponent O ρ).conductor))]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl
      fun ρ _ ↦ (natCard_quotient_conductor_eq (orderComponent O ρ)).symm
  exact Nat.mul_left_cancel (Finset.prod_pos fun ρ _ ↦ by
    let _ := (orderComponent O ρ).finite_quotient_of_ne_bot
      (orderComponent O ρ).conductorContraction_ne_bot
    exact Nat.card_pos) hprod_eq

end SeparationLemma1


end Papers.arxiv_2606_10521
