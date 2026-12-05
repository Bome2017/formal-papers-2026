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

public import PaperLib.NumberTheory.NumberField.NormValuation
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Papers.arxiv_2606_10521.ConductorAndLocalization
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import PaperLib.RingTheory.AdicCompletion.Module
import PaperLib.RingTheory.AdicCompletion.Semilocal
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Principal

/-!
# Order Invariants `ef(ρ)`, `f(ρ)`, `e(ρ)`, Primary Norms, and Completion Rank

Formalization of Section 4, Part 1 ("The functions `ef` and `f` of an Order", lines 635–655 and
662–675) of `Part1-FTO.tex` (`arXiv:2606.10521v1`).
All declarations live inside `namespace Papers.arxiv_2606_10521`.

## Main declarations

- **Relative ramification and inertia** (`relRamificationIdx`, `relInertiaDeg`, quotient
  identities over intermediate number fields `J`).
- **Prime invariants** (`primeCharNat`, `efPrime`, `inertiaDegPrime`, `ramificationIdxPrime`,
  divisibility `inertiaDegPrime_dvd_efPrime`, exact factorization `ramificationIdxPrime_mul`).
- **`ℤ_[p]` completion bridge** (`padicIntEquivAdicCompletion`, `adicCompletionIntAlgebra`,
  `adicCompletionPadicIntAlgebra`).
- **Local quotient norm & `Normefrelation`** (`natCard_quotient_span_localizationAtPrime`,
  `finrank_quotient_span_localizationAtPrime`, `natCard_quotient_primary_of_span_prime`,
  `exists_minimalPrimaryDecomposition_span_prime`).
- **`Useofef(rho)` completion rank & dimension** (`quotientSpanAdicCompletionEquivLocalization`,
  `finite_adicCompletion_over_padicInt`, `free_adicCompletion_over_padicInt`,
  `finrank_adicCompletion_over_padicInt`, `finrank_adicCompletion_over_adicCompletionInt`).

## Source correspondence

- Relative ramification/inertia notation (lines 637–645): `relRamificationIdx`, `relInertiaDeg`,
  `ramificationIdxNat_eq_relRamificationIdx_mul`, `inertiaDegNat_eq_relInertiaDeg_mul`,
  `relRamificationIdx_eq_div`, `relInertiaDeg_eq_div`.
- Invariants `ef(ρ)`, `f(ρ)`, `e(ρ)` (lines 647–655): `primeCharNat`, `efPrime`,
  `inertiaDegPrime`, `ramificationIdxPrime`, `inertiaDegPrime_dvd_efPrime`.
- Discussion `\label{Useofef(rho)}` (lines 662–671): `padicIntEquivAdicCompletion`,
  `quotientSpanAdicCompletionEquivLocalization`, `finrank_adicCompletion_over_padicInt`,
  `finrank_quotient_span_adicCompletion`, `natCard_quotient_span_localizationAtPrime`.
- Lemma `\label{Normefrelation}` (lines 672–674): `natCard_quotient_primary_of_span_prime`,
  `exists_minimalPrimaryDecomposition_span_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10521

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

section RelativeInvariants

/-- Relative ramification index `e_v(K/J)` of a height-one prime `v` of `𝓞 K` over `𝓞 J`. -/
noncomputable def relRamificationIdx (J K : Type*) [Field J] [Field K] [Algebra J K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  v.asIdeal.ramificationIdx (𝓞 J)

/-- Definitional characterization of `relRamificationIdx`. -/
lemma relRamificationIdx_def (J K : Type*) [Field J] [Field K] [Algebra J K]
    (v : HeightOneSpectrum (𝓞 K)) :
    relRamificationIdx J K v = v.asIdeal.ramificationIdx (𝓞 J) := by rfl

/-- Relative inertia degree `f_v(K/J)` of a height-one prime `v` of `𝓞 K` over `𝓞 J`. -/
noncomputable def relInertiaDeg (J K : Type*) [Field J] [Field K] [Algebra J K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  v.asIdeal.inertiaDeg (𝓞 J)

/-- Definitional characterization of `relInertiaDeg`. -/
lemma relInertiaDeg_def (J K : Type*) [Field J] [Field K] [Algebra J K]
    (v : HeightOneSpectrum (𝓞 K)) :
    relInertiaDeg J K v = v.asIdeal.inertiaDeg (𝓞 J) := by rfl

private lemma under_ringOfIntegers_liesOver_nat {J K : Type*} [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p) :
    v.under (𝓞 J) ∈ primesOverNat J p := by
  rw [mem_primesOverNat_iff] at hv ⊢
  refine ⟨?_⟩
  change Ideal.span {(p : ℤ)} =
    (v.asIdeal.comap (algebraMap (𝓞 J) (𝓞 K))).comap (algebraMap ℤ (𝓞 J))
  rw [Ideal.comap_comap, RingHom.ext_int ((algebraMap (𝓞 J) (𝓞 K)).comp (algebraMap ℤ (𝓞 J)))
    (algebraMap ℤ (𝓞 K))]
  exact hv.over

/-- Multiplicativity of absolute and relative ramification indices over `J ⊆ K`. -/
theorem ramificationIdxNat_eq_relRamificationIdx_mul (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    ramificationIdxNat K p v =
      relRamificationIdx J K v * ramificationIdxNat J p (v.under (𝓞 J)) := by
  have hw : v.under (𝓞 J) ∈ primesOverNat J p := under_ringOfIntegers_liesOver_nat hv
  have _ : v.asIdeal.LiesOver (v.under (𝓞 J)).asIdeal := ⟨rfl⟩
  have _ : Module.Flat (𝓞 J) (𝓞 K) := inferInstance
  rw [ramificationIdxNat_of_mem hv, ramificationIdxNat_of_mem hw, relRamificationIdx_def,
    Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 J) (T := 𝓞 K)
      (q := (v.under (𝓞 J)).asIdeal) (r := v.asIdeal),
    mul_comm]

/-- Quotient formula `e_v / e_{v ∩ J} = e_v(K/J)` in `ℕ` for `v ∈ primesOverNat K p`. -/
theorem relRamificationIdx_eq_div (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    0 < ramificationIdxNat J p (v.under (𝓞 J)) ∧
      ramificationIdxNat K p v / ramificationIdxNat J p (v.under (𝓞 J)) =
        relRamificationIdx J K v := by
  have hpos : 0 < ramificationIdxNat J p (v.under (𝓞 J)) :=
    ramificationIdxNat_pos (under_ringOfIntegers_liesOver_nat hv)
  exact ⟨hpos,
    by rw [ramificationIdxNat_eq_relRamificationIdx_mul J K hv, Nat.mul_div_cancel _ hpos]⟩

/-- Rational quotient formula `(e_v : ℚ) / e_{v ∩ J} = e_v(K/J)` for `v ∈ primesOverNat K p`.
-/
theorem relRamificationIdx_cast_eq_div (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    (ramificationIdxNat K p v : ℚ) / (ramificationIdxNat J p (v.under (𝓞 J)) : ℚ) =
      (relRamificationIdx J K v : ℚ) := by
  have hpos : (ramificationIdxNat J p (v.under (𝓞 J)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (relRamificationIdx_eq_div J K hv).1.ne'
  rw [ramificationIdxNat_eq_relRamificationIdx_mul J K hv, Nat.cast_mul,
    mul_div_cancel_right₀ _ hpos]

/-- Multiplicativity of absolute and relative inertia degrees over `J ⊆ K`. -/
theorem inertiaDegNat_eq_relInertiaDeg_mul (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    inertiaDegNat K p v =
      relInertiaDeg J K v * inertiaDegNat J p (v.under (𝓞 J)) := by
  have hw : v.under (𝓞 J) ∈ primesOverNat J p := under_ringOfIntegers_liesOver_nat hv
  have _ : v.asIdeal.LiesOver (v.under (𝓞 J)).asIdeal := ⟨rfl⟩
  rw [inertiaDegNat_of_mem hv, inertiaDegNat_of_mem hw, relInertiaDeg_def,
    Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 J) (T := 𝓞 K)
      (q := (v.under (𝓞 J)).asIdeal) (r := v.asIdeal),
    mul_comm]

/-- Quotient formula `f_v / f_{v ∩ J} = f_v(K/J)` in `ℕ` for `v ∈ primesOverNat K p`. -/
theorem relInertiaDeg_eq_div (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    0 < inertiaDegNat J p (v.under (𝓞 J)) ∧
      inertiaDegNat K p v / inertiaDegNat J p (v.under (𝓞 J)) =
        relInertiaDeg J K v := by
  have hpos : 0 < inertiaDegNat J p (v.under (𝓞 J)) :=
    inertiaDegNat_pos (under_ringOfIntegers_liesOver_nat hv)
  exact ⟨hpos,
    by rw [inertiaDegNat_eq_relInertiaDeg_mul J K hv, Nat.mul_div_cancel _ hpos]⟩

/-- Rational quotient formula `(f_v : ℚ) / f_{v ∩ J} = f_v(K/J)` for `v ∈ primesOverNat K p`.
-/
theorem relInertiaDeg_cast_eq_div (J K : Type*) [Field J] [NumberField J]
    [Field K] [NumberField K] [Algebra J K] {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ primesOverNat K p) :
    (inertiaDegNat K p v : ℚ) / (inertiaDegNat J p (v.under (𝓞 J)) : ℚ) =
      (relInertiaDeg J K v : ℚ) := by
  have hpos : (inertiaDegNat J p (v.under (𝓞 J)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (relInertiaDeg_eq_div J K hv).1.ne'
  rw [inertiaDegNat_eq_relInertiaDeg_mul J K hv, Nat.cast_mul, mul_div_cancel_right₀ _ hpos]

end RelativeInvariants

section OrderPrimeInvariants

/-- Explicit `ZMod p`-module structure on `R ⧸ I` when `(p : R) ∈ I` (non-instance helper). -/
@[instance_reducible]
def quotientZModModule {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ)
    (hp : (p : R) ∈ I) : Module (ZMod p) (R ⧸ I) :=
  QuotientAddGroup.zmodModule fun r ↦ by rw [nsmul_eq_mul]; exact I.mul_mem_right r hp

/-- Definitional characterization of `quotientZModModule`. -/
lemma quotientZModModule_def {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ)
    (hp : (p : R) ∈ I) :
    quotientZModModule I p hp = QuotientAddGroup.zmodModule
      fun r ↦ by rw [nsmul_eq_mul]; exact I.mul_mem_right r hp := by rfl

variable {K : Type*} [Field K] [NumberField K]

/-- For a subring `R` of a number field `K` and a nonzero prime ideal `ρ : HeightOneSpectrum R`,
there exists a unique rational prime `p : ℕ` with `ρ.asIdeal ∩ ℤ = (p)`. -/
theorem existsUnique_prime_int_mem_subring (R : Subring K) (ρ : HeightOneSpectrum R) :
    ∃! p : ℕ, p.Prime ∧ ρ.asIdeal.comap (algebraMap ℤ R) = Ideal.span {(p : ℤ)} := by
  let P : Ideal ℤ := ρ.asIdeal.comap (algebraMap ℤ R)
  have hP_prime : P.IsPrime := ρ.isPrime.comap (algebraMap ℤ R)
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have _ : Finite (R ⧸ ρ.asIdeal) := finite_quotient_of_ne_bot ρ.ne_bot
    let φ : ℤ →+* R ⧸ ρ.asIdeal := (Ideal.Quotient.mk ρ.asIdeal).comp (algebraMap ℤ R)
    have hker : RingHom.ker φ = ⊥ := by
      rw [← hbot]
      ext z
      simp only [φ, P, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    let _ : Finite ℤ := Finite.of_injective φ ((RingHom.injective_iff_ker_eq_bot φ).mpr hker)
    exact not_finite ℤ
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal P
  have hz_ne : z ≠ 0 := fun h0 ↦ hP_ne (by simpa [h0] using hz)
  have hz_prime : Prime z := (Ideal.span_singleton_prime hz_ne).mp (by simpa [← hz] using hP_prime)
  have hp_prime : z.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hz_prime
  have hspan : P = Ideal.span {(z.natAbs : ℤ)} := by
    rw [hz, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs z
  refine ⟨z.natAbs, ⟨hp_prime, hspan⟩, fun q ⟨hq_prime, hq_span⟩ ↦ ?_⟩
  exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (Int.ofNat_dvd.mp
    (Ideal.mem_span_singleton.mp ((hq_span.symm.trans hspan) ▸ Ideal.mem_span_singleton_self _)))

/-- The unique rational prime `p` lying under `ρ : HeightOneSpectrum R`. -/
noncomputable def primeCharNat (R : Subring K) (ρ : HeightOneSpectrum R) : ℕ :=
  Classical.choose (existsUnique_prime_int_mem_subring R ρ).exists

/-- Definitional characterization of `primeCharNat`. -/
lemma primeCharNat_def (R : Subring K) (ρ : HeightOneSpectrum R) :
    primeCharNat R ρ = Classical.choose (existsUnique_prime_int_mem_subring R ρ).exists := by rfl

/-- `primeCharNat R ρ` is a prime number. -/
theorem prime_primeCharNat (R : Subring K) (ρ : HeightOneSpectrum R) :
    (primeCharNat R ρ).Prime :=
  (Classical.choose_spec (existsUnique_prime_int_mem_subring R ρ).exists).1

/-- Contraction of `ρ.asIdeal` to `ℤ` equals `Ideal.span {(primeCharNat R ρ : ℤ)}`. -/
theorem comap_primeCharNat (R : Subring K) (ρ : HeightOneSpectrum R) :
    ρ.asIdeal.comap (algebraMap ℤ R) = Ideal.span {(primeCharNat R ρ : ℤ)} :=
  (Classical.choose_spec (existsUnique_prime_int_mem_subring R ρ).exists).2

/-- The rational prime `primeCharNat R ρ` belongs to `ρ.asIdeal`. -/
theorem natCast_primeCharNat_mem (R : Subring K) (ρ : HeightOneSpectrum R) :
    (primeCharNat R ρ : R) ∈ ρ.asIdeal := by
  have h : (primeCharNat R ρ : ℤ) ∈ ρ.asIdeal.comap (algebraMap ℤ R) := by
    rw [comap_primeCharNat]; exact Ideal.mem_span_singleton_self _
  simpa only [Ideal.mem_comap, eq_intCast, Int.cast_natCast] using h

/-- Characterization of `primeCharNat R ρ = p` for a prime `p`. -/
theorem primeCharNat_eq_iff {R : Subring K} {ρ : HeightOneSpectrum R} {p : ℕ} (hp : p.Prime) :
    primeCharNat R ρ = p ↔ (p : R) ∈ ρ.asIdeal := by
  refine ⟨fun h ↦ h ▸ natCast_primeCharNat_mem R ρ, fun hmem ↦ ?_⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  have hle : Ideal.span {(p : ℤ)} ≤ ρ.asIdeal.comap (algebraMap ℤ R) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (by simpa [Ideal.mem_comap] using hmem)
  exact (existsUnique_prime_int_mem_subring R ρ).unique
    ⟨prime_primeCharNat R ρ, comap_primeCharNat R ρ⟩
    ⟨hp, (hmax.eq_of_le (ρ.isPrime.comap _).ne_top hle).symm⟩

/-- Every prime `v ∈ primeFiberOK R ρ` lies in `primesOverNat K (primeCharNat R ρ)`. -/
theorem mem_primesOverNat_of_mem_primeFiberOK {R : Subring K}
    {ρ : HeightOneSpectrum R} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primeFiberOK R ρ) :
    v ∈ primesOverNat K (primeCharNat R ρ) := by
  rw [primeFiberOK_def] at hv
  obtain ⟨w, hw, hvw⟩ := hv
  rw [mem_primeFiber_iff] at hw
  have hp_mem : (primeCharNat R ρ : 𝓞 K) ∈ v.asIdeal := by
    let w' : HeightOneSpectrum (integralClosure R K) := w
    have hmem_w : algebraMap R (integralClosure R K) (primeCharNat R ρ : R) ∈ w'.asIdeal := by
      change (primeCharNat R ρ : R) ∈ w'.asIdeal.under R
      rw [← HeightOneSpectrum.under_asIdeal, hw]
      exact natCast_primeCharNat_mem R ρ
    have heq :
        (ringOfIntegersInclusion (integralClosure R K).toSubring
          (ringOfIntegers_le_integralClosure_subring R) (primeCharNat R ρ : 𝓞 K) :
            (integralClosure R K).toSubring) =
          ⟨(algebraMap R (integralClosure R K) (primeCharNat R ρ : R) : K),
            (algebraMap R (integralClosure R K) (primeCharNat R ρ : R)).2⟩ := Subtype.ext rfl
    rw [← hvw, underRingOfIntegers_asIdeal, Ideal.mem_comap, heq]
    exact hmem_w
  rw [mem_primesOverNat_iff]
  refine ⟨?_⟩
  change Ideal.span {(primeCharNat R ρ : ℤ)} = v.asIdeal.comap (algebraMap ℤ (𝓞 K))
  exact (Nat.prime_iff_prime_int.mp (prime_primeCharNat R ρ)).isMaximal_span_singleton.eq_of_le
    (v.isPrime.comap _).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (by simpa [Ideal.mem_comap] using hp_mem))

/-- The invariant `ef(ρ) = ∑ v ∈ primeFiberOK R ρ, e_v * f_v`. -/
noncomputable def efPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : ℕ :=
  ∑ v ∈ (primeFiberOK_finite R ρ).toFinset,
    ramificationIdxNat K (primeCharNat R ρ) v * inertiaDegNat K (primeCharNat R ρ) v

/-- Definitional characterization of `efPrime`. -/
lemma efPrime_def (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R) :
    efPrime R ρ = ∑ v ∈ (primeFiberOK_finite R ρ).toFinset,
      ramificationIdxNat K (primeCharNat R ρ) v *
        inertiaDegNat K (primeCharNat R ρ) v := by rfl

/-- `efPrime R ρ` is strictly positive for every nonzero prime `ρ` of `R`. -/
theorem efPrime_pos (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R) :
    0 < efPrime R ρ := by
  obtain ⟨v, hv⟩ := primeFiberOK_nonempty R ρ
  have hv' : v ∈ (primeFiberOK_finite R ρ).toFinset := (primeFiberOK_finite R ρ).mem_toFinset.mpr hv
  have hv_nat : v ∈ primesOverNat K (primeCharNat R ρ) := mem_primesOverNat_of_mem_primeFiberOK hv
  rw [efPrime_def]
  exact lt_of_lt_of_le (Nat.mul_pos (ramificationIdxNat_pos hv_nat) (inertiaDegNat_pos hv_nat))
    (Finset.single_le_sum (f := fun u ↦ ramificationIdxNat K (primeCharNat R ρ) u *
      inertiaDegNat K (primeCharNat R ρ) u) (fun _ _ ↦ Nat.zero_le _) hv')

/-- Existence and uniqueness of the inertia degree `f(ρ)` satisfying
`Nat.card (R ⧸ ρ.asIdeal) = (primeCharNat R ρ) ^ f`. -/
theorem existsUnique_inertiaDegPrime (R : Subring K) (ρ : HeightOneSpectrum R) :
    ∃! f : ℕ, Nat.card (R ⧸ ρ.asIdeal) = (primeCharNat R ρ) ^ f := by
  let p := primeCharNat R ρ
  have hp : p.Prime := prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := quotientZModModule ρ.asIdeal p (natCast_primeCharNat_mem R ρ)
  have _ : Finite (R ⧸ ρ.asIdeal) := finite_quotient_of_ne_bot ρ.ne_bot
  have hcard : Nat.card (R ⧸ ρ.asIdeal) = p ^ Module.finrank (ZMod p) (R ⧸ ρ.asIdeal) := by
    rw [@Module.natCard_eq_pow_finrank (ZMod p) (R ⧸ ρ.asIdeal) _ _ _ Module.Finite.of_finite,
      Nat.card_zmod]
  exact ⟨Module.finrank (ZMod p) (R ⧸ ρ.asIdeal), hcard,
    fun f hf ↦ Nat.pow_right_injective hp.one_lt (hf.symm.trans hcard)⟩

/-- The inertia degree `f(ρ)` of `ρ : HeightOneSpectrum R`, characterized by
`|R ⧸ ρ| = p ^ f(ρ)`. -/
noncomputable def inertiaDegPrime (R : Subring K) (ρ : HeightOneSpectrum R) : ℕ :=
  Classical.choose (existsUnique_inertiaDegPrime R ρ).exists

/-- Definitional characterization of `inertiaDegPrime`. -/
lemma inertiaDegPrime_def (R : Subring K) (ρ : HeightOneSpectrum R) :
    inertiaDegPrime R ρ = Classical.choose (existsUnique_inertiaDegPrime R ρ).exists := by rfl

/-- Cardinality of the residue field `R ⧸ ρ.asIdeal`:
`Nat.card (R ⧸ ρ.asIdeal) = (primeCharNat R ρ) ^ inertiaDegPrime R ρ`. -/
theorem natCard_quotient_asIdeal_eq_pow_inertiaDegPrime (R : Subring K)
    (ρ : HeightOneSpectrum R) :
    Nat.card (R ⧸ ρ.asIdeal) = (primeCharNat R ρ) ^ inertiaDegPrime R ρ :=
  Classical.choose_spec (existsUnique_inertiaDegPrime R ρ).exists

/-- `inertiaDegPrime R ρ` equals the `ZMod (primeCharNat R ρ)`-dimension of `R ⧸ ρ.asIdeal`. -/
theorem inertiaDegPrime_eq_finrank (R : Subring K) (ρ : HeightOneSpectrum R) :
    let _ := quotientZModModule ρ.asIdeal (primeCharNat R ρ) (natCast_primeCharNat_mem R ρ)
    inertiaDegPrime R ρ = Module.finrank (ZMod (primeCharNat R ρ)) (R ⧸ ρ.asIdeal) := by
  let p := primeCharNat R ρ
  have hp : p.Prime := prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := quotientZModModule ρ.asIdeal p (natCast_primeCharNat_mem R ρ)
  have _ : Finite (R ⧸ ρ.asIdeal) := finite_quotient_of_ne_bot ρ.ne_bot
  refine (existsUnique_inertiaDegPrime R ρ).unique
    (natCard_quotient_asIdeal_eq_pow_inertiaDegPrime R ρ) ?_
  rw [@Module.natCard_eq_pow_finrank (ZMod p) (R ⧸ ρ.asIdeal) _ _ _ Module.Finite.of_finite,
    Nat.card_zmod]

/-- `inertiaDegPrime R ρ` is strictly positive. -/
theorem inertiaDegPrime_pos (R : Subring K) (ρ : HeightOneSpectrum R) :
    0 < inertiaDegPrime R ρ := by
  by_contra h0
  have hcard := natCard_quotient_asIdeal_eq_pow_inertiaDegPrime R ρ
  rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hcard
  have _ : Finite (R ⧸ ρ.asIdeal) := finite_quotient_of_ne_bot ρ.ne_bot
  have _ : Nontrivial (R ⧸ ρ.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr ρ.isPrime.ne_top
  exact absurd hcard Finite.one_lt_card.ne'

/-- For every prime `v ∈ primeFiberOK R ρ`, `inertiaDegPrime R ρ` divides `inertiaDegNat K p v`.
-/
theorem inertiaDegPrime_dvd_inertiaDegNat (R : Subring K)
    {ρ : HeightOneSpectrum R} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primeFiberOK R ρ) :
    inertiaDegPrime R ρ ∣ inertiaDegNat K (primeCharNat R ρ) v := by
  let p := primeCharNat R ρ
  have hp : p.Prime := prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  let _ : Field (R ⧸ ρ.asIdeal) := Ideal.Quotient.field ρ.asIdeal
  let _ := quotientZModModule ρ.asIdeal p (natCast_primeCharNat_mem R ρ)
  have hv_nat : v ∈ primesOverNat K p := mem_primesOverNat_of_mem_primeFiberOK hv
  let B := (integralClosure R K).toSubring
  rw [primeFiberOK_def] at hv
  obtain ⟨w, hw, hvw⟩ := hv
  rw [mem_primeFiber_iff] at hw
  have hv_as : v.asIdeal = w.asIdeal.comap
      (ringOfIntegersInclusion B (ringOfIntegers_le_integralClosure_subring R)) := by
    rw [← hvw, underRingOfIntegers_asIdeal]
  let e : (𝓞 K ⧸ v.asIdeal) ≃+* (B ⧸ w.asIdeal) :=
    (Ideal.quotEquivOfEq hv_as).trans (quotientComapEquivQuotient B w.ne_bot)
  have hcomap_RB : w.asIdeal.comap (algebraMap R (integralClosure R K)) = ρ.asIdeal := by
    rw [← hw, HeightOneSpectrum.under_asIdeal]
  let ψ : (R ⧸ ρ.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
    e.symm.toRingHom.comp
      (Ideal.quotientMap w.asIdeal (algebraMap R (integralClosure R K)) hcomap_RB.ge)
  let _ : Algebra (R ⧸ ρ.asIdeal) (𝓞 K ⧸ v.asIdeal) := ψ.toAlgebra
  have hp_v : (p : 𝓞 K) ∈ v.asIdeal := by
    have hL : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv_nat
    simpa [Ideal.mem_comap] using (show (p : ℤ) ∈ v.asIdeal.comap (algebraMap ℤ (𝓞 K)) from by
      rw [← Ideal.under_def, ← hL.over]; exact Ideal.mem_span_singleton_self _)
  let _ := quotientZModModule v.asIdeal p hp_v
  have _ : IsScalarTower (ZMod p) (R ⧸ ρ.asIdeal) (𝓞 K ⧸ v.asIdeal) := ⟨fun a b c ↦ by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    simp only [Nat.cast_smul_eq_nsmul, Algebra.smul_def, eq_natCast, map_mul, map_natCast,
      mul_assoc]⟩
  have _ : Finite (R ⧸ ρ.asIdeal) := finite_quotient_of_ne_bot ρ.ne_bot
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := by
    have hcard := natCard_quotient_pow_eq_pow_inertiaDegNat hv_nat 1
    rw [pow_one, pow_one] at hcard
    exact Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  have _ : Module.Finite (ZMod p) (R ⧸ ρ.asIdeal) := Module.Finite.of_finite
  have _ : Module.Finite (R ⧸ ρ.asIdeal) (𝓞 K ⧸ v.asIdeal) := Module.Finite.of_finite
  have hmul := Module.finrank_mul_finrank (ZMod p) (R ⧸ ρ.asIdeal) (𝓞 K ⧸ v.asIdeal)
  have hf_v : Module.finrank (ZMod p) (𝓞 K ⧸ v.asIdeal) = inertiaDegNat K p v := by
    have hcard := natCard_quotient_pow_eq_pow_inertiaDegNat hv_nat 1
    rw [pow_one, pow_one,
      @Module.natCard_eq_pow_finrank (ZMod p) (𝓞 K ⧸ v.asIdeal) _ _ _ Module.Finite.of_finite,
      Nat.card_zmod] at hcard
    exact Nat.pow_right_injective hp.one_lt hcard
  rw [hf_v, ← inertiaDegPrime_eq_finrank R ρ] at hmul
  exact ⟨_, hmul.symm⟩

/-- Exact divisibility `inertiaDegPrime R ρ ∣ efPrime R ρ`. -/
theorem inertiaDegPrime_dvd_efPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : inertiaDegPrime R ρ ∣ efPrime R ρ := by
  rw [efPrime_def]
  refine Finset.dvd_sum fun v hv ↦ ?_
  have hv' : v ∈ primeFiberOK R ρ := (Set.Finite.mem_toFinset _).mp hv
  exact dvd_mul_of_dvd_right (inertiaDegPrime_dvd_inertiaDegNat R hv') _

/-- The ramification index `e(ρ) = ef(ρ) / f(ρ)` of `ρ : HeightOneSpectrum R`. -/
noncomputable def ramificationIdxPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : ℕ :=
  efPrime R ρ / inertiaDegPrime R ρ

/-- Definitional characterization of `ramificationIdxPrime`. -/
lemma ramificationIdxPrime_def (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R) :
    ramificationIdxPrime R ρ = efPrime R ρ / inertiaDegPrime R ρ := by rfl

/-- Exact multiplicative identity `e(ρ) * f(ρ) = ef(ρ)`. -/
theorem ramificationIdxPrime_mul_inertiaDegPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) :
    ramificationIdxPrime R ρ * inertiaDegPrime R ρ = efPrime R ρ := by
  rw [ramificationIdxPrime_def, Nat.div_mul_cancel (inertiaDegPrime_dvd_efPrime R ρ)]

/-- `ramificationIdxPrime R ρ` is strictly positive. -/
theorem ramificationIdxPrime_pos (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) : 0 < ramificationIdxPrime R ρ := by
  by_contra h0
  have he0 : ramificationIdxPrime R ρ = 0 := Nat.eq_zero_of_not_pos h0
  have hmul := ramificationIdxPrime_mul_inertiaDegPrime R ρ
  rw [he0, zero_mul] at hmul
  exact (efPrime_pos R ρ).ne hmul

end OrderPrimeInvariants

section PadicCompletionBridge

private def spanIntPowEquivZModPow (p : ℕ) (n : ℕ) :
    (ℤ ⧸ (Ideal.span {(p : ℤ)} : Ideal ℤ) ^ n) ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow, Nat.cast_pow])).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

private lemma spanIntPowEquivZModPow_mk (p n : ℕ) (z : ℤ) :
    spanIntPowEquivZModPow p n (Ideal.Quotient.mk _ z) = (z : ZMod (p ^ n)) := by
  rfl

private lemma spanIntPowEquivZModPow_symm_intCast (p n : ℕ) (z : ℤ) :
    (spanIntPowEquivZModPow p n).symm (z : ZMod (p ^ n)) = Ideal.Quotient.mk _ z := by
  rw [← spanIntPowEquivZModPow_mk, (spanIntPowEquivZModPow p n).symm_apply_apply]

private lemma zmodCast_comp_spanIntPowEquivZModPow {p m n : ℕ} (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp
        (spanIntPowEquivZModPow p n).toRingHom =
      (spanIntPowEquivZModPow p m).toRingHom.comp
        (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) h) := by
  apply Ideal.Quotient.ringHom_ext
  ext z
  simp

private noncomputable def padicIntLiftMap (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p] →+* ℤ ⧸ (Ideal.span {(p : ℤ)} : Ideal ℤ) ^ n :=
  (spanIntPowEquivZModPow p n).symm.toRingHom.comp (PadicInt.toZModPow n)

private lemma padicIntLiftMap_compat (p : ℕ) [Fact p.Prime] {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp (padicIntLiftMap p n) =
      padicIntLiftMap p m := by
  ext x
  simp only [padicIntLiftMap, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  apply (spanIntPowEquivZModPow p m).injective
  have hc := RingHom.congr_fun (zmodCast_comp_spanIntPowEquivZModPow (p := p) hle)
    ((spanIntPowEquivZModPow p n).symm (PadicInt.toZModPow n x))
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at hc
  rw [← hc]
  simpa only [RingEquiv.apply_symm_apply, RingHom.coe_comp, Function.comp_apply] using
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n hle) x

private noncomputable def adicToPadicMap (p : ℕ) (n : ℕ) :
    AdicCompletion (Ideal.span {(p : ℤ)}) ℤ →+* ZMod (p ^ n) :=
  (spanIntPowEquivZModPow p n).toRingHom.comp
    (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n).toRingHom

private lemma adicToPadicMap_compat (p : ℕ) (m n : ℕ) (hle : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))).comp (adicToPadicMap p n) =
      adicToPadicMap p m := by
  ext x
  simp only [adicToPadicMap, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgHom.coe_toRingHom]
  have hc := RingHom.congr_fun (zmodCast_comp_spanIntPowEquivZModPow (p := p) hle)
    (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n x)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom] at hc
  rw [hc]
  exact congrArg (spanIntPowEquivZModPow p m) (AdicCompletion.factor_evalₐ hle x)

/-- Canonical ring isomorphism `ℤ_[p] ≃+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ`. -/
noncomputable def padicIntEquivAdicCompletion (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
  let φ : ℤ_[p] →+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
    AdicCompletion.liftRingHom (Ideal.span {(p : ℤ)}) (padicIntLiftMap p)
      (padicIntLiftMap_compat p)
  let ψ : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ →+* ℤ_[p] :=
    PadicInt.lift (adicToPadicMap_compat p)
  have hψφ : ψ.comp φ = RingHom.id ℤ_[p] := by
    rw [← PadicInt.toZModPow_eq_iff_ext]
    refine fun n ↦ RingHom.ext fun x ↦ ?_
    have hs := RingHom.congr_fun (PadicInt.lift_spec (adicToPadicMap_compat p) n) (φ x)
    simp only [RingHom.coe_comp, Function.comp_apply, adicToPadicMap, AlgHom.toRingHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgHom.coe_toRingHom] at hs
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, ψ]
    rw [hs]
    change (spanIntPowEquivZModPow p n) (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n
      (AdicCompletion.liftRingHom _ (padicIntLiftMap p) (padicIntLiftMap_compat p) x)) = _
    rw [AdicCompletion.evalₐ_liftRingHom]
    exact (spanIntPowEquivZModPow p n).apply_symm_apply _
  have hφψ : φ.comp ψ = RingHom.id (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) := by
    refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    change AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n (AdicCompletion.liftRingHom _
      (padicIntLiftMap p) (padicIntLiftMap_compat p) (ψ x)) = _
    rw [AdicCompletion.evalₐ_liftRingHom]
    have hs := RingHom.congr_fun (PadicInt.lift_spec (adicToPadicMap_compat p) n) x
    simp only [RingHom.coe_comp, Function.comp_apply, adicToPadicMap, AlgHom.toRingHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgHom.coe_toRingHom] at hs
    exact (spanIntPowEquivZModPow p n).symm_apply_eq.mpr hs
  RingEquiv.ofRingHom φ ψ hφψ hψφ

/-- Evaluation at level `n` after `padicIntEquivAdicCompletion` recovers `PadicInt.toZModPow`.
-/
@[simp, grind =] lemma evalₐ_padicIntEquivAdicCompletion (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : ℤ_[p]) :
    AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n (padicIntEquivAdicCompletion p x) =
      (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow, Nat.cast_pow])).symm
        ((Int.quotientSpanNatEquivZMod (p ^ n)).symm (PadicInt.toZModPow n x)) := by
  change AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n (AdicCompletion.liftRingHom _
    (padicIntLiftMap p) (padicIntLiftMap_compat p) x) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  rfl

/-- `padicIntEquivAdicCompletion` preserves integer casts. -/
theorem padicIntEquivAdicCompletion_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) :
    padicIntEquivAdicCompletion p (z : ℤ_[p]) =
      AdicCompletion.of (Ideal.span {(p : ℤ)}) ℤ z := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_padicIntEquivAdicCompletion, AdicCompletion.evalₐ_of]
  change (spanIntPowEquivZModPow p n).symm (PadicInt.toZModPow n (z : ℤ_[p])) =
    Ideal.Quotient.mk _ z
  rw [map_intCast, spanIntPowEquivZModPow_symm_intCast]

/-- The inverse of `padicIntEquivAdicCompletion` sends `AdicCompletion.of _ ℤ z` to
`(z : ℤ_[p])`. -/
@[simp, grind =] lemma padicIntEquivAdicCompletion_symm_of (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (padicIntEquivAdicCompletion p).symm (AdicCompletion.of (Ideal.span {(p : ℤ)}) ℤ z) =
      (z : ℤ_[p]) := by
  rw [← padicIntEquivAdicCompletion_intCast, (padicIntEquivAdicCompletion p).symm_apply_apply]

/-- Canonical `ℤ`-algebra map from `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` to
`AdicCompletion ρ.asIdeal R`. -/
noncomputable def adicCompletionIntToAdicCompletion {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    AdicCompletion (Ideal.span {(p : ℤ)}) ℤ →ₐ[ℤ] AdicCompletion ρ.asIdeal R :=
  AdicCompletion.mapₐ (I := Ideal.span {(p : ℤ)}) (I' := ρ.asIdeal) (Algebra.ofId ℤ R)
    (hp ▸ comap_primeCharNat R ρ ▸ le_rfl)

/-- Definitional characterization of `adicCompletionIntToAdicCompletion`. -/
lemma adicCompletionIntToAdicCompletion_def {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    adicCompletionIntToAdicCompletion R ρ hp =
      AdicCompletion.mapₐ (I := Ideal.span {(p : ℤ)}) (I' := ρ.asIdeal) (Algebra.ofId ℤ R)
        (hp ▸ comap_primeCharNat R ρ ▸ le_rfl) := by rfl

/-- `adicCompletionIntToAdicCompletion` sends `AdicCompletion.of _ ℤ z` to
`AdicCompletion.of _ R z`. -/
@[simp, grind =] lemma adicCompletionIntToAdicCompletion_of {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) (z : ℤ) :
    adicCompletionIntToAdicCompletion R ρ hp (AdicCompletion.of (Ideal.span {(p : ℤ)}) ℤ z) =
      AdicCompletion.of ρ.asIdeal R (z : R) := by
  change AdicCompletion.mapₐ _ _ (AdicCompletion.of _ ℤ z) = _
  rw [AdicCompletion.mapₐ_of]
  rfl

/-- Canonical `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ`-algebra structure on
`AdicCompletion ρ.asIdeal R` (explicit non-instance helper). -/
@[instance_reducible]
noncomputable def adicCompletionIntAlgebra {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    Algebra (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R) :=
  (adicCompletionIntToAdicCompletion R ρ hp).toRingHom.toAlgebra

/-- Canonical `ℤ_[p]`-algebra structure on `AdicCompletion ρ.asIdeal R` via
`padicIntEquivAdicCompletion` and `AdicCompletion.mapₐ` (explicit non-instance helper). -/
@[instance_reducible]
noncomputable def adicCompletionPadicIntAlgebra {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime]
    (hp : p = primeCharNat R ρ) :
    Algebra ℤ_[p] (AdicCompletion ρ.asIdeal R) :=
  ((adicCompletionIntToAdicCompletion R ρ hp).toRingHom.comp
    (padicIntEquivAdicCompletion p).toRingHom).toAlgebra

/-- Action of `algebraMap ℤ_[p] (AdicCompletion ρ.asIdeal R)` under
`adicCompletionPadicIntAlgebra`. -/
lemma algebraMap_adicCompletionPadicIntAlgebra_apply {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime] (hp : p = primeCharNat R ρ)
    (x : ℤ_[p]) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    algebraMap ℤ_[p] (AdicCompletion ρ.asIdeal R) x =
      adicCompletionIntToAdicCompletion R ρ hp (padicIntEquivAdicCompletion p x) := by rfl

/-- Action of `algebraMap (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R)`
under `adicCompletionIntAlgebra`. -/
lemma algebraMap_adicCompletionIntAlgebra_apply {K : Type*} [Field K] [NumberField K]
    (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ)
    (x : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) :
    let _ := adicCompletionIntAlgebra R ρ hp
    algebraMap (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R) x =
      adicCompletionIntToAdicCompletion R ρ hp x := by rfl

end PadicCompletionBridge

section LocalQuotientNorm

variable {K : Type*} [Field K]

private lemma isFractionRing_localSubringAt (R : Type*) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (ρ : HeightOneSpectrum R) : IsFractionRing (localSubringAt R K ρ) K :=
  IsFractionRing.of_field _ K fun z ↦
    let ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R) z
    ⟨⟨algebraMap R K a, algebraMap_mem_localSubringAt ρ a⟩,
      ⟨algebraMap R K b, algebraMap_mem_localSubringAt ρ b⟩, hab.symm⟩

variable [NumberField K]

private lemma primesOfOverring_integralClosure_localSubringAt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) :
    primesOfOverring (integralClosure (localSubringAt R K ρ) K).toSubring =
      primeFiberOK R ρ := by
  let Rρ := localSubringAt R K ρ
  have _ : IsFractionRing Rρ K := isFractionRing_localSubringAt (R := R) ρ
  ext v
  rw [mem_primesOfOverring_iff, mem_primeFiberOK_iff_localSubringAt_le]
  refine ⟨fun hB_le x hx ↦ hB_le (Subalgebra.algebraMap_mem (integralClosure Rρ K) ⟨x, hx⟩), ?_⟩
  intro hRρ_le x ⟨q, hqm, hq⟩
  let L := localSubringAt (𝓞 K) K v
  have _ : IsFractionRing L K := isFractionRing_localSubringAt (R := 𝓞 K) v
  have hIC : IsIntegrallyClosed L :=
    (inferInstance : IsIntegrallyClosed (v.valuation K).valuationSubring).of_equiv
      (RingEquiv.subringCongr (localSubringAt_eq_valuationSubring (𝓞 K) K v).symm)
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp hIC
    (⟨q.map (Subring.inclusion hRρ_le), hqm.map _, by rwa [Polynomial.eval₂_map]⟩ : IsIntegral L x)
  exact hy ▸ y.2

private lemma natCast_subring_ne_zero {S : Subring K} {p : ℕ} (hp : p.Prime) : (p : S) ≠ 0 :=
  fun h0 ↦ Nat.cast_ne_zero.mpr hp.ne_zero (congrArg (Subtype.val : S → K) h0)

private lemma span_natCast_ne_bot_of_subring {S : Subring K} {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : S)} ≠ ⊥ := fun hbot ↦
  natCast_subring_ne_zero hp (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _))

private lemma count_normalizedFactors_span_natCast_of_mem_primeFiberOK
    (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primeFiberOK R ρ) :
    let B := (integralClosure (localSubringAt R K ρ) K).toSubring
    let p := primeCharNat R ρ
    let I : Ideal B := Ideal.span {(p : B)}
    let J := I.comap (ringOfIntegersInclusion B (ringOfIntegers_le_of_isDedekindDomain B))
    (UniqueFactorizationMonoid.normalizedFactors J).count v.asIdeal =
      ramificationIdxNat K p v := by
  intro B p I J
  have _ : IsFractionRing (localSubringAt R K ρ) K := isFractionRing_localSubringAt (R := R) ρ
  have hp_prime : p.Prime := prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hI_ne : I ≠ ⊥ := span_natCast_ne_bot_of_subring hp_prime
  obtain ⟨w, rfl⟩ : v ∈ primesOfOverring B :=
    (primesOfOverring_integralClosure_localSubringAt R ρ).symm ▸ hv
  rw [count_normalizedFactors_comap_eq B hI_ne w]
  let v' := underRingOfIntegers B w
  let e := ramificationIdxNat K p v'
  have hpow : ∀ k : ℕ, I ≤ w.asIdeal ^ k ↔ k ≤ e := fun k ↦ by
    have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [Ideal.span_singleton_le_iff_mem, ← w.intValuation_le_pow_iff_mem,
      ← w.valuation_of_algebraMap (K := K)]
    have hcoe : (algebraMap B K (p : B)) = (algebraMap (𝓞 K) K (p : 𝓞 K)) := by
      rw [map_natCast, map_natCast]
    change w.valuation K (algebraMap B K (p : B)) ≤ WithZero.exp (-k : ℤ) ↔ k ≤ e
    rw [hcoe, ← valuation_underRingOfIntegers_eq B w, v'.valuation_of_algebraMap,
      v'.intValuation_le_pow_iff_mem, ← Ideal.span_singleton_le_iff_mem,
      span_le_pow_iff_le_idealVal v' hp0, idealVal_natCast_eq_ramificationIdxNat]
  exact Ideal.count_normalizedFactors_eq ((hpow e).mpr le_rfl)
    (by rw [hpow (e + 1)]; exact Nat.not_succ_le_self e)

private lemma count_normalizedFactors_span_natCast_of_notMem_primeFiberOK
    (R : Subring K) [IsFractionRing R K] (ρ : HeightOneSpectrum R)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ primeFiberOK R ρ) :
    let B := (integralClosure (localSubringAt R K ρ) K).toSubring
    let p := primeCharNat R ρ
    let I : Ideal B := Ideal.span {(p : B)}
    let J := I.comap (ringOfIntegersInclusion B (ringOfIntegers_le_of_isDedekindDomain B))
    (UniqueFactorizationMonoid.normalizedFactors J).count v.asIdeal = 0 := by
  intro B p I J
  have _ : IsFractionRing (localSubringAt R K ρ) K := isFractionRing_localSubringAt (R := R) ρ
  have hv' : v ∉ primesOfOverring B := by rwa [primesOfOverring_integralClosure_localSubringAt R ρ]
  exact count_normalizedFactors_comap_eq_zero B
    (span_natCast_ne_bot_of_subring (prime_primeCharNat R ρ)) hv'

/-- Cardinality of `(integralClosure (localSubringAt R K ρ) K) ⧸ (p)`:
`Nat.card (B_ρ ⧸ p B_ρ) = p ^ efPrime R ρ`. -/
theorem natCard_quotient_span_integralClosure_localSubringAt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) :
    let B := (integralClosure (localSubringAt R K ρ) K).toSubring
    Nat.card (B ⧸ Ideal.span {(primeCharNat R ρ : B)}) =
      (primeCharNat R ρ) ^ efPrime R ρ := by
  classical
  intro B
  have _ : IsFractionRing (localSubringAt R K ρ) K := isFractionRing_localSubringAt (R := R) ρ
  let p := primeCharNat R ρ
  have hp_prime : p.Prime := prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp_prime⟩
  let I : Ideal B := Ideal.span {(p : B)}
  have hI_ne : I ≠ ⊥ := span_natCast_ne_bot_of_subring hp_prime
  let _ := quotientZModModule I p (Ideal.subset_span rfl)
  have _ : Finite (B ⧸ I) := finite_quotient_of_ne_bot hI_ne
  set d := Module.finrank (ZMod p) (B ⧸ I)
  have hcard_pow : Nat.card (B ⧸ I) = p ^ d := by
    rw [@Module.natCard_eq_pow_finrank (ZMod p) (B ⧸ I) _ _ _ Module.Finite.of_finite,
      Nat.card_zmod]
  let J := I.comap (ringOfIntegersInclusion B (ringOfIntegers_le_of_isDedekindDomain B))
  have hJ_ne : J ≠ ⊥ := comap_ne_bot_of_ne_bot B (ringOfIntegers_le_of_isDedekindDomain B) hI_ne
  have hval_card : padicValNat p (Ideal.absNorm J) = d := by
    rw [absNorm_comap_eq_natCard_quotient B hI_ne, hcard_pow, Nat.padicValNat_def,
      Nat.multiplicity_prime_pow]
  have hval_sum : padicValNat p (Ideal.absNorm J) = efPrime R ρ := by
    rw [padicValNat_absNorm_eq_sum_inertiaDegNat p hJ_ne, efPrime_def,
      ← Finset.sum_subset (fun v hv ↦ mem_primesOverNat_of_mem_primeFiberOK
          ((primeFiberOK_finite R ρ).mem_toFinset.mp hv))
        fun v _ hv ↦ by
          rw [count_normalizedFactors_span_natCast_of_notMem_primeFiberOK R ρ
            (fun h ↦ hv ((primeFiberOK_finite R ρ).mem_toFinset.mpr h)), zero_mul]]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [count_normalizedFactors_span_natCast_of_mem_primeFiberOK R ρ
        ((primeFiberOK_finite R ρ).mem_toFinset.mp hv)]
  rw [hcard_pow, ← hval_card, hval_sum]

private noncomputable def integralClosureSubalgebraEquivToSubring (S : Subring K) :
    integralClosure S K ≃+* (integralClosure S K).toSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma card_quotient_span_natCast_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (p : ℕ) :
    Nat.card (A ⧸ Ideal.span {(p : A)}) = Nat.card (B ⧸ Ideal.span {(p : B)}) := by
  have hmap : Ideal.span {(p : B)} = (Ideal.span {(p : A)}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_natCast]
  exact Nat.card_congr (Ideal.quotientEquiv (Ideal.span {(p : A)}) (Ideal.span {(p : B)})
    e hmap).toEquiv

/-- Cardinality of `localSubringAt R K ρ ⧸ (p)`:
`Nat.card (R_ρ ⧸ p R_ρ) = p ^ efPrime R ρ`. -/
theorem natCard_quotient_span_localSubringAt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) :
    Nat.card (localSubringAt R K ρ ⧸ Ideal.span {(primeCharNat R ρ : localSubringAt R K ρ)}) =
      (primeCharNat R ρ) ^ efPrime R ρ := by
  let Rρ := localSubringAt R K ρ
  have _ : IsFractionRing Rρ K := isFractionRing_localSubringAt (R := R) ρ
  let B' := integralClosure Rρ K
  let B := B'.toSubring
  let p := primeCharNat R ρ
  have hp_ne0 : (p : B') ≠ 0 := natCast_subring_ne_zero (S := B) (prime_primeCharNat R ρ)
  let S : Submodule ℤ B' := (1 : Submodule Rρ B').restrictScalars ℤ
  let mulP : B' →ₗ[ℤ] B' := LinearMap.mul ℤ B' (p : B')
  let pS : Submodule ℤ B' := S.map mulP
  let pB : Submodule ℤ B' := (Ideal.span {(p : B')}).restrictScalars ℤ
  have hpS_le_S : pS ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp (show x ∈ (1 : Submodule Rρ B') from hx)
    exact Submodule.mem_one.mpr
      ⟨(p : Rρ) * r, by change _ = (p : B') * x; rw [← hr, map_mul, map_natCast]⟩
  have hpS_le_pB : pS ≤ pB := by rintro _ ⟨x, _, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  let e_S : (Rρ ⧸ (Ideal.span {(p : Rρ)}).restrictScalars ℤ) ≃ₗ[ℤ] ↥(S.map pS.mkQ) := by
    let ι : Rρ →ₗ[ℤ] B' := (Algebra.linearMap Rρ B').restrictScalars ℤ
    let f : Rρ →ₗ[ℤ] ↥(S.map pS.mkQ) :=
      LinearMap.codRestrict (S.map pS.mkQ) (pS.mkQ.comp ι) fun r ↦
        Submodule.mem_map.mpr ⟨ι r, Submodule.mem_one.mpr ⟨r, rfl⟩, rfl⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨_, ⟨y, hy, rfl⟩⟩
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp (show y ∈ (1 : Submodule Rρ B') from hy)
      exact ⟨r, Subtype.ext (by simp [f, ι, hr])⟩
    have hker : LinearMap.ker f = (Ideal.span {(p : Rρ)}).restrictScalars ℤ := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
      simp only [pS, Submodule.mem_map]
      refine ⟨fun ⟨x, hx, hxr⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨ι a, Submodule.mem_one.mpr ⟨a, rfl⟩, ?_⟩⟩
      · obtain ⟨a, ha⟩ := Submodule.mem_one.mp (show x ∈ (1 : Submodule Rρ B') from hx)
        exact ⟨a, FaithfulSMul.algebraMap_injective Rρ B' (by
          change algebraMap Rρ B' r = algebraMap Rρ B' ((p : Rρ) * a)
          change (p : B') * x = algebraMap Rρ B' r at hxr
          rw [map_mul, map_natCast, ha, ← hxr])⟩
      · change (p : B') * algebraMap Rρ B' a = algebraMap Rρ B' r
        rw [ha, map_mul, map_natCast]
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f hsurj)
  let e_B : (B' ⧸ S) ≃ₗ[ℤ] ↥(pB.map pS.mkQ) := by
    let g : B' →ₗ[ℤ] ↥(pB.map pS.mkQ) :=
      LinearMap.codRestrict (pB.map pS.mkQ) (pS.mkQ.comp mulP) fun b ↦
        Submodule.mem_map.mpr ⟨(p : B') * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨_, ⟨y, hy, rfl⟩⟩
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨b, Subtype.ext (by simp [g, mulP, hb])⟩
    have hker : LinearMap.ker g = S := by
      ext b
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      simp only [pS, Submodule.mem_map]
      exact ⟨fun ⟨x, hx, hxb⟩ ↦ (mul_left_cancel₀ hp_ne0
        (show (p : B') * x = (p : B') * b from hxb)) ▸ hx, fun hb ↦ ⟨b, hb, rfl⟩⟩
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective g hsurj)
  have h1 := Submodule.card_quotient_mul_card_quotient S pS hpS_le_S
  have h2 := Submodule.card_quotient_mul_card_quotient pB pS hpS_le_pB
  rw [← Nat.card_congr e_S.toEquiv, natCard_quotient_integralClosure_eq_index Rρ] at h1
  rw [← Nat.card_congr e_B.toEquiv, natCard_quotient_integralClosure_eq_index Rρ] at h2
  have h_eq : Nat.card (Rρ ⧸ Ideal.span {(p : Rρ)}) * (interRingOfIntegers Rρ).index =
      (interRingOfIntegers Rρ).index * Nat.card (B' ⧸ Ideal.span {(p : B')}) := h1.trans h2.symm
  rw [mul_comm (interRingOfIntegers Rρ).index] at h_eq
  rw [Nat.mul_right_cancel (Nat.pos_of_ne_zero (interRingOfIntegers Rρ).index_ne_zero) h_eq,
    card_quotient_span_natCast_eq_of_ringEquiv (integralClosureSubalgebraEquivToSubring Rρ) p]
  exact natCard_quotient_span_integralClosure_localSubringAt R ρ

/-- Cardinality of `Localization.AtPrime ρ.asIdeal ⧸ (p)`:
`Nat.card (Localization.AtPrime ρ.asIdeal ⧸ Ideal.span {(p : _)}) = p ^ efPrime R ρ`. -/
theorem natCard_quotient_span_localizationAtPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    Nat.card (Localization.AtPrime ρ.asIdeal ⧸
        Ideal.span {(p : Localization.AtPrime ρ.asIdeal)}) =
      p ^ efPrime R ρ := by
  subst hp
  rw [← card_quotient_span_natCast_eq_of_ringEquiv (localSubringAtEquiv R K ρ) (primeCharNat R ρ)]
  exact natCard_quotient_span_localSubringAt R ρ

/-- `ZMod p`-dimension of `Localization.AtPrime ρ.asIdeal ⧸ Ideal.span {(p : _)}` equals
`efPrime R ρ`. -/
theorem finrank_quotient_span_localizationAtPrime (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let I : Ideal (Localization.AtPrime ρ.asIdeal) :=
      Ideal.span {(p : Localization.AtPrime ρ.asIdeal)}
    let _ := quotientZModModule I p (Ideal.subset_span rfl)
    Module.finrank (ZMod p) (Localization.AtPrime ρ.asIdeal ⧸ I) = efPrime R ρ := by
  intro I _
  have hp_prime : p.Prime := hp ▸ prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hcard := natCard_quotient_span_localizationAtPrime R ρ hp
  have hfin : Finite (Localization.AtPrime ρ.asIdeal ⧸ I) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp_prime.ne_zero)
  have hfinMod : Module.Finite (ZMod p) (Localization.AtPrime ρ.asIdeal ⧸ I) :=
    Module.Finite.of_finite
  rw [@Module.natCard_eq_pow_finrank (ZMod p) (Localization.AtPrime ρ.asIdeal ⧸ I)
    _ _ _ hfinMod, Nat.card_zmod] at hcard
  exact Nat.pow_right_injective hp_prime.one_lt hcard

end LocalQuotientNorm

section PrimaryDecompositionNorm

variable {K : Type*} [Field K] [NumberField K]

private lemma isCoprime_of_isPrimary_radical_ne {R : Type*} [CommRing R]
    [Ring.DimensionLEOne R] {q₁ q₂ : Ideal R} (hq₁ : q₁.IsPrimary) (hq₂ : q₂.IsPrimary)
    (hne₁ : q₁.radical ≠ ⊥) (hne₂ : q₂.radical ≠ ⊥) (hrad : q₁.radical ≠ q₂.radical) :
    IsCoprime q₁ q₂ := by
  have _ : q₁.radical.IsMaximal := (Ideal.isPrime_radical hq₁).isMaximal hne₁
  have _ : q₂.radical.IsMaximal := (Ideal.isPrime_radical hq₂).isMaximal hne₂
  have hcop : IsCoprime q₁.radical q₂.radical := Ideal.isCoprime_of_isMaximal hrad
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.radical_eq_top]
  refine top_le_iff.mp ?_
  rw [← Ideal.isCoprime_iff_sup_eq.mp hcop]
  exact sup_le (Ideal.radical_mono le_sup_left) (Ideal.radical_mono le_sup_right)

private noncomputable def quotientPrimaryEquivLocalization (R : Subring K)
    (ρ : HeightOneSpectrum R) {q : Ideal R} (hq : q.IsPPrimary ρ.asIdeal) :
    (R ⧸ q) ≃+*
      (Localization.AtPrime ρ.asIdeal ⧸
        q.map (algebraMap R (Localization.AtPrime ρ.asIdeal))) := by
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have hmax : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  let f := algebraMap R (Localization.AtPrime ρ.asIdeal)
  let φ : R →+* Localization.AtPrime ρ.asIdeal ⧸ q.map f := (Ideal.Quotient.mk (q.map f)).comp f
  have hker : RingHom.ker φ = q := by
    ext r
    simp only [φ, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ (q.map f).comap f ↔ r ∈ q
    rw [Ideal.comap_map_algebraMap_eq_saturationBy ρ.asIdeal.primeCompl _ q,
      Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hq.isSaturatedBy_primeCompl]
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj ρ.asIdeal.primeCompl z
    have hsup_rad : Ideal.span {(s : R)} ⊔ q.radical = ⊤ := by
      rw [hq.radical_eq]
      by_contra hne
      exact s.2 ((hmax.eq_of_le hne le_sup_right).ge
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (s : R))))
    have hsup_top : Ideal.span {(s : R)} ⊔ q = ⊤ := by
      rw [← Ideal.radical_eq_top]
      exact top_le_iff.mp (hsup_rad ▸ sup_le
        (Ideal.le_radical.trans (Ideal.radical_mono le_sup_left)) (Ideal.radical_mono le_sup_right))
    obtain ⟨_, hu_mem, b, hb, hub⟩ :=
      Submodule.mem_sup.mp (hsup_top.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hu_mem
    obtain ⟨v, hv⟩ := (IsLocalization.map_units (Localization.AtPrime ρ.asIdeal) s).exists_left_inv
    refine ⟨a * u, Ideal.Quotient.eq.mpr ?_⟩
    have h1 : f (s : R) * f u + f b = 1 := by rw [← map_mul, ← map_add, ← hu, hub, map_one]
    have hmem : f (a * u) - z = (-v * f a) * f b := calc
      f (a * u) - z = v * (f (s : R) * (f (a * u) - z)) := by rw [← mul_assoc, hv, one_mul]
      _ = v * (f a * (f (s : R) * f u) - z * f (s : R)) := by rw [map_mul]; ring
      _ = (-v * f a) * f b := by rw [eq_sub_of_add_eq h1, hz]; ring
    exact hmem ▸ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hb)
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma prod_eq_span_of_primary_decomp (R : Subring K) {p : ℕ}
    (hp : p.Prime) {t : Finset (Ideal R)} (ht_inf : t.inf id = Ideal.span {(p : R)})
    (ht_prim : ∀ ⦃q'⦄, q' ∈ t → q'.IsPrimary)
    (ht_pair : (t : Set (Ideal R)).Pairwise (Function.onFun (· ≠ ·) Ideal.radical)) :
    ∏ q' ∈ t, q' = Ideal.span {(p : R)} := by
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have hp_ne0 : (p : R) ≠ 0 := natCast_subring_ne_zero hp
  have hcop : (t : Set (Ideal R)).Pairwise (Function.onFun IsCoprime id) := fun q₁ h₁ q₂ h₂ hne ↦ by
    have hrad_ne : ∀ ⦃q'⦄, q' ∈ t → q'.radical ≠ ⊥ := fun q' hq' hbot ↦ hp_ne0
      (Ideal.mem_bot.mp (hbot ▸ Ideal.le_radical ((ht_inf ▸ Finset.inf_le hq')
        (Ideal.mem_span_singleton_self _))))
    exact isCoprime_of_isPrimary_radical_ne (ht_prim h₁) (ht_prim h₂)
      (hrad_ne h₁) (hrad_ne h₂) (ht_pair h₁ h₂ hne)
  rw [show (∏ q' ∈ t, q') = ∏ q' ∈ t, id q' from rfl,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop, ← Finset.inf_eq_iInf]
  exact ht_inf

/-- **Lemma**: in a primary decomposition `∏ q_i = ⋂ q_i = (p)` in a
subring `R ≤ K` with fraction field `K`, every `ρ`-primary component `q` satisfies
`primeCharNat R ρ = p` and `Nat.card (R ⧸ q) = p ^ efPrime R ρ`. -/
theorem natCard_quotient_primary_of_span_prime (R : Subring K) [IsFractionRing R K] {p : ℕ}
    (hp : p.Prime) {t : Finset (Ideal R)} (ht_inf : t.inf id = Ideal.span {(p : R)})
    (ht_prim : ∀ ⦃q'⦄, q' ∈ t → q'.IsPrimary)
    (ht_pair : (t : Set (Ideal R)).Pairwise (Function.onFun (· ≠ ·) Ideal.radical))
    {q : Ideal R} (hq_mem : q ∈ t) {ρ : HeightOneSpectrum R} (hq_prim : q.IsPPrimary ρ.asIdeal) :
    (∏ q' ∈ t, q' = Ideal.span {(p : R)}) ∧ primeCharNat R ρ = p ∧
      Nat.card (R ⧸ q) = p ^ efPrime R ρ := by
  classical
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have hp_ne0 : (p : R) ≠ 0 := natCast_subring_ne_zero hp
  have hprod_eq := prod_eq_span_of_primary_decomp R hp ht_inf ht_prim ht_pair
  have hchar : primeCharNat R ρ = p := (primeCharNat_eq_iff hp).mpr
    (hq_prim.le ((ht_inf ▸ Finset.inf_le hq_mem) (Ideal.mem_span_singleton_self _)))
  refine ⟨hprod_eq, hchar, ?_⟩
  let f := algebraMap R (Localization.AtPrime ρ.asIdeal)
  have hmap_other : ∀ q' ∈ t, q' ≠ q → q'.map f = 1 := fun q' hq' hne ↦ by
    have hmax' : (q'.radical).IsMaximal := (Ideal.isPrime_radical (ht_prim hq')).isMaximal
      fun hbot ↦ hp_ne0 (Ideal.mem_bot.mp
        (hbot ▸ Ideal.le_radical ((ht_inf ▸ Finset.inf_le hq') (Ideal.mem_span_singleton_self _))))
    have hrad_ne : q'.radical ≠ ρ.asIdeal := hq_prim.radical_eq ▸ ht_pair hq' hq_mem hne
    have hnot : ¬ q'.radical ≤ ρ.asIdeal := fun hle ↦
      hrad_ne (hmax'.eq_of_le ρ.isPrime.ne_top hle)
    obtain ⟨x, hx_rad, hx_not⟩ := Set.not_subset.mp hnot
    obtain ⟨k, hk⟩ := hx_rad
    rw [Ideal.one_eq_top]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hk)
      (IsLocalization.map_units (Localization.AtPrime ρ.asIdeal)
        (⟨x ^ k, fun hm ↦ hx_not (ρ.isPrime.mem_of_pow_mem k hm)⟩ : ρ.asIdeal.primeCompl))
  have hmap_span : q.map f = Ideal.span {(p : Localization.AtPrime ρ.asIdeal)} := by
    calc q.map f = ∏ q' ∈ t, q'.map f :=
          (Finset.prod_eq_single_of_mem q hq_mem hmap_other).symm
      _ = (∏ q' ∈ t, q').map f := (map_prod (Ideal.mapHom f) id t).symm
      _ = (Ideal.span {(p : R)}).map f := by rw [hprod_eq]
      _ = Ideal.span {(p : Localization.AtPrime ρ.asIdeal)} := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Nat.card_congr (quotientPrimaryEquivLocalization R ρ hq_prim).toEquiv, hmap_span]
  exact natCard_quotient_span_localizationAtPrime R ρ hchar.symm

/-- Existence of a minimal primary decomposition `∏ q ∈ t, q = t.inf id = Ideal.span {(p : R)}` in
`R` in which each component `q ∈ t` is `ρ.asIdeal`-primary with `primeCharNat R ρ = p` and
`Nat.card (R ⧸ q) = p ^ efPrime R ρ`. -/
theorem exists_minimalPrimaryDecomposition_span_prime (R : Subring K) [IsFractionRing R K]
    {p : ℕ} (hp : p.Prime) :
    ∃ t : Finset (Ideal R),
      (Ideal.span {(p : R)}).IsMinimalPrimaryDecomposition t ∧
        ∏ q ∈ t, q = Ideal.span {(p : R)} ∧
        ∀ q ∈ t, ∃ ρ : HeightOneSpectrum R,
          q.IsPPrimary ρ.asIdeal ∧ primeCharNat R ρ = p ∧
            Nat.card (R ⧸ q) = p ^ efPrime R ρ := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  obtain ⟨t, ht⟩ := Ideal.exists_isMinimalPrimaryDecomposition (Ideal.span {(p : R)})
  obtain ⟨ht_inf, ht_prim, ht_pair, _⟩ := Ideal.isMinimalPrimaryDecomposition_iff_ideal.mp ht
  have hp_ne0 : (p : R) ≠ 0 := natCast_subring_ne_zero hp
  refine ⟨t, ht, prod_eq_span_of_primary_decomp R hp ht_inf ht_prim ht_pair, fun q hq ↦ ?_⟩
  have hrad_ne : q.radical ≠ ⊥ := fun hb ↦ hp_ne0 (Ideal.mem_bot.mp
    (hb ▸ Ideal.le_radical ((ht_inf ▸ Finset.inf_le hq) (Ideal.mem_span_singleton_self _))))
  let ρ : HeightOneSpectrum R := ⟨q.radical, Ideal.isPrime_radical (ht_prim hq), hrad_ne⟩
  have hqp : q.IsPPrimary ρ.asIdeal := ⟨ht_prim hq, rfl⟩
  obtain ⟨_, hchar, hcard⟩ :=
    natCard_quotient_primary_of_span_prime R hp ht_inf ht_prim ht_pair hq hqp
  exact ⟨ρ, hqp, hchar, hcard⟩

end PrimaryDecompositionNorm

section CompletionRankAndDimension

variable {K : Type*} [Field K] [NumberField K]

private lemma locMaxPowLeSpan (R : Subring K) (ρ : HeightOneSpectrum R)
    {p : ℕ} (hp : p = primeCharNat R ρ) :
    ∃ k : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime ρ.asIdeal)) ^ k ≤
      Ideal.span {(p : Localization.AtPrime ρ.asIdeal)} := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  let Rloc := Localization.AtPrime ρ.asIdeal
  let 𝔪 := IsLocalRing.maximalIdeal Rloc
  have _ : IsNoetherianRing Rloc :=
    IsLocalization.isNoetherianRing ρ.asIdeal.primeCompl Rloc inferInstance
  have _ : Ring.DimensionLEOne Rloc :=
    Ring.DimensionLEOne.localization Rloc ρ.asIdeal.primeCompl_le_nonZeroDivisors
  have hp_ne0 : (p : Rloc) ≠ 0 := fun h ↦ natCast_subring_ne_zero (hp ▸ prime_primeCharNat R ρ)
    (IsLocalization.injective Rloc ρ.asIdeal.primeCompl_le_nonZeroDivisors (by simpa using h))
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian 𝔪)
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨hPp_le, hPprime⟩ ↦ (IsLocalRing.eq_maximalIdeal (hPprime.isMaximal
    fun hbot ↦ hp_ne0 (Ideal.mem_bot.mp (hbot ▸ hPp_le
      (Ideal.mem_span_singleton_self (p : Rloc)))))).ge

private noncomputable def adicCompletionToQuotLoc (R : Subring K)
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    AdicCompletion ρ.asIdeal R →+*
      (Localization.AtPrime ρ.asIdeal ⧸
        Ideal.span {(p : Localization.AtPrime ρ.asIdeal)}) :=
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  let 𝔪 := IsLocalRing.maximalIdeal (Localization.AtPrime ρ.asIdeal)
  (Ideal.Quotient.factor (Classical.choose_spec (locMaxPowLeSpan R ρ hp))).comp
    ((AdicCompletion.evalₐ 𝔪 (Classical.choose (locMaxPowLeSpan R ρ hp))).toRingHom.comp
      (AdicCompletion.localizationAtPrimeAlgEquiv ρ.asIdeal).toAlgHom.toRingHom)

/-- Canonical ring isomorphism
`AdicCompletion ρ.asIdeal R ⧸ (p) ≃+* Localization.AtPrime ρ.asIdeal ⧸ (p)`. -/
noncomputable def quotientSpanAdicCompletionEquivLocalization (R : Subring K)
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    (AdicCompletion ρ.asIdeal R ⧸ Ideal.span {(p : AdicCompletion ρ.asIdeal R)}) ≃+*
      (Localization.AtPrime ρ.asIdeal ⧸
        Ideal.span {(p : Localization.AtPrime ρ.asIdeal)}) := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  let Rloc := Localization.AtPrime ρ.asIdeal
  let 𝔪 := IsLocalRing.maximalIdeal Rloc
  have _ : IsNoetherianRing Rloc :=
    IsLocalization.isNoetherianRing ρ.asIdeal.primeCompl Rloc inferInstance
  let k := Classical.choose (locMaxPowLeSpan R ρ hp)
  have hk := Classical.choose_spec (locMaxPowLeSpan R ρ hp)
  let eloc := AdicCompletion.localizationAtPrimeAlgEquiv ρ.asIdeal
  let ψ := adicCompletionToQuotLoc R ρ hp
  have hsurj : Function.Surjective ψ := (Ideal.Quotient.factor_surjective hk).comp
    ((AdicCompletion.surjective_evalₐ 𝔪 k).comp eloc.surjective)
  have hker : RingHom.ker ψ = Ideal.span {(p : AdicCompletion ρ.asIdeal R)} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨y, hy⟩ :=
        AdicCompletion.exists_sub_algebraMap_mem_map_pow (IsNoetherian.noetherian 𝔪) k (eloc x)
      have hy_span : eloc x - algebraMap Rloc (AdicCompletion 𝔪 Rloc) y ∈
          Ideal.span {(p : AdicCompletion 𝔪 Rloc)} := by
        have hs := Ideal.map_mono (f := algebraMap Rloc (AdicCompletion 𝔪 Rloc)) hk
        rw [Ideal.map_span, Set.image_singleton, map_natCast] at hs
        exact hs hy
      have hψy : Ideal.Quotient.mk (Ideal.span {(p : Rloc)}) y = 0 := by
        have hdiff : Ideal.Quotient.factor hk (AdicCompletion.evalₐ 𝔪 k
            (eloc x - algebraMap Rloc (AdicCompletion 𝔪 Rloc) y)) = 0 := by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy_span
          rw [hc, map_mul, map_mul, map_natCast, map_natCast]
          change ((p : ℕ) : Rloc ⧸ Ideal.span {(p : Rloc)}) * _ = 0
          rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : Rloc)})),
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : Rloc)),
            zero_mul]
        rw [map_sub, map_sub, show Ideal.Quotient.factor hk
            (AdicCompletion.evalₐ 𝔪 k (eloc x)) = 0 from hx, zero_sub, neg_eq_zero] at hdiff
        change Ideal.Quotient.factor hk
            (AdicCompletion.evalₐ 𝔪 k (AdicCompletion.of 𝔪 Rloc y)) = 0 at hdiff
        rwa [AdicCompletion.evalₐ_of, Ideal.Quotient.factor_mk] at hdiff
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hψy)
      have heloc_x : eloc x ∈ Ideal.span {(p : AdicCompletion 𝔪 Rloc)} := by
        rw [show eloc x = (eloc x - algebraMap Rloc (AdicCompletion 𝔪 Rloc) y) +
            algebraMap Rloc (AdicCompletion 𝔪 Rloc) y by ring]
        exact Ideal.add_mem _ hy_span (Ideal.mem_span_singleton.mpr
          ⟨algebraMap Rloc _ z, by rw [hz, map_mul, map_natCast]⟩)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp heloc_x
      exact Ideal.mem_span_singleton.mpr ⟨eloc.symm w, eloc.injective (by
        rw [map_mul, map_natCast, eloc.apply_symm_apply, hw])⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      change ((p : ℕ) : Rloc ⧸ Ideal.span {(p : Rloc)}) = 0
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : Rloc)}))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : Rloc))
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- `quotientSpanAdicCompletionEquivLocalization` sends the class of `AdicCompletion.of _ R r` to
the class of `algebraMap R _ r`. -/
@[simp, grind =] lemma quotientSpanAdicCompletionEquivLocalization_mk (R : Subring K)
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) (r : R) :
    quotientSpanAdicCompletionEquivLocalization R ρ hp
        (Ideal.Quotient.mk _ (AdicCompletion.of ρ.asIdeal R r)) =
      Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime ρ.asIdeal) r) := by
  have _ : Ring.DimensionLEOne R := dimensionLEOne_of_subring_numberField R
  have _ : ρ.asIdeal.IsMaximal := ρ.isPrime.isMaximal ρ.ne_bot
  change adicCompletionToQuotLoc R ρ hp (AdicCompletion.of ρ.asIdeal R r) = _
  dsimp only [adicCompletionToQuotLoc, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [AlgEquiv.coe_toAlgHom, AdicCompletion.localizationAtPrimeAlgEquiv_of,
    AdicCompletion.evalₐ_of, Ideal.Quotient.factor_mk]

/-- Cardinality of `AdicCompletion ρ.asIdeal R ⧸ Ideal.span {(p : _)}`: `p ^ efPrime R ρ`. -/
theorem natCard_quotient_span_adicCompletion (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    Nat.card (AdicCompletion ρ.asIdeal R ⧸
        Ideal.span {(p : AdicCompletion ρ.asIdeal R)}) =
      p ^ efPrime R ρ := by
  rw [Nat.card_congr (quotientSpanAdicCompletionEquivLocalization R ρ hp).toEquiv]
  exact natCard_quotient_span_localizationAtPrime R ρ hp

/-- `ZMod p`-dimension of `AdicCompletion ρ.asIdeal R ⧸ Ideal.span {(p : _)}` equals
`efPrime R ρ`. -/
theorem finrank_quotient_span_adicCompletion (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let I : Ideal (AdicCompletion ρ.asIdeal R) := Ideal.span {(p : AdicCompletion ρ.asIdeal R)}
    let _ := quotientZModModule I p (Ideal.subset_span rfl)
    Module.finrank (ZMod p) (AdicCompletion ρ.asIdeal R ⧸ I) = efPrime R ρ := by
  intro I _
  have hp_prime : p.Prime := hp ▸ prime_primeCharNat R ρ
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hcard := natCard_quotient_span_adicCompletion R ρ hp
  have _ : Finite (AdicCompletion ρ.asIdeal R ⧸ I) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp_prime.ne_zero)
  rw [@Module.natCard_eq_pow_finrank (ZMod p) (AdicCompletion ρ.asIdeal R ⧸ I)
    _ _ _ Module.Finite.of_finite, Nat.card_zmod] at hcard
  exact Nat.pow_right_injective hp_prime.one_lt hcard

private lemma mul_natCast_injective_adicCompletion (R : Subring K) (ρ : HeightOneSpectrum R)
    {p : ℕ} (hp : p.Prime) :
    Function.Injective
      (fun x : AdicCompletion ρ.asIdeal R ↦ (p : AdicCompletion ρ.asIdeal R) * x) := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  have hpR : (p : R) ≠ 0 := natCast_subring_ne_zero hp
  let f : R →ₗ[R] R := p • LinearMap.id
  have hf_inj : Function.Injective f := fun a b hab ↦
    mul_left_cancel₀ hpR (by simpa [f, nsmul_eq_mul] using hab)
  have hmap_eq : ∀ x : AdicCompletion ρ.asIdeal R,
      AdicCompletion.map ρ.asIdeal f x = (p : AdicCompletion ρ.asIdeal R) * x := fun x ↦ by
    have hx := DFunLike.congr_fun
      (map_nsmul (AdicCompletion.map ρ.asIdeal) p (LinearMap.id : R →ₗ[R] R)) x
    rw [AdicCompletion.map_id] at hx
    simpa [f, nsmul_eq_mul] using hx
  intro a b hab
  dsimp only at hab
  exact AdicCompletion.map_injective ρ.asIdeal hf_inj (by rw [hmap_eq a, hmap_eq b, hab])

private lemma smul_intCast_adicCompletion (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ}
    [Fact p.Prime] (hp : p = primeCharNat R ρ) (z : ℤ) (a : AdicCompletion ρ.asIdeal R) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    (z : ℤ_[p]) • a = (z : AdicCompletion ρ.asIdeal R) * a := by
  intro _
  rw [Algebra.smul_def, algebraMap_adicCompletionPadicIntAlgebra_apply,
    padicIntEquivAdicCompletion_intCast, adicCompletionIntToAdicCompletion_of]
  change algebraMap R (AdicCompletion ρ.asIdeal R) (z : R) * a = _
  rw [map_intCast]

private lemma smul_natCast_adicCompletion (R : Subring K) (ρ : HeightOneSpectrum R) {p : ℕ}
    [Fact p.Prime] (hp : p = primeCharNat R ρ) (n : ℕ) (a : AdicCompletion ρ.asIdeal R) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    (n : ℤ_[p]) • a = (n : AdicCompletion ρ.asIdeal R) * a := by
  intro _
  simpa using smul_intCast_adicCompletion R ρ hp (n : ℤ) a

private lemma isHausdorff_span_natCast_adicCompletion (R : Subring K) (ρ : HeightOneSpectrum R)
    {p : ℕ} (hp : p = primeCharNat R ρ) :
    IsHausdorff (Ideal.span {(p : R)}) (AdicCompletion ρ.asIdeal R) := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_subring_numberField R
  have _ : IsAdicComplete ρ.asIdeal (AdicCompletion ρ.asIdeal R) :=
    AdicCompletion.isAdicComplete (IsNoetherian.noetherian ρ.asIdeal)
  exact IsHausdorff.of_le ((Ideal.span_singleton_le_iff_mem _).mpr
    (hp ▸ natCast_primeCharNat_mem R ρ))

private noncomputable def natRecApproxSeq {A : Type*} [Ring A] {d : ℕ} (p : ℕ) (b : Fin d → A)
    (hstep : ∀ r : A, ∃ (c : Fin d → ℤ) (r' : A), r - ∑ i, (c i : A) * b i = (p : A) * r')
    (x : A) : ℕ → (Fin d → ℤ) × A :=
  Nat.rec (0, x) fun n st ↦
    let h := hstep st.2
    (fun i ↦ st.1 i + (p : ℤ) ^ n * Classical.choose h i,
      Classical.choose (Classical.choose_spec h))

private lemma exists_basis_adicCompletion_over_padicInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} [hpFact : Fact p.Prime] (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    ∃ b : Fin (efPrime R ρ) → AdicCompletion ρ.asIdeal R,
      LinearIndependent ℤ_[p] b ∧ ⊤ ≤ Submodule.span ℤ_[p] (Set.range b) := by
  intro _
  let A := AdicCompletion ρ.asIdeal R
  let I : Ideal A := Ideal.span {(p : A)}
  let _ := quotientZModModule I p (Ideal.subset_span rfl)
  have hcard := natCard_quotient_span_adicCompletion R ρ hp
  have _ : Finite (A ⧸ I) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hpFact.out.ne_zero)
  have _ : Module.Finite (ZMod p) (A ⧸ I) := Module.Finite.of_finite
  let e_bas : Module.Basis (Fin (efPrime R ρ)) (ZMod p) (A ⧸ I) :=
    Module.finBasisOfFinrankEq (ZMod p) (A ⧸ I) (finrank_quotient_span_adicCompletion R ρ hp)
  choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (e_bas i)
  have hmod_step : ∀ r : A, ∃ (c : Fin (efPrime R ρ) → ℤ) (r' : A),
      r - ∑ i, (c i : A) * b i = (p : A) * r' := fun r ↦ by
    let g := e_bas.repr (Ideal.Quotient.mk I r)
    let c : Fin (efPrime R ρ) → ℤ := fun i ↦ (ZMod.val (g i) : ℤ)
    have hmk : Ideal.Quotient.mk I (∑ i, (c i : A) * b i) = Ideal.Quotient.mk I r := by
      rw [← e_bas.sum_repr (Ideal.Quotient.mk I r), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_intCast, hb i]
      simp only [c, Int.cast_natCast]
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk.symm)
    exact ⟨c, r', hr'⟩
  have hspan : ⊤ ≤ Submodule.span ℤ_[p] (Set.range b) := by
    intro x _
    let seq := natRecApproxSeq p b hmod_step x
    have hseq_eq : ∀ n : ℕ, x - ∑ i, ((seq n).1 i : A) * b i = (p : A) ^ n * (seq n).2 := by
      intro n
      induction n with
      | zero => simp [seq, natRecApproxSeq]
      | succ n ih =>
        let st := seq n; let h := hmod_step st.2; let c := Classical.choose h
        let r' := Classical.choose (Classical.choose_spec h)
        have hcr : st.2 - ∑ i, (c i : A) * b i = (p : A) * r' :=
          Classical.choose_spec (Classical.choose_spec h)
        change x - ∑ i, ((st.1 i + (p : ℤ) ^ n * c i : ℤ) : A) * b i = (p : A) ^ (n + 1) * r'
        calc x - ∑ i, ((st.1 i + (p : ℤ) ^ n * c i : ℤ) : A) * b i
            = (x - ∑ i, (st.1 i : A) * b i) - (p : A) ^ n * ∑ i, (c i : A) * b i := by
              simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, add_mul,
                Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; ring
          _ = (p : A) ^ n * (st.2 - ∑ i, (c i : A) * b i) := by rw [ih]; ring
          _ = (p : A) ^ (n + 1) * r' := by rw [hcr, pow_succ]; ring
    have hdvd : ∀ i n, (p : ℤ) ^ n ∣ (seq (n + 1)).1 i - (seq n).1 i := fun i n ↦
      ⟨Classical.choose (hmod_step (seq n).2) i, add_sub_cancel_left ((seq n).1 i) _⟩
    let a : Fin (efPrime R ρ) → ℤ_[p] := fun i ↦ PadicInt.ofIntSeq (fun n ↦ (seq n).1 i)
      (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ (seq n).1 i) p (hdvd i))
    have ha_diff : ∀ i n, ∃ u : ℤ_[p], a i - ((seq n).1 i : ℤ_[p]) = (p : ℤ_[p]) ^ n * u :=
      fun i n ↦ Ideal.mem_span_singleton.mp (by
        rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub,
          PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd i) n, map_intCast, sub_self])
    have _ : IsHausdorff (Ideal.span {(p : R)}) A := isHausdorff_span_natCast_adicCompletion R ρ hp
    have hx_eq : x = ∑ i, a i • b i := by
      refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})).mpr fun n ↦ ?_
      choose u hu using fun i ↦ ha_diff i n
      have hsum : ∑ i, a i • b i =
          ∑ i, ((seq n).1 i : A) * b i + (p : A) ^ n * ∑ i, u i • b i := by
        calc ∑ i, a i • b i
            = ∑ i, (((seq n).1 i : ℤ_[p]) + (p : ℤ_[p]) ^ n * u i) • b i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← hu i, add_sub_cancel]
          _ = ∑ i, (((seq n).1 i : A) * b i + (p : A) ^ n * (u i • b i)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [add_smul, mul_smul, smul_intCast_adicCompletion,
                  show (p : ℤ_[p]) ^ n = ((p ^ n : ℕ) : ℤ_[p]) from (Nat.cast_pow p n).symm,
                  smul_natCast_adicCompletion, Nat.cast_pow]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hdiff : x - ∑ i, a i • b i = (p : A) ^ n * ((seq n).2 - ∑ i, u i • b i) := by
        rw [hsum, ← sub_sub, hseq_eq n, ← mul_sub]
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨(seq n).2 - ∑ i, u i • b i, trivial, by
        rw [hdiff, show (p : R) ^ n = ((p ^ n : ℕ) : R) from (Nat.cast_pow p n).symm,
          Nat.cast_smul_eq_nsmul R, nsmul_eq_mul, Nat.cast_pow]⟩
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent ℤ_[p] b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hpow_ne : ∃ n : ℕ, ∃ i : Fin (efPrime R ρ), PadicInt.toZModPow n (c i) ≠ 0 := by
      by_contra! hall
      exact hi₀ (PadicInt.ext_of_toZModPow.mp fun n ↦ by rw [hall n i₀, map_zero])
    classical
    let n := Nat.find hpow_ne
    have hn_spec : ∃ i, PadicInt.toZModPow n (c i) ≠ 0 := Nat.find_spec hpow_ne
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨i, hi⟩ := hn_spec
      have _ : Subsingleton (ZMod (p ^ n)) := by rw [h0, pow_zero]; infer_instance
      exact hi (Subsingleton.elim _ _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hm_zero : ∀ i, PadicInt.toZModPow m (c i) = 0 := fun i ↦ by
      by_contra hnz
      exact Nat.find_min hpow_ne (lt_of_lt_of_eq (Nat.lt_succ_self m) hm.symm) ⟨i, hnz⟩
    choose c' hc' using fun i ↦ Ideal.mem_span_singleton.mp
      (by rw [← PadicInt.ker_toZModPow m]; exact hm_zero i : c i ∈ Ideal.span {(p : ℤ_[p]) ^ m})
    have hsum_pow : (p : A) ^ m * ∑ i, c' i • b i = 0 := by
      calc (p : A) ^ m * ∑ i, c' i • b i
          = ∑ i, ((p : ℤ_[p]) ^ m) • (c' i • b i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [show (p : ℤ_[p]) ^ m = ((p ^ m : ℕ) : ℤ_[p]) from (Nat.cast_pow p m).symm,
                smul_natCast_adicCompletion, Nat.cast_pow]
        _ = ∑ i, c i • b i := Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul, ← hc' i]
        _ = 0 := hc
    have hcancel : ∀ (k : ℕ) (y : A), (p : A) ^ k * y = 0 → y = 0 := fun k y hy ↦ by
      induction k with
      | zero => simpa using hy
      | succ k ih => exact ih (mul_natCast_injective_adicCompletion R ρ hpFact.out
          (by simpa [pow_succ', mul_assoc] using hy))
    have hsum_zero : ∑ i, c' i • b i = 0 := hcancel m _ hsum_pow
    have hmod_zero : ∀ i, (p : ℤ_[p]) ∣ c' i := fun i ↦ by
      have happr : ∀ j, ∃ w : ℤ_[p], c' j = ((c' j).appr 1 : ℤ_[p]) + (p : ℤ_[p]) * w :=
        fun j ↦ by
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (c' j))
          rw [pow_one, sub_eq_iff_eq_add] at hw
          exact ⟨w, hw.trans (add_comm _ _)⟩
      choose w hw using happr
      have hmk_sum : ∑ j, (((c' j).appr 1 : ℕ) : ZMod p) • e_bas j = 0 := by
        have hmk0 := congrArg (Ideal.Quotient.mk I) hsum_zero
        rw [map_zero, map_sum] at hmk0
        rw [← hmk0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsm : c' j • b j = ((c' j).appr 1 : A) * b j + (p : A) * (w j • b j) := by
          conv_lhs => rw [hw j, add_smul, mul_smul]
          rw [smul_natCast_adicCompletion, smul_natCast_adicCompletion]
        rw [hsm, map_add, map_mul, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : A)),
          zero_mul, add_zero, hb j, map_natCast, Nat.cast_smul_eq_nsmul (ZMod p), nsmul_eq_mul]
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ p).mp
        ((Fintype.linearIndependent_iff.mp e_bas.linearIndependent) _ hmk_sum i)
      exact ⟨k + w i, by rw [hw i, hk, Nat.cast_mul, mul_add, add_comm]⟩
    obtain ⟨i_bad, hi_bad⟩ := hn_spec
    obtain ⟨d', hd'⟩ := hmod_zero i_bad
    exact hi_bad (show PadicInt.toZModPow n (c i_bad) = 0 from by
      change c i_bad ∈ RingHom.ker (PadicInt.toZModPow n)
      rw [PadicInt.ker_toZModPow n, Ideal.mem_span_singleton]
      exact ⟨d', by rw [hm, hc' i_bad, hd', pow_succ]; ring⟩)
  exact ⟨b, hli, hspan⟩

private noncomputable def basisAdicCompletionOverPadicInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime] (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    Module.Basis (Fin (efPrime R ρ)) ℤ_[p] (AdicCompletion ρ.asIdeal R) := by
  intro _
  have h := exists_basis_adicCompletion_over_padicInt R ρ hp
  exact Module.Basis.mk (Classical.choose_spec h).1 (Classical.choose_spec h).2

/-- `AdicCompletion ρ.asIdeal R` is finitely generated over `ℤ_[p]`. -/
theorem finite_adicCompletion_over_padicInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime] (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    Module.Finite ℤ_[p] (AdicCompletion ρ.asIdeal R) := by
  intro _; exact Module.Finite.of_basis (basisAdicCompletionOverPadicInt R ρ hp)

/-- `AdicCompletion ρ.asIdeal R` is free over `ℤ_[p]`. -/
theorem free_adicCompletion_over_padicInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime] (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    Module.Free ℤ_[p] (AdicCompletion ρ.asIdeal R) := by
  intro _; exact Module.Free.of_basis (basisAdicCompletionOverPadicInt R ρ hp)

/-- The `ℤ_[p]`-rank of `AdicCompletion ρ.asIdeal R` equals `efPrime R ρ`. -/
theorem finrank_adicCompletion_over_padicInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} [Fact p.Prime] (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionPadicIntAlgebra R ρ hp
    Module.finrank ℤ_[p] (AdicCompletion ρ.asIdeal R) = efPrime R ρ := by
  intro _
  rw [Module.finrank_eq_card_basis (basisAdicCompletionOverPadicInt R ρ hp), Fintype.card_fin]

private noncomputable def basisAdicCompletionOverAdicCompletionInt (R : Subring K)
    [IsFractionRing R K] (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionIntAlgebra R ρ hp
    Module.Basis (Fin (efPrime R ρ)) (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ)
      (AdicCompletion ρ.asIdeal R) := by
  intro _
  have _ : Fact p.Prime := ⟨hp ▸ prime_primeCharNat R ρ⟩
  let _ := adicCompletionPadicIntAlgebra R ρ hp
  let B := basisAdicCompletionOverPadicInt R ρ hp
  let e := padicIntEquivAdicCompletion p
  have hsmul : ∀ (y : ℤ_[p]) (a : AdicCompletion ρ.asIdeal R), e y • a = y • a := fun y a ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_adicCompletionIntAlgebra_apply,
      algebraMap_adicCompletionPadicIntAlgebra_apply]
  refine Module.Basis.mk (v := B) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j, (e.symm (c j)) • B j = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by rw [← hsmul, e.apply_symm_apply]).symm.trans hc
    exact e.symm.injective (by
      simpa using (Fintype.linearIndependent_iff.mp B.linearIndependent)
        (fun j ↦ e.symm (c j)) hc' i)
  · intro x _
    rw [(B.sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ ↦ (hsmul _ _).symm)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `AdicCompletion ρ.asIdeal R` is finitely generated over `AdicCompletion (span {p}) ℤ`. -/
theorem finite_adicCompletion_over_adicCompletionInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionIntAlgebra R ρ hp
    Module.Finite (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R) := by
  intro _; exact Module.Finite.of_basis (basisAdicCompletionOverAdicCompletionInt R ρ hp)

/-- `AdicCompletion ρ.asIdeal R` is free over `AdicCompletion (span {p}) ℤ`. -/
theorem free_adicCompletion_over_adicCompletionInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionIntAlgebra R ρ hp
    Module.Free (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R) := by
  intro _; exact Module.Free.of_basis (basisAdicCompletionOverAdicCompletionInt R ρ hp)

/-- The `AdicCompletion (span {p}) ℤ`-rank of `AdicCompletion ρ.asIdeal R` equals `efPrime R ρ`.
-/
theorem finrank_adicCompletion_over_adicCompletionInt (R : Subring K) [IsFractionRing R K]
    (ρ : HeightOneSpectrum R) {p : ℕ} (hp : p = primeCharNat R ρ) :
    let _ := adicCompletionIntAlgebra R ρ hp
    Module.finrank (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) (AdicCompletion ρ.asIdeal R) =
      efPrime R ρ := by
  intro _
  have _ : Fact p.Prime := ⟨hp ▸ prime_primeCharNat R ρ⟩
  have _ : Nontrivial (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) :=
    (padicIntEquivAdicCompletion p).symm.toEquiv.nontrivial
  rw [Module.finrank_eq_card_basis (basisAdicCompletionOverAdicCompletionInt R ρ hp),
    Fintype.card_fin]

end CompletionRankAndDimension

end Papers.arxiv_2606_10521
