module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# `m`-Full Ideals, Factorization Bijections, Class-Restricted Bounds, and Euler Products

For a commutative ring `R` and `m : ℕ`, an ideal `I : Ideal R` is `m`-full (`Ideal.IsMFull m I`) if
`I ≤ 𝔭 ^ m` for every prime ideal `𝔭` containing `I`. Over the ring of integers `𝓞 K` of a number
field `K`, we formalize under standard Lean axioms the valuation `NumberField.idealPrimeExp`, the
ideal families `NumberField.mFullIdeals`, `NumberField.mPowerIdeals`, and
`NumberField.mResidueIdeals`, their unique-factorization bijections, class-restricted counting
estimates, and the convergent Euler product of `∑' I : mResidueIdeals K m, N(I)^{-1/m}`.

## Main declarations

- `Ideal.IsMFull`, `Ideal.isMFull_iff`, `Ideal.IsMFull.mono`, `Ideal.IsMFull.mul`,
  `Ideal.IsMFull.pow`, `Ideal.isMFull_pow_self`.
- `NumberField.idealPrimeExp`, `NumberField.pow_dvd_iff_le_idealPrimeExp`,
  `NumberField.le_pow_iff_le_idealPrimeExp`, `NumberField.forall_idealPrimeExp_eq_iff`.
- `NumberField.mFullIdeals`, `NumberField.mPowerIdeals`, `NumberField.mResidueIdeals`,
  `NumberField.mem_mFullIdeals_iff_idealPrimeExp`, `NumberField.mResidueIdeals_one`,
  `NumberField.mem_mResidueIdeals_iff_forall_isPrime`,
  `NumberField.not_forall_isPrime_bot_le_pow_and_not_le_pow`.
- `NumberField.mPowerIdealsEquiv`, `NumberField.mFullIdealsEquiv`,
  `NumberField.existsUnique_mul_mem_mResidue_and_mPower`.
- `NumberField.classGroupTorsion`, `NumberField.classGroupPowRange`, `NumberField.idealClassInd`,
  `NumberField.natCard_pow_fiber_of_mem`, `NumberField.natCard_classGroupTorsion_mul_powRange`.
- `NumberField.isBigO_card_idealsLE_class_sub`,
  `NumberField.isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem`,
  `NumberField.sum_idealsLE_mPowerIdeals_eq_zero_of_notMem`,
  `NumberField.isBigO_sum_idealsLE_mPowerIdeals_sub_indicator`,
  `NumberField.exists_not_isBigO_sum_idealsLE_mPowerIdeals_sub_sqrtNegFive`,
  `NumberField.exists_sum_idealsLE_mResidueIdeals_le`,
  `NumberField.isBigO_card_mResidueIdeals_le`, `NumberField.isBigO_sum_idealsLE_mResidueIdeals`.
- `NumberField.summable_mResidueIdeals_rpow_neg_inv`, `NumberField.mResidueEulerProductData`,
  `NumberField.hasProd_mResidueEulerFactor`, `NumberField.multipliable_mResidueEulerFactor`,
  `NumberField.tsum_mResidueIdeals_eq_tprod`.

## Source correspondence

Formalizes Section 1 and Section 3 of Michiel Horikx and Marta Pieropan, *On `m`-fullness in number
fields*, `arXiv:2610.12543v1`:
- Section 1 and Section 3 (`\mathcal{F}_m`, `\mathcal{I}_m`, `\mathcal{R}_m`,
  `\eqref{eq:bij_power}`, `\eqref{eq:bij_full}`, `\eqref{eq:number_full}`): `Ideal.IsMFull`,
  `NumberField.idealPrimeExp`, `NumberField.mFullIdeals`, `NumberField.mPowerIdeals`,
  `NumberField.mResidueIdeals`, `NumberField.mPowerIdealsEquiv`, `NumberField.mFullIdealsEquiv`,
  `NumberField.idealClassInd`.
- `\label{prop:bounds}` and `\eqref{eq:ideals of bounded norm}`:
  `NumberField.isBigO_card_idealsLE_class_sub`,
  `NumberField.isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem`,
  `NumberField.sum_idealsLE_mPowerIdeals_eq_zero_of_notMem`,
  `NumberField.isBigO_sum_idealsLE_mPowerIdeals_sub_indicator`,
  `NumberField.isBigO_sum_idealsLE_mResidueIdeals`.
- `\label{thm}` and `\label{cor}`: `NumberField.summable_mResidueIdeals_rpow_neg_inv`,
  `NumberField.hasProd_mResidueEulerFactor`, `NumberField.tsum_mResidueIdeals_eq_tprod`.

Note on Proposition 5 (`arXiv:2610.12543v1`, `\label{prop:bounds}`): every `m`-th power ideal has
class in `m\mathrm{Cl}(K)`, so for `c ∉ m\mathrm{Cl}(K)` the sum vanishes identically
(`sum_idealsLE_mPowerIdeals_eq_zero_of_notMem`), whereas the unguarded main term has positive
coefficient. We prove the sharp formula under `c ∈ m\mathrm{Cl}(K)`
(`isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem`), the all-class indicator version
(`isBigO_sum_idealsLE_mPowerIdeals_sub_indicator`), and a counterexample on `K = ℚ(√-5)` at
`m = 2` (`exists_not_isBigO_sum_idealsLE_mPowerIdeals_sub_sqrtNegFive`).
-/

public section

attribute [local instance] Classical.propDecidable

open Asymptotics Filter IsDedekindDomain Module NumberField
open scoped ComplexOrder nonZeroDivisors NumberField Topology

namespace Papers.arxiv_2610_12543

/-! ### 1. `m`-Full Ideals over Commutative Rings -/

namespace Ideal
section CommRing
variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is `m`-full if `I ≤ 𝔭 ^ m` for every prime ideal `𝔭`
containing `I`. -/
def IsMFull (m : ℕ) (I : Ideal R) : Prop := ∀ 𝔭 : Ideal R, 𝔭.IsPrime → I ≤ 𝔭 → I ≤ 𝔭 ^ m

theorem isMFull_def (m : ℕ) (I : Ideal R) :
    IsMFull m I = (∀ 𝔭 : Ideal R, 𝔭.IsPrime → I ≤ 𝔭 → I ≤ 𝔭 ^ m) := by rw [IsMFull]
@[grind =] theorem isMFull_iff {m : ℕ} {I : Ideal R} :
    IsMFull m I ↔ ∀ 𝔭 : Ideal R, 𝔭.IsPrime → I ≤ 𝔭 → I ≤ 𝔭 ^ m := by rw [IsMFull]
@[simp] theorem isMFull_bot (m : ℕ) : IsMFull m (⊥ : Ideal R) := by
  rw [isMFull_iff]; exact fun _ _ _ ↦ bot_le
@[simp] theorem isMFull_top (m : ℕ) : IsMFull m (⊤ : Ideal R) := by
  rw [isMFull_iff]; exact fun _ h𝔭 hle ↦ absurd (top_unique hle) h𝔭.ne_top
@[simp] theorem isMFull_zero_left (I : Ideal R) : IsMFull 0 I := by
  rw [isMFull_iff]; intro 𝔭 _ _; rw [pow_zero, Ideal.one_eq_top]; exact le_top
@[simp] theorem isMFull_one_left (I : Ideal R) : IsMFull 1 I := by
  rw [isMFull_iff]; intro 𝔭 _ hle; rwa [pow_one]

/-- Every `m₂`-full ideal is `m₁`-full whenever `m₁ ≤ m₂`. -/
theorem IsMFull.mono {m₁ m₂ : ℕ} {I : Ideal R} (hm : m₁ ≤ m₂) (hI : IsMFull m₂ I) :
    IsMFull m₁ I := by
  rw [isMFull_iff] at hI ⊢; exact fun 𝔭 h𝔭 hle ↦ (hI 𝔭 h𝔭 hle).trans (Ideal.pow_le_pow_right hm)

/-- The product of two `m`-full ideals is `m`-full. -/
theorem IsMFull.mul {m : ℕ} {I J : Ideal R} (hI : IsMFull m I) (hJ : IsMFull m J) :
    IsMFull m (I * J) := by
  rw [isMFull_iff] at hI hJ ⊢; intro 𝔭 h𝔭 hle
  exact (h𝔭.mul_le.mp hle).elim (fun h ↦ Ideal.mul_le_left.trans (hI 𝔭 h𝔭 h))
    (fun h ↦ Ideal.mul_le_right.trans (hJ 𝔭 h𝔭 h))

/-- Any natural power of an `m`-full ideal is `m`-full. -/
theorem IsMFull.pow {m : ℕ} {I : Ideal R} (hI : IsMFull m I) (k : ℕ) : IsMFull m (I ^ k) := by
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact isMFull_top m
  | succ k ih => rw [pow_succ]; exact ih.mul hI

/-- Every `m`-th power ideal `I ^ m` is `m`-full. -/
theorem isMFull_pow_self (m : ℕ) (I : Ideal R) : IsMFull m (I ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact isMFull_zero_left _
  · rw [isMFull_iff]; exact fun 𝔭 h𝔭 hle ↦ pow_le_pow_left' (h𝔭.le_of_pow_le hle) m

end CommRing
end Ideal

/-! ### 2. Prime Valuations and Ideal Families in Number Fields -/

section PrimeValuation
variable {K : Type*} [Field K] [NumberField K]

/-- The multiplicity `v_𝔭(I)` of a height-one prime `𝔭` in the prime-ideal factorization of a
nonzero integral ideal `I` of `𝓞 K`. -/
noncomputable def idealPrimeExp (I : (Ideal (𝓞 K))⁰) (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Associates.mk 𝔭.asIdeal).count (Associates.mk (I : Ideal (𝓞 K))).factors

theorem idealPrimeExp_def (I : (Ideal (𝓞 K))⁰) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp I 𝔭 = (Associates.mk 𝔭.asIdeal).count (Associates.mk (I : Ideal (𝓞 K))).factors :=
  by rw [idealPrimeExp]

/-- A power `𝔭 ^ k` divides a nonzero ideal `I` if and only if `k ≤ idealPrimeExp I 𝔭`. -/
theorem pow_dvd_iff_le_idealPrimeExp {I : (Ideal (𝓞 K))⁰} {𝔭 : HeightOneSpectrum (𝓞 K)} {k : ℕ} :
    𝔭.asIdeal ^ k ∣ (I : Ideal (𝓞 K)) ↔ k ≤ idealPrimeExp I 𝔭 := by
  have hmk : Associates.mk (I : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa using nonZeroDivisors.coe_ne_zero I)
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
    Associates.prime_pow_dvd_iff_le hmk 𝔭.associates_irreducible, idealPrimeExp_def]

/-- A nonzero ideal `I` is contained in `𝔭 ^ k` if and only if `k ≤ idealPrimeExp I 𝔭`. -/
theorem le_pow_iff_le_idealPrimeExp {I : (Ideal (𝓞 K))⁰} {𝔭 : HeightOneSpectrum (𝓞 K)} {k : ℕ} :
    (I : Ideal (𝓞 K)) ≤ 𝔭.asIdeal ^ k ↔ k ≤ idealPrimeExp I 𝔭 := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_idealPrimeExp]

private theorem dvd_iff_idealPrimeExp_ne_zero {I : (Ideal (𝓞 K))⁰} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭.asIdeal ∣ (I : Ideal (𝓞 K)) ↔ idealPrimeExp I 𝔭 ≠ 0 := by
  rw [← pow_one 𝔭.asIdeal, pow_dvd_iff_le_idealPrimeExp, Nat.one_le_iff_ne_zero]

@[simp] theorem idealPrimeExp_one (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp (1 : (Ideal (𝓞 K))⁰) 𝔭 = 0 := by
  by_contra hne
  exact 𝔭.prime.not_isUnit (isUnit_of_dvd_one (dvd_iff_idealPrimeExp_ne_zero.mpr hne))

@[simp] theorem idealPrimeExp_mul (I J : (Ideal (𝓞 K))⁰) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp (I * J) 𝔭 = idealPrimeExp I 𝔭 + idealPrimeExp J 𝔭 := by
  have hI : Associates.mk (I : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa using nonZeroDivisors.coe_ne_zero I)
  have hJ : Associates.mk (J : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa using nonZeroDivisors.coe_ne_zero J)
  rw [idealPrimeExp_def, idealPrimeExp_def, idealPrimeExp_def, Submonoid.coe_mul,
    ← Associates.mk_mul_mk, Associates.count_mul hI hJ 𝔭.associates_irreducible]

@[simp] theorem idealPrimeExp_pow (I : (Ideal (𝓞 K))⁰) (k : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp (I ^ k) 𝔭 = k * idealPrimeExp I 𝔭 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, idealPrimeExp_mul, ih, Nat.succ_mul, add_comm]

@[simp] theorem idealPrimeExp_prod {ι : Type*} (s : Finset ι) (f : ι → (Ideal (𝓞 K))⁰)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp (∏ i ∈ s, f i) 𝔭 = ∑ i ∈ s, idealPrimeExp (f i) 𝔭 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, idealPrimeExp_mul, ih, Finset.sum_insert hi]

@[simp] theorem idealPrimeExp_primeIdealPow_self (𝔭 : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    idealPrimeExp (𝔭.primeIdealPow e) 𝔭 = e := by
  rw [show 𝔭.primeIdealPow e = (𝔭.primeIdealPow 1) ^ e from Subtype.ext (by simp),
    idealPrimeExp_pow]
  suffices h1 : idealPrimeExp (𝔭.primeIdealPow 1) 𝔭 = 1 by rw [h1, mul_one]
  have hle1 : 1 ≤ idealPrimeExp (𝔭.primeIdealPow 1) 𝔭 := pow_dvd_iff_le_idealPrimeExp.mp (by simp)
  have hnot2 : ¬ 2 ≤ idealPrimeExp (𝔭.primeIdealPow 1) 𝔭 := by
    rw [← pow_dvd_iff_le_idealPrimeExp]; intro hdvd; have hnorm := map_dvd Ideal.absNorm hdvd
    rw [HeightOneSpectrum.coe_primeIdealPow, pow_one, map_pow] at hnorm
    have hgt := HeightOneSpectrum.one_lt_absNorm 𝔭; nlinarith [Nat.le_of_dvd (by omega) hnorm]
  omega

theorem idealPrimeExp_primeIdealPow_of_ne {𝔭 𝔮 : HeightOneSpectrum (𝓞 K)} (hne : 𝔭 ≠ 𝔮) (e : ℕ) :
    idealPrimeExp (𝔭.primeIdealPow e) 𝔮 = 0 := by
  rw [show 𝔭.primeIdealPow e = (𝔭.primeIdealPow 1) ^ e from Subtype.ext (by simp),
    idealPrimeExp_pow]
  suffices h0 : idealPrimeExp (𝔭.primeIdealPow 1) 𝔮 = 0 by rw [h0, mul_zero]
  by_contra h0
  have hdvd : 𝔮.asIdeal ∣ 𝔭.asIdeal := by simpa using dvd_iff_idealPrimeExp_ne_zero.mpr h0
  exact hne (HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top
    (Ideal.dvd_iff_le.mp hdvd)))

private theorem idealPrimeExp_prod_primeIdealPow (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → ℕ) (𝔮 : HeightOneSpectrum (𝓞 K)) :
    idealPrimeExp (∏ 𝔭 ∈ S, 𝔭.primeIdealPow (f 𝔭)) 𝔮 = if 𝔮 ∈ S then f 𝔮 else 0 := by
  rw [idealPrimeExp_prod]; by_cases h𝔮 : 𝔮 ∈ S
  · rw [ite_eq_left h𝔮, Finset.sum_eq_single 𝔮
      (fun 𝔭 _ hne ↦ idealPrimeExp_primeIdealPow_of_ne hne _)
      (fun hnot ↦ absurd h𝔮 hnot), idealPrimeExp_primeIdealPow_self]
  · rw [ite_eq_right h𝔮]; exact Finset.sum_eq_zero fun 𝔭 h𝔭 ↦
      idealPrimeExp_primeIdealPow_of_ne (by rintro rfl; exact h𝔮 h𝔭) _

private noncomputable def primeFactorFinset (I : (Ideal (𝓞 K))⁰) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (by simpa using nonZeroDivisors.coe_ne_zero I)).toFinset

private theorem mem_primeFactorFinset_iff {I : (Ideal (𝓞 K))⁰} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primeFactorFinset I ↔ idealPrimeExp I 𝔭 ≠ 0 := by
  rw [primeFactorFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, dvd_iff_idealPrimeExp_ne_zero]

/-- Two nonzero integral ideals of `𝓞 K` are equal if and only if they have the same prime
exponent at every height-one prime. -/
theorem forall_idealPrimeExp_eq_iff {I J : (Ideal (𝓞 K))⁰} :
    (∀ 𝔭 : HeightOneSpectrum (𝓞 K), idealPrimeExp I 𝔭 = idealPrimeExp J 𝔭) ↔ I = J := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h 𝔭 ↦ h ▸ rfl⟩
  have hI : (I : Ideal (𝓞 K)) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero I
  have hJ : (J : Ideal (𝓞 K)) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero J
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI,
    ← Ideal.finprod_heightOneSpectrum_factorization hJ]
  refine finprod_congr fun 𝔭 ↦ ?_
  simp only [HeightOneSpectrum.maxPowDividing, ← idealPrimeExp_def, h 𝔭]

end PrimeValuation

section IdealSets
variable (K : Type*) [Field K]

/-- The set `\mathcal{F}_m` of nonzero `m`-full integral ideals of `𝓞 K`. -/
def mFullIdeals (m : ℕ) : Set (Ideal (𝓞 K))⁰ :=
  {I : (Ideal (𝓞 K))⁰ | Ideal.IsMFull m (I : Ideal (𝓞 K))}

theorem mFullIdeals_def (m : ℕ) :
    mFullIdeals K m = {I : (Ideal (𝓞 K))⁰ | Ideal.IsMFull m (I : Ideal (𝓞 K))} := by
  rw [mFullIdeals]

variable {K} in
@[simp, grind =] theorem mem_mFullIdeals_iff {m : ℕ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ mFullIdeals K m ↔ Ideal.IsMFull m (I : Ideal (𝓞 K)) := by simp [mFullIdeals]

variable [NumberField K]

/-- The set `\mathcal{I}_m` of nonzero integral ideals of `𝓞 K` whose prime exponents are all
divisible by `m`. -/
def mPowerIdeals (m : ℕ) : Set (Ideal (𝓞 K))⁰ :=
  {I | ∀ 𝔭 : HeightOneSpectrum (𝓞 K), m ∣ idealPrimeExp I 𝔭}
theorem mPowerIdeals_def (m : ℕ) :
    mPowerIdeals K m = {I | ∀ 𝔭 : HeightOneSpectrum (𝓞 K), m ∣ idealPrimeExp I 𝔭} := by
  rw [mPowerIdeals]

/-- The set `\mathcal{R}_m` of nonzero `m`-residue integral ideals of `𝓞 K`: at each height-one
prime `𝔭`, `v_𝔭(I)` is either `0` or lies in `[m + 1, 2 * m - 1]`. -/
def mResidueIdeals (m : ℕ) : Set (Ideal (𝓞 K))⁰ :=
  {I | ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
    idealPrimeExp I 𝔭 = 0 ∨ (m + 1 ≤ idealPrimeExp I 𝔭 ∧ idealPrimeExp I 𝔭 ≤ 2 * m - 1)}
theorem mResidueIdeals_def (m : ℕ) :
    mResidueIdeals K m = {I | ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      idealPrimeExp I 𝔭 = 0 ∨ (m + 1 ≤ idealPrimeExp I 𝔭 ∧ idealPrimeExp I 𝔭 ≤ 2 * m - 1)} := by
  rw [mResidueIdeals]

variable {K}

@[simp, grind =] theorem mem_mPowerIdeals_iff {m : ℕ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ mPowerIdeals K m ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 K), m ∣ idealPrimeExp I 𝔭 := by
  simp [mPowerIdeals]
@[simp, grind =] theorem mem_mResidueIdeals_iff {m : ℕ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ mResidueIdeals K m ↔ ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      idealPrimeExp I 𝔭 = 0 ∨ (m + 1 ≤ idealPrimeExp I 𝔭 ∧ idealPrimeExp I 𝔭 ≤ 2 * m - 1) := by
  simp [mResidueIdeals]
theorem one_mem_mResidueIdeals (m : ℕ) : (1 : (Ideal (𝓞 K))⁰) ∈ mResidueIdeals K m := by
  rw [mem_mResidueIdeals_iff]; exact fun 𝔭 ↦ Or.inl (idealPrimeExp_one 𝔭)

/-- A nonzero integral ideal belongs to `mFullIdeals K m` if and only if at every height-one prime
`𝔭` its valuation is either `0` or at least `m`. -/
theorem mem_mFullIdeals_iff_idealPrimeExp {m : ℕ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ mFullIdeals K m ↔
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), idealPrimeExp I 𝔭 = 0 ∨ m ≤ idealPrimeExp I 𝔭 := by
  rw [mem_mFullIdeals_iff, Ideal.isMFull_iff]; refine ⟨fun h 𝔭 ↦ ?_, fun h 𝔭 h𝔭 hle ↦ ?_⟩
  · rcases eq_or_ne (idealPrimeExp I 𝔭) 0 with h0 | hne
    · exact Or.inl h0
    · refine Or.inr (le_pow_iff_le_idealPrimeExp.mp (h 𝔭.asIdeal 𝔭.isPrime ?_))
      rw [← pow_one 𝔭.asIdeal, le_pow_iff_le_idealPrimeExp]; omega
  · have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (le_bot_iff.mp (h0 ▸ hle))
    let Q : HeightOneSpectrum (𝓞 K) := ⟨𝔭, h𝔭, h𝔭0⟩
    have h1 : 1 ≤ idealPrimeExp I Q := by rwa [← le_pow_iff_le_idealPrimeExp, pow_one]
    exact (h Q).elim (by omega) (le_pow_iff_le_idealPrimeExp (𝔭 := Q)).mpr

variable (K) in
/-- At `m = 1`, the interval `[m + 1, 2 * m - 1]` is empty, so `mResidueIdeals K 1` consists solely
of the unit ideal. -/
@[simp] theorem mResidueIdeals_one : mResidueIdeals K 1 = {1} := by
  ext I; rw [mem_mResidueIdeals_iff, Set.mem_singleton_iff, ← forall_idealPrimeExp_eq_iff]
  exact forall_congr' fun 𝔭 ↦ by rw [idealPrimeExp_one]; omega

/-- For `1 ≤ m`, a nonzero ideal `I` lies in `mResidueIdeals K m` if and only if for every prime
ideal `𝔭` containing `I`, `I ≤ 𝔭 ^ (m + 1)` and `¬ I ≤ 𝔭 ^ (2 * m)`. -/
theorem mem_mResidueIdeals_iff_forall_isPrime {m : ℕ} (hm : 1 ≤ m) {I : (Ideal (𝓞 K))⁰} :
    I ∈ mResidueIdeals K m ↔ ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (I : Ideal (𝓞 K)) ≤ 𝔭 →
      (I : Ideal (𝓞 K)) ≤ 𝔭 ^ (m + 1) ∧ ¬ (I : Ideal (𝓞 K)) ≤ 𝔭 ^ (2 * m) := by
  rw [mem_mResidueIdeals_iff]; refine ⟨fun h 𝔭 h𝔭 hle ↦ ?_, fun h Q ↦ ?_⟩
  · have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (le_bot_iff.mp (h0 ▸ hle))
    let Q : HeightOneSpectrum (𝓞 K) := ⟨𝔭, h𝔭, h𝔭0⟩
    have h1 : 1 ≤ idealPrimeExp I Q := by rwa [← le_pow_iff_le_idealPrimeExp, pow_one]
    rcases h Q with h0 | ⟨hlow, hhigh⟩
    · omega
    · exact ⟨(le_pow_iff_le_idealPrimeExp (𝔭 := Q)).mpr hlow,
        by rw [le_pow_iff_le_idealPrimeExp (𝔭 := Q)]; omega⟩
  · rcases eq_or_ne (idealPrimeExp I Q) 0 with h0 | hne
    · exact Or.inl h0
    · have hle : (I : Ideal (𝓞 K)) ≤ Q.asIdeal := by
        rw [← pow_one Q.asIdeal, le_pow_iff_le_idealPrimeExp]; omega
      obtain ⟨h1, h2⟩ := h Q.asIdeal Q.isPrime hle
      rw [le_pow_iff_le_idealPrimeExp] at h1 h2; exact Or.inr ⟨h1, by omega⟩

variable (K) in
/-- The ring of integers `𝓞 K` of any number field has at least one height-one prime ideal. -/
theorem nonempty_heightOneSpectrum : Nonempty (HeightOneSpectrum (𝓞 K)) := by
  by_contra! hemp
  obtain ⟨x, hx⟩ := ((TauCeti.tendsto_primeCount_univ_atTop K).eventually_gt_atTop 0).exists
  rw [TauCeti.primeCount_apply, Finset.sum_eq_zero (fun v _ ↦ hemp.elim v)] at hx
  exact lt_irrefl 0 hx

variable (K) in
/-- The zero ideal `⊥` of `𝓞 K` never satisfies the prime-containment characterization of
`\mathcal{R}_m`, because `HeightOneSpectrum (𝓞 K)` is nonempty and `⊥ ≤ 𝔭 ^ (2 * m)` for every
prime ideal `𝔭`. -/
theorem not_forall_isPrime_bot_le_pow_and_not_le_pow (m : ℕ) :
    ¬ (∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (⊥ : Ideal (𝓞 K)) ≤ 𝔭 →
        (⊥ : Ideal (𝓞 K)) ≤ 𝔭 ^ (m + 1) ∧ ¬ (⊥ : Ideal (𝓞 K)) ≤ 𝔭 ^ (2 * m)) := by
  obtain ⟨Q⟩ := nonempty_heightOneSpectrum K; exact fun h ↦ (h Q.asIdeal Q.isPrime bot_le).2 bot_le

end IdealSets

/-! ### 3. Unique-Factorization Bijections for `\mathcal{I}_m` and `\mathcal{F}_m` -/

section Bijections
variable (K : Type*) [Field K] [NumberField K]

/-- Raising a nonzero integral ideal to its `m`-th power (`1 ≤ m`) defines a bijection onto
`mPowerIdeals K m`. -/
noncomputable def mPowerIdealsEquiv {m : ℕ} (hm : 1 ≤ m) :
    (Ideal (𝓞 K))⁰ ≃ mPowerIdeals K m where
  toFun J := ⟨J ^ m, by rw [mem_mPowerIdeals_iff]; exact fun _ ↦ by simp⟩
  invFun I := ∏ 𝔭 ∈ primeFactorFinset I.1, 𝔭.primeIdealPow (idealPrimeExp I.1 𝔭 / m)
  left_inv J := by
    rw [← forall_idealPrimeExp_eq_iff]; intro 𝔭; rw [idealPrimeExp_prod_primeIdealPow]
    by_cases h𝔭 : 𝔭 ∈ primeFactorFinset (J ^ m)
    · rw [ite_eq_left h𝔭, idealPrimeExp_pow, Nat.mul_div_right _ (by omega)]
    · rw [ite_eq_right h𝔭]; rw [mem_primeFactorFinset_iff, not_not, idealPrimeExp_pow] at h𝔭
      exact (mul_eq_zero.mp h𝔭).elim (by omega) Eq.symm
  right_inv I := by
    apply Subtype.ext; rw [← forall_idealPrimeExp_eq_iff]; intro 𝔭
    rw [idealPrimeExp_pow, idealPrimeExp_prod_primeIdealPow]
    by_cases h𝔭 : 𝔭 ∈ primeFactorFinset I.1
    · rw [ite_eq_left h𝔭, Nat.mul_div_cancel' ((mem_mPowerIdeals_iff.mp I.2) 𝔭)]
    · rw [ite_eq_right h𝔭, mul_zero]; exact (not_not.mp (mt mem_primeFactorFinset_iff.mpr h𝔭)).symm

variable {K}

@[simp] theorem mPowerIdealsEquiv_apply_coe {m : ℕ} (hm : 1 ≤ m) (J : (Ideal (𝓞 K))⁰) :
    ((mPowerIdealsEquiv K hm J : mPowerIdeals K m) : (Ideal (𝓞 K))⁰) = J ^ m := by
  simp [mPowerIdealsEquiv]
@[simp] theorem mPowerIdealsEquiv_symm_pow {m : ℕ} (hm : 1 ≤ m) (I : mPowerIdeals K m) :
    ((mPowerIdealsEquiv K hm).symm I) ^ m = (I : (Ideal (𝓞 K))⁰) := by
  rw [← mPowerIdealsEquiv_apply_coe hm]
  exact congrArg Subtype.val ((mPowerIdealsEquiv K hm).apply_symm_apply I)

private def resExp (m e : ℕ) : ℕ := if e % m = 0 then 0 else m + e % m
private def powExp (m e : ℕ) : ℕ := if e % m = 0 then e else m * (e / m - 1)

private theorem resExp_spec {m e : ℕ} (hm : 1 ≤ m) :
    resExp m e = 0 ∨ (m + 1 ≤ resExp m e ∧ resExp m e ≤ 2 * m - 1) := by
  dsimp [resExp]; split_ifs with hmod
  · exact Or.inl rfl
  · have hlt : e % m < m := Nat.mod_lt e (by omega); exact Or.inr ⟨by omega, by omega⟩

private theorem dvd_powExp (m e : ℕ) : m ∣ powExp m e := by
  dsimp [powExp]; split_ifs with hmod
  · exact Nat.dvd_of_mod_eq_zero hmod
  · exact dvd_mul_right m _

private theorem resExp_add_powExp {m e : ℕ} (hm : 1 ≤ m) (he : e = 0 ∨ m ≤ e) :
    resExp m e + powExp m e = e := by
  dsimp [resExp, powExp]; split_ifs with hmod
  · omega
  · rcases he with rfl | hme
    · simp at hmod
    · have hdiv : 1 ≤ e / m := Nat.div_pos hme (by omega)
      have hdm := Nat.div_add_mod e m
      have hsub : m * (e / m - 1) + m = m * (e / m) := by
        calc m * (e / m - 1) + m = m * (e / m - 1 + 1) := by ring
          _ = m * (e / m) := by rw [Nat.sub_add_cancel hdiv]
      omega

private theorem resExp_eq_of_decomp {m r q : ℕ} (hm : 1 ≤ m)
    (hr : r = 0 ∨ (m + 1 ≤ r ∧ r ≤ 2 * m - 1)) (hq : m ∣ q) :
    resExp m (r + q) = r ∧ powExp m (r + q) = q := by
  have he : r + q = 0 ∨ m ≤ r + q := by
    rcases hr with rfl | ⟨hr1, _⟩
    · rw [zero_add]; exact (eq_or_ne q 0).imp id fun hq0 ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hq
    · exact Or.inr (by omega)
  have hsum := resExp_add_powExp hm he
  suffices hres : resExp m (r + q) = r from ⟨hres, by omega⟩
  obtain ⟨k, rfl⟩ := hq; rcases hr with rfl | ⟨hr1, hr2⟩
  · simp [resExp, Nat.mul_mod_right]
  · have hmod : (r + m * k) % m = r - m := by
      have hsplit : r + m * k = (r - m) + m * (k + 1) := by
        calc r + m * k = (r - m + m) + m * k := by rw [Nat.sub_add_cancel (by omega)]
          _ = (r - m) + m * (k + 1) := by ring
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    dsimp [resExp]; rw [hmod, ite_eq_right (by omega)]; omega

variable (K) in
/-- Multiplying an `m`-residue ideal by an `m`-th power ideal (`1 ≤ m`) defines a bijection
`mResidueIdeals K m × mPowerIdeals K m ≃ mFullIdeals K m`. -/
noncomputable def mFullIdealsEquiv {m : ℕ} (hm : 1 ≤ m) :
    mResidueIdeals K m × mPowerIdeals K m ≃ mFullIdeals K m where
  toFun p := ⟨p.1.1 * p.2.1, by
    rw [mem_mFullIdeals_iff_idealPrimeExp]; intro 𝔭; rw [idealPrimeExp_mul]
    rcases (mem_mResidueIdeals_iff.mp p.1.2) 𝔭 with h0 | ⟨h1, _⟩
    · rw [h0, zero_add]; exact (eq_or_ne (idealPrimeExp p.2.1 𝔭) 0).imp id fun hJne ↦
        Nat.le_of_dvd (Nat.pos_of_ne_zero hJne) ((mem_mPowerIdeals_iff.mp p.2.2) 𝔭)
    · exact Or.inr (by omega)⟩
  invFun A :=
    (⟨∏ 𝔭 ∈ primeFactorFinset A.1, 𝔭.primeIdealPow (resExp m (idealPrimeExp A.1 𝔭)), by
        rw [mem_mResidueIdeals_iff]; intro 𝔭; rw [idealPrimeExp_prod_primeIdealPow]; split_ifs
        · exact resExp_spec hm
        · exact Or.inl rfl⟩,
     ⟨∏ 𝔭 ∈ primeFactorFinset A.1, 𝔭.primeIdealPow (powExp m (idealPrimeExp A.1 𝔭)), by
        rw [mem_mPowerIdeals_iff]; intro 𝔭; rw [idealPrimeExp_prod_primeIdealPow]; split_ifs
        · exact dvd_powExp m _
        · exact dvd_zero m⟩)
  left_inv p := by
    have hp1 := mem_mResidueIdeals_iff.mp p.1.2; have hp2 := mem_mPowerIdeals_iff.mp p.2.2
    ext1 <;> apply Subtype.ext <;> rw [← forall_idealPrimeExp_eq_iff] <;> intro 𝔭 <;>
      rw [idealPrimeExp_prod_primeIdealPow]
    · have hdec := resExp_eq_of_decomp hm (hp1 𝔭) (hp2 𝔭)
      by_cases h𝔭 : 𝔭 ∈ primeFactorFinset (p.1.1 * p.2.1)
      · rw [ite_eq_left h𝔭, idealPrimeExp_mul, hdec.1]
      · rw [ite_eq_right h𝔭]; rw [mem_primeFactorFinset_iff, not_not, idealPrimeExp_mul] at h𝔭
        omega
    · have hdec := resExp_eq_of_decomp hm (hp1 𝔭) (hp2 𝔭)
      by_cases h𝔭 : 𝔭 ∈ primeFactorFinset (p.1.1 * p.2.1)
      · rw [ite_eq_left h𝔭, idealPrimeExp_mul, hdec.2]
      · rw [ite_eq_right h𝔭]; rw [mem_primeFactorFinset_iff, not_not, idealPrimeExp_mul] at h𝔭
        omega
  right_inv A := by
    apply Subtype.ext; rw [← forall_idealPrimeExp_eq_iff]; intro 𝔭
    rw [idealPrimeExp_mul, idealPrimeExp_prod_primeIdealPow, idealPrimeExp_prod_primeIdealPow]
    by_cases h𝔭 : 𝔭 ∈ primeFactorFinset A.1
    · rw [ite_eq_left h𝔭, ite_eq_left h𝔭]
      exact resExp_add_powExp hm ((mem_mFullIdeals_iff_idealPrimeExp.mp A.2) 𝔭)
    · rw [ite_eq_right h𝔭, ite_eq_right h𝔭, add_zero]
      exact (not_not.mp (mt mem_primeFactorFinset_iff.mpr h𝔭)).symm

@[simp] theorem mFullIdealsEquiv_apply_coe {m : ℕ} (hm : 1 ≤ m)
    (p : mResidueIdeals K m × mPowerIdeals K m) :
    ((mFullIdealsEquiv K hm p : mFullIdeals K m) : (Ideal (𝓞 K))⁰) = p.1.1 * p.2.1 := by
  simp [mFullIdealsEquiv]

/-- Every nonzero `m`-full ideal (`1 ≤ m`) admits a unique decomposition `I * J = A` with
`I ∈ mResidueIdeals K m` and `J ∈ mPowerIdeals K m`. -/
theorem existsUnique_mul_mem_mResidue_and_mPower {m : ℕ} (hm : 1 ≤ m) {A : (Ideal (𝓞 K))⁰}
    (hA : A ∈ mFullIdeals K m) :
    ∃! p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰,
      p.1 ∈ mResidueIdeals K m ∧ p.2 ∈ mPowerIdeals K m ∧ p.1 * p.2 = A := by
  let q := (mFullIdealsEquiv K hm).symm ⟨A, hA⟩
  have hqmul : q.1.1 * q.2.1 = A := by
    rw [← mFullIdealsEquiv_apply_coe hm q]
    exact congrArg Subtype.val ((mFullIdealsEquiv K hm).apply_symm_apply ⟨A, hA⟩)
  refine ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2, hqmul⟩, fun ⟨I, J⟩ ⟨hI, hJ, hmul⟩ ↦ ?_⟩
  have heq : mFullIdealsEquiv K hm (⟨I, hI⟩, ⟨J, hJ⟩) = ⟨A, hA⟩ :=
    Subtype.ext (by rw [mFullIdealsEquiv_apply_coe]; exact hmul)
  have hsymm : (⟨I, hI⟩, ⟨J, hJ⟩) = q := (mFullIdealsEquiv K hm).eq_symm_apply.mpr heq
  exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) hsymm)
    (congrArg (Subtype.val ∘ Prod.snd) hsymm)

end Bijections

/-! ### 4. Class Group Subgroups and Class-Restricted Indicator Functions -/

section ClassGroup
variable (K : Type*) [Field K]

/-- The `m`-torsion subgroup `\mathrm{Cl}(K)[m]` of the ideal class group of `K`. -/
noncomputable def classGroupTorsion (m : ℕ) :
    Subgroup (ClassGroup (𝓞 K)) := (powMonoidHom m).ker

/-- The subgroup `m\mathrm{Cl}(K)` of `m`-th powers in the ideal class group of `K`. -/
noncomputable def classGroupPowRange (m : ℕ) :
    Subgroup (ClassGroup (𝓞 K)) := (powMonoidHom m).range

theorem classGroupTorsion_def (m : ℕ) : classGroupTorsion K m = (powMonoidHom m).ker := by
  rw [classGroupTorsion]
theorem classGroupPowRange_def (m : ℕ) : classGroupPowRange K m = (powMonoidHom m).range := by
  rw [classGroupPowRange]

variable {K}

@[simp, grind =] theorem mem_classGroupTorsion_iff {m : ℕ} {c : ClassGroup (𝓞 K)} :
    c ∈ classGroupTorsion K m ↔ c ^ m = 1 := by
  rw [classGroupTorsion_def, MonoidHom.mem_ker, powMonoidHom_apply]
@[simp, grind =] theorem mem_classGroupPowRange_iff {m : ℕ} {c : ClassGroup (𝓞 K)} :
    c ∈ classGroupPowRange K m ↔ ∃ c' : ClassGroup (𝓞 K), c' ^ m = c := by
  rw [classGroupPowRange_def, MonoidHom.mem_range]; simp [powMonoidHom_apply]

/-- Every nonempty fiber of the `m`-th power map on `ClassGroup (𝓞 K)` has cardinality equal to
`Nat.card (classGroupTorsion K m)`. -/
theorem natCard_pow_fiber_of_mem {m : ℕ} {c : ClassGroup (𝓞 K)} (hc : c ∈ classGroupPowRange K m) :
    Nat.card {c' : ClassGroup (𝓞 K) // c' ^ m = c} = Nat.card (classGroupTorsion K m) := by
  obtain ⟨c₀, rfl⟩ := mem_classGroupPowRange_iff.mp hc
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1 * c₀⁻¹, by
        rw [mem_classGroupTorsion_iff, mul_pow, inv_pow, x.2, mul_inv_cancel]⟩
      invFun := fun t ↦ ⟨t.1 * c₀, by rw [mul_pow, mem_classGroupTorsion_iff.mp t.2, one_mul]⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.1 c₀)
      right_inv := fun t ↦ Subtype.ext (mul_inv_cancel_right t.1 c₀) }

variable (K) [NumberField K]

/-- Characteristic function `\mathds{1}_{S, c}` of the nonzero integral ideals in `S` whose ideal
class in `ClassGroup (𝓞 K)` is `c`. -/
noncomputable def idealClassInd (S : Set (Ideal (𝓞 K))⁰) (c : ClassGroup (𝓞 K))
    (I : (Ideal (𝓞 K))⁰) : ℝ := if I ∈ S ∧ ClassGroup.mk0 I = c then 1 else 0
theorem idealClassInd_def (S : Set (Ideal (𝓞 K))⁰) (c : ClassGroup (𝓞 K)) (I : (Ideal (𝓞 K))⁰) :
    idealClassInd K S c I = if I ∈ S ∧ ClassGroup.mk0 I = c then 1 else 0 := by rw [idealClassInd]

variable {K}

/-- Every `m`-th power ideal (`1 ≤ m`) represents an ideal class in `classGroupPowRange K m`. -/
theorem mk0_mem_classGroupPowRange_of_mem_mPowerIdeals {m : ℕ} (hm : 1 ≤ m) {I : (Ideal (𝓞 K))⁰}
    (hI : I ∈ mPowerIdeals K m) : ClassGroup.mk0 I ∈ classGroupPowRange K m :=
  mem_classGroupPowRange_iff.mpr ⟨ClassGroup.mk0 ((mPowerIdealsEquiv K hm).symm ⟨I, hI⟩),
    by rw [← map_pow, mPowerIdealsEquiv_symm_pow]⟩

variable (K) in
/-- The product of the orders of `\mathrm{Cl}(K)[m]` and `m\mathrm{Cl}(K)` equals the class number
of `K`. -/
theorem natCard_classGroupTorsion_mul_powRange (m : ℕ) :
    Nat.card (classGroupTorsion K m) * Nat.card (classGroupPowRange K m) =
      NumberField.classNumber K := by
  let _ : Fintype (classGroupPowRange K m) := Fintype.ofFinite _
  have hsig := Nat.card_congr
    ({ toFun := fun p : Σ c : classGroupPowRange K m, {c' : ClassGroup (𝓞 K) // c' ^ m = c.1} ↦
         p.2.1
       invFun := fun c' ↦ ⟨⟨c' ^ m, mem_classGroupPowRange_iff.mpr ⟨c', rfl⟩⟩, ⟨c', rfl⟩⟩
       left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl })
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := ClassGroup (𝓞 K)),
    ← NumberField.classNumber] at hsig
  have hsum : (∑ c : classGroupPowRange K m, Nat.card {c' : ClassGroup (𝓞 K) // c' ^ m = c.1}) =
      ∑ _ : classGroupPowRange K m, Nat.card (classGroupTorsion K m) :=
    Finset.sum_congr rfl fun c _ ↦ natCard_pow_fiber_of_mem c.2
  rw [← hsig, hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    mul_comm]

variable (K) in
/-- Every coset `{c' : ClassGroup (𝓞 K) | c' * d⁻¹ ∈ classGroupPowRange K m}` has cardinality equal
to `Nat.card (classGroupPowRange K m)`. -/
theorem card_filter_mul_inv_mem_classGroupPowRange (m : ℕ) (d : ClassGroup (𝓞 K)) :
    (Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦
      c' * d⁻¹ ∈ classGroupPowRange K m)).card = Nat.card (classGroupPowRange K m) := by
  rw [← Nat.card_eq_finsetCard]; exact Nat.card_congr
    { toFun := fun x ↦ (⟨x.1 * d⁻¹, (Finset.mem_filter.mp x.2).2⟩ : classGroupPowRange K m)
      invFun := fun y ↦ ⟨y.1 * d, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [mul_inv_cancel_right]; exact y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.1 d)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_right y.1 d) }

@[simp] theorem idealClassInd_of_mem {S : Set (Ideal (𝓞 K))⁰} {c : ClassGroup (𝓞 K)}
    {I : (Ideal (𝓞 K))⁰} (hS : I ∈ S) (hc : ClassGroup.mk0 I = c) :
    idealClassInd K S c I = 1 := by rw [idealClassInd_def, ite_eq_left ⟨hS, hc⟩]
@[simp] theorem idealClassInd_of_not {S : Set (Ideal (𝓞 K))⁰} {c : ClassGroup (𝓞 K)}
    {I : (Ideal (𝓞 K))⁰} (h : ¬ (I ∈ S ∧ ClassGroup.mk0 I = c)) :
    idealClassInd K S c I = 0 := by rw [idealClassInd_def, ite_eq_right h]
theorem idealClassInd_nonneg (S : Set (Ideal (𝓞 K))⁰) (c : ClassGroup (𝓞 K))
    (I : (Ideal (𝓞 K))⁰) : 0 ≤ idealClassInd K S c I := by
  rw [idealClassInd_def]; split_ifs <;> norm_num
theorem idealClassInd_le_one (S : Set (Ideal (𝓞 K))⁰) (c : ClassGroup (𝓞 K))
    (I : (Ideal (𝓞 K))⁰) : idealClassInd K S c I ≤ 1 := by
  rw [idealClassInd_def]; split_ifs <;> norm_num

/-- Summing `idealClassInd K S c I` over all ideal classes `c : ClassGroup (𝓞 K)` recovers the
unrestricted indicator of `S`. -/
@[simp] theorem sum_idealClassInd_univ (S : Set (Ideal (𝓞 K))⁰) (I : (Ideal (𝓞 K))⁰) :
    ∑ c : ClassGroup (𝓞 K), idealClassInd K S c I = if I ∈ S then 1 else 0 := by
  by_cases hI : I ∈ S
  · rw [ite_eq_left hI, Finset.sum_eq_single (ClassGroup.mk0 I)
      (fun c _ hne ↦ idealClassInd_of_not fun h ↦ hne h.2.symm)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), idealClassInd_of_mem hI rfl]
  · rw [ite_eq_right hI]; exact Finset.sum_eq_zero fun _ _ ↦ idealClassInd_of_not fun h ↦ hI h.1

end ClassGroup

/-! ### 5. Class-Restricted Asymptotic and Upper Bounds (Section 3) -/

section Bounds
open TauCeti TauCeti.GlobalNumberFields
variable {K : Type*} [Field K] [NumberField K]

private theorem oneEquivClassGroup_idealClass_one (I : integralIdealsPrimeTo (Modulus.one K)) :
    oneEquivClassGroup (idealClass (Modulus.one K) I) =
      ClassGroup.mk0 (integralIdealsPrimeToOneEquiv I) := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk,
    ← ClassGroup.mk_mk0 K (integralIdealsPrimeToOneEquiv I)]
  congr 1; apply Units.ext
  rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0,
    integralIdealsPrimeToOneEquiv_apply_coe]

private theorem sum_idealsLE_univ_eq_rayClassIdealCountingFunction (c' : ClassGroup (𝓞 K))
    (y : ℝ) : ∑ J ∈ idealsLE K y, idealClassInd K Set.univ c' J =
      (rayClassIdealCountingFunction (Modulus.one K) (oneEquivClassGroup.symm c') y : ℝ) := by
  have hsum : ∑ J ∈ idealsLE K y, idealClassInd K Set.univ c' J =
      (((idealsLE K y).filter (fun J ↦ ClassGroup.mk0 J = c')).card : ℝ) := by
    simp [idealClassInd_def]
  rw [hsum, rayClassIdealCountingFunction_def]; congr 1; rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨integralIdealsPrimeToOneEquiv.symm x.1, by
        have hx := Finset.mem_filter.mp x.2
        have hnorm : (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ≤ y := by simpa [mem_normLE] using hx.1
        refine ⟨oneEquivClassGroup.injective ?_, ?_⟩
        · rw [MulEquiv.apply_symm_apply, oneEquivClassGroup_idealClass_one,
            Equiv.apply_symm_apply, hx.2]
        · rwa [integralIdealsPrimeToOneEquiv_symm_apply_coe]⟩
      invFun := fun z ↦ ⟨integralIdealsPrimeToOneEquiv z.1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      left_inv := fun x ↦ Subtype.ext (integralIdealsPrimeToOneEquiv.apply_symm_apply x.1)
      right_inv := fun z ↦ Subtype.ext (integralIdealsPrimeToOneEquiv.symm_apply_apply z.1) }
  · simp only [mem_normLE, integralIdealsPrimeToOneEquiv_apply_coe]; exact z.2.2
  · rw [← oneEquivClassGroup_idealClass_one, z.2.1, MulEquiv.apply_symm_apply]

/-- Weber's ideal-class counting theorem: the number of nonzero integral ideals of `𝓞 K` in a fixed
ideal class `c'` with absolute norm at most `y` equals `(\rho_K / h_K) y + O(y ^ (1 - [K : ℚ]⁻¹))`.
-/
theorem isBigO_card_idealsLE_class_sub (c' : ClassGroup (𝓞 K)) :
    (fun y : ℝ ↦ (∑ J ∈ idealsLE K y, idealClassInd K Set.univ c' J) -
        (NumberField.dedekindZeta_residue K / (NumberField.classNumber K : ℝ)) * y) =O[atTop]
      (fun y : ℝ ↦ y ^ (1 - (finrank ℚ K : ℝ)⁻¹)) := by
  refine (isBigO_rayClassIdealCountingFunction_sub (Modulus.one K)
    (oneEquivClassGroup.symm c')).congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [sum_idealsLE_univ_eq_rayClassIdealCountingFunction, rayClassIdealMainTerm_one,
    Nat.card_eq_fintype_card, NumberField.classNumber]

/-- When `c ∉ classGroupPowRange K m` (`1 ≤ m`), no `m`-th power ideal of `𝓞 K` lies in the ideal
class `c`, so the partial sum of `\mathds{1}_{\mathcal{I}_m, c}` vanishes for every cutoff `x`. -/
theorem sum_idealsLE_mPowerIdeals_eq_zero_of_notMem {m : ℕ} (hm : 1 ≤ m) {c : ClassGroup (𝓞 K)}
    (hc : c ∉ classGroupPowRange K m) (x : ℝ) :
    ∑ I ∈ idealsLE K x, idealClassInd K (mPowerIdeals K m) c I = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ idealClassInd_of_not fun ⟨hIm, hIc⟩ ↦
    hc (hIc ▸ mk0_mem_classGroupPowRange_of_mem_mPowerIdeals hm hIm)

private theorem sum_idealsLE_mPowerIdeals_eq_sum_pow_fiber {m : ℕ} (hm : 1 ≤ m)
    (c : ClassGroup (𝓞 K)) {x : ℝ} (hx : 0 ≤ x) :
    ∑ I ∈ idealsLE K x, idealClassInd K (mPowerIdeals K m) c I =
      ∑ c' ∈ Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦ c' ^ m = c),
        ∑ J ∈ idealsLE K (x ^ ((m : ℝ)⁻¹)), idealClassInd K Set.univ c' J := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbij : ((idealsLE K x).filter (fun I ↦ I ∈ mPowerIdeals K m ∧ ClassGroup.mk0 I = c)).card =
      ((idealsLE K (x ^ ((m : ℝ)⁻¹))).filter (fun J ↦ (ClassGroup.mk0 J) ^ m = c)).card := by
    refine Finset.card_bij
      (fun I hI ↦ (mPowerIdealsEquiv K hm).symm ⟨I, (Finset.mem_filter.mp hI).2.1⟩)
      (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_) (fun J hJ ↦ ?_)
    · obtain ⟨hIx, hIm, hIc⟩ := Finset.mem_filter.mp hI
      set J := (mPowerIdealsEquiv K hm).symm ⟨I, hIm⟩
      have hJI : J ^ m = I := mPowerIdealsEquiv_symm_pow hm ⟨I, hIm⟩
      refine Finset.mem_filter.mpr ⟨?_, by rw [← map_pow, hJI, hIc]⟩
      simp only [mem_normLE] at hIx ⊢
      have hJm : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ (m : ℝ) ≤ x := by
        rwa [Real.rpow_natCast, ← Nat.cast_pow, ← map_pow, ← SubmonoidClass.coe_pow, hJI]
      have hJnn : (0 : ℝ) ≤ Ideal.absNorm (J : Ideal (𝓞 K)) := Nat.cast_nonneg _
      exact (Real.rpow_rpow_inv hJnn hmpos.ne').symm.trans_le
        (Real.rpow_le_rpow (Real.rpow_nonneg hJnn _) hJm (inv_nonneg.mpr hmpos.le))
    · have h1 := mPowerIdealsEquiv_symm_pow hm ⟨I₁, (Finset.mem_filter.mp hI₁).2.1⟩
      have h2 := mPowerIdealsEquiv_symm_pow hm ⟨I₂, (Finset.mem_filter.mp hI₂).2.1⟩
      dsimp only at h1 h2; rw [← h1, ← h2, heq]
    · obtain ⟨hJx, hJc⟩ := Finset.mem_filter.mp hJ
      have hJmem : J ^ m ∈ mPowerIdeals K m :=
        mPowerIdealsEquiv_apply_coe hm J ▸ (mPowerIdealsEquiv K hm J).2
      have hsymmJ : (mPowerIdealsEquiv K hm).symm ⟨J ^ m, hJmem⟩ = J := by
        rw [show (⟨J ^ m, hJmem⟩ : mPowerIdeals K m) = mPowerIdealsEquiv K hm J from
          Subtype.ext (mPowerIdealsEquiv_apply_coe hm J).symm, Equiv.symm_apply_apply]
      refine ⟨J ^ m, Finset.mem_filter.mpr ⟨?_, hJmem, by rw [map_pow, hJc]⟩, hsymmJ⟩
      simp only [mem_normLE] at hJx ⊢
      rw [SubmonoidClass.coe_pow, map_pow, Nat.cast_pow, ← Real.rpow_natCast]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hJx hmpos.le).trans_eq
        (Real.rpow_inv_rpow hx hmpos.ne')
  have hlhs : ∑ I ∈ idealsLE K x, idealClassInd K (mPowerIdeals K m) c I =
      (((idealsLE K x).filter (fun I ↦ I ∈ mPowerIdeals K m ∧ ClassGroup.mk0 I = c)).card : ℝ) := by
    simp [idealClassInd_def]
  have hrhs : ∑ c' ∈ Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦ c' ^ m = c),
        ∑ J ∈ idealsLE K (x ^ ((m : ℝ)⁻¹)), idealClassInd K Set.univ c' J =
      ∑ c' ∈ Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦ c' ^ m = c),
        (((idealsLE K (x ^ ((m : ℝ)⁻¹))).filter (fun J ↦ ClassGroup.mk0 J = c')).card : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [idealClassInd_def]
  rw [hlhs, hbij, hrhs, ← Nat.cast_sum]; congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun J : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 J)
    (t := Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦ c' ^ m = c))
    (fun J hJ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hJ).2⟩))]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_; congr 1; ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hc'⟩, h2⟩⟩

/-- For `1 ≤ m` and `c ∈ classGroupPowRange K m`, the number of `m`-th power ideals of `𝓞 K` in the
class `c` of absolute norm at most `x` is
`(\rho_K # \mathrm{Cl}(K)[m] / h_K) x^{1 / m} + O(x^{([K : ℚ] - 1) / (m [K : ℚ])})`. -/
theorem isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem {m : ℕ} (hm : 1 ≤ m) {c : ClassGroup (𝓞 K)}
    (hc : c ∈ classGroupPowRange K m) :
    (fun x : ℝ ↦ (∑ I ∈ idealsLE K x, idealClassInd K (mPowerIdeals K m) c I) -
        (NumberField.dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
          (NumberField.classNumber K : ℝ)) * x ^ ((m : ℝ)⁻¹)) =O[atTop]
      (fun x : ℝ ↦ x ^ (((finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (finrank ℚ K : ℝ)))) := by
  set F := Finset.univ.filter (fun c' : ClassGroup (𝓞 K) ↦ c' ^ m = c)
  have hcard : F.card = Nat.card (classGroupTorsion K m) := by
    rw [← natCard_pow_fiber_of_mem hc, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos (R := ℚ) (M := K)
  have htend : Tendsto (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) atTop atTop :=
    tendsto_rpow_atTop (inv_pos.mpr hmpos)
  have hsumO := IsBigO.sum (s := F) fun c' (_ : c' ∈ F) ↦
    (isBigO_card_idealsLE_class_sub (K := K) c').comp_tendsto htend
  refine hsumO.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Finset.sum_apply, Function.comp_apply]
    rw [sum_idealsLE_mPowerIdeals_eq_sum_pow_fiber hm c hx, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard]; ring
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, ← Real.rpow_mul hx]; congr 1; field_simp

/-- Unified asymptotic for the `m`-th power ideals in any class `c : ClassGroup (𝓞 K)` (`1 ≤ m`):
the main term carries the class-image factor `if c ∈ classGroupPowRange K m then ... else 0`. -/
theorem isBigO_sum_idealsLE_mPowerIdeals_sub_indicator {m : ℕ} (hm : 1 ≤ m)
    (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ (∑ I ∈ idealsLE K x, idealClassInd K (mPowerIdeals K m) c I) -
        (if c ∈ classGroupPowRange K m then
          (NumberField.dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
            (NumberField.classNumber K : ℝ)) * x ^ ((m : ℝ)⁻¹) else 0)) =O[atTop]
      (fun x : ℝ ↦ x ^ (((finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (finrank ℚ K : ℝ)))) := by
  by_cases hc : c ∈ classGroupPowRange K m
  · simpa [hc] using isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem hm hc
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl; filter_upwards with x
    rw [ite_eq_right hc, sum_idealsLE_mPowerIdeals_eq_zero_of_notMem hm hc x, sub_zero]

/-- Concrete sharpness witness on `K = ℚ(√-5)` at `m = 2`: there exists an ideal class `c` in
`ClassGroup (𝓞 ℚ(√-5))` (namely the non-principal prime class above `2`, which lies outside
`2 \mathrm{Cl}(ℚ(√-5)) = {1}`) for which the unguarded asymptotic formula fails. -/
theorem exists_not_isBigO_sum_idealsLE_mPowerIdeals_sub_sqrtNegFive :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    ∃ c : ClassGroup (𝓞 L), ¬ ((fun x : ℝ ↦
        (∑ I ∈ idealsLE L x, idealClassInd L (mPowerIdeals L 2) c I) -
          (NumberField.dedekindZeta_residue L * (Nat.card (classGroupTorsion L 2) : ℝ) /
            (NumberField.classNumber L : ℝ)) * x ^ ((2 : ℝ)⁻¹)) =O[atTop]
      (fun x : ℝ ↦ x ^ (((finrank ℚ L : ℝ) - 1) / ((2 : ℝ) * (finrank ℚ L : ℝ))))) := by
  intro L
  set 𝔭 : Ideal (𝓞 L) := Ideal.span {(2 : 𝓞 L),
    integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5)) - 1}
  have h𝔭ne : 𝔭 ≠ ⊥ := fun hbot ↦ two_ne_zero
    (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (by simp) : (2 : 𝓞 L) ∈ ⊥))
  have h𝔭0 : 𝔭 ∈ (Ideal (𝓞 L))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭ne
  let c : ClassGroup (𝓞 L) := ClassGroup.mk0 ⟨𝔭, h𝔭0⟩
  have hc1 : c ≠ 1 := fun h ↦
    TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_integralSqrt_sub_one
      ((ClassGroup.mk0_eq_one_iff h𝔭0).mp h)
  have hcard2 : Fintype.card (ClassGroup (𝓞 L)) = 2 :=
    TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  have hcnot : c ∉ classGroupPowRange L 2 := by
    rw [mem_classGroupPowRange_iff]; rintro ⟨c', hc'⟩
    exact hc1 (hc'.symm.trans (hcard2 ▸ pow_card_eq_one))
  refine ⟨c, fun hO ↦ ?_⟩
  set A : ℝ := NumberField.dedekindZeta_residue L * (Nat.card (classGroupTorsion L 2) : ℝ) /
    (NumberField.classNumber L : ℝ)
  have hApos : 0 < A := div_pos
    (mul_pos (NumberField.dedekindZeta_residue_pos L) (Nat.cast_pos.mpr Nat.card_pos))
    (Nat.cast_pos.mpr (NumberField.classNumber_pos L))
  set α : ℝ := ((finrank ℚ L : ℝ) - 1) / ((2 : ℝ) * (finrank ℚ L : ℝ))
  have hdpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos (R := ℚ) (M := L)
  have hαlt : α < (2 : ℝ)⁻¹ := by dsimp [α]; rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC⟩ := hO.bound
  have hClim : Tendsto (fun x : ℝ ↦ A * x ^ ((2 : ℝ)⁻¹ - α)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hApos (tendsto_rpow_atTop (sub_pos.mpr hαlt))
  obtain ⟨x, hx1, hxbound, hxgt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hC.and (hClim.eventually_gt_atTop C))).exists
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [sum_idealsLE_mPowerIdeals_eq_zero_of_notMem (by omega) hcnot x, zero_sub, norm_neg,
    Real.norm_of_nonneg (mul_nonneg hApos.le (Real.rpow_nonneg hxpos.le _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hxbound
  have hmul : A * x ^ ((2 : ℝ)⁻¹ - α) ≤ C := by
    rwa [Real.rpow_sub hxpos, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hxpos α)]
  linarith

private noncomputable def expPiece (I : (Ideal (𝓞 K))⁰) (k : ℕ) : (Ideal (𝓞 K))⁰ :=
  ∏ 𝔭 ∈ (primeFactorFinset I).filter (fun 𝔭 ↦ idealPrimeExp I 𝔭 = k), 𝔭.primeIdealPow 1

private theorem idealPrimeExp_expPiece (I : (Ideal (𝓞 K))⁰) (k : ℕ)
    (𝔮 : HeightOneSpectrum (𝓞 K)) : idealPrimeExp (expPiece I k) 𝔮 =
      if 𝔮 ∈ primeFactorFinset I ∧ idealPrimeExp I 𝔮 = k then 1 else 0 := by
  simpa [expPiece, Finset.mem_filter] using idealPrimeExp_prod_primeIdealPow
    ((primeFactorFinset I).filter (fun 𝔭 ↦ idealPrimeExp I 𝔭 = k)) (fun _ ↦ 1) 𝔮

private theorem mResidue_eq_mul_prod_expPiece {m : ℕ} (hm : 2 ≤ m) {I : (Ideal (𝓞 K))⁰}
    (hI : I ∈ mResidueIdeals K m) : (expPiece I (m + 1)) ^ (m + 1) *
        ∏ k : Finset.Icc (m + 2) (2 * m - 1), (expPiece I k.1) ^ k.1 = I := by
  rw [← forall_idealPrimeExp_eq_iff]; intro 𝔮
  rw [idealPrimeExp_mul, idealPrimeExp_pow, idealPrimeExp_prod, idealPrimeExp_expPiece]
  rcases (mem_mResidueIdeals_iff.mp hI) 𝔮 with h0 | ⟨hlow, hhigh⟩
  · have hnot : 𝔮 ∉ primeFactorFinset I := by rw [mem_primeFactorFinset_iff]; simp [h0]
    rw [h0, ite_eq_right (fun h : _ ∧ _ ↦ hnot h.1), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [idealPrimeExp_pow, idealPrimeExp_expPiece, ite_eq_right (fun h : _ ∧ _ ↦ hnot h.1),
        mul_zero]
  · have hmem : 𝔮 ∈ primeFactorFinset I := by rw [mem_primeFactorFinset_iff]; omega
    rcases eq_or_ne (idealPrimeExp I 𝔮) (m + 1) with heq | hne
    · rw [ite_eq_left ⟨hmem, heq⟩, mul_one, heq]
      suffices hsum0 : (∑ k : Finset.Icc (m + 2) (2 * m - 1),
          idealPrimeExp ((expPiece I k.1) ^ k.1) 𝔮) = 0 by rw [hsum0, add_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_; have hk := Finset.mem_Icc.mp k.2
      rw [idealPrimeExp_pow, idealPrimeExp_expPiece, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right (fun h : _ ∧ _ ↦ hne h.2), mul_zero, zero_add]
      have hkIcc : idealPrimeExp I 𝔮 ∈ Finset.Icc (m + 2) (2 * m - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, hhigh⟩
      rw [Finset.sum_eq_single ⟨idealPrimeExp I 𝔮, hkIcc⟩]
      · rw [idealPrimeExp_pow, idealPrimeExp_expPiece, ite_eq_left ⟨hmem, rfl⟩, mul_one]
      · intro k _ hkne; have hkval : idealPrimeExp I 𝔮 ≠ k.1 := fun h ↦ hkne (Subtype.ext h.symm)
        rw [idealPrimeExp_pow, idealPrimeExp_expPiece, ite_eq_right (fun h : _ ∧ _ ↦ hkval h.2),
          mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

private theorem summable_absNorm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun J : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-σ)) := by
  have hs : Summable (idealTerm K (1 : IdealArithmeticFunction K) (σ : ℂ)) :=
    summable_idealTerm_one_iff.mpr (by simpa using hσ)
  refine hs.norm.congr fun J ↦ ?_
  rw [norm_idealTerm, Pi.one_apply, norm_one, Complex.ofReal_re, one_div,
    Real.rpow_neg (Nat.cast_nonneg _)]

variable (K) in
/-- Explicit global upper bound for `\mathcal{R}_m`: for `1 ≤ m`, there exists `C > 0` such that
for every `x ≥ 1`, the number of `m`-residue ideals of `𝓞 K` of norm at most `x` is at most
`C * x ^ (1 / (m + 1))`. -/
theorem exists_sum_idealsLE_mResidueIdeals_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      (∑ I ∈ idealsLE K x, if I ∈ mResidueIdeals K m then (1 : ℝ) else 0) ≤
        C * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have h1mem : (1 : (Ideal (𝓞 K))⁰) ∈ idealsLE K x := by simp [hx]
    rw [mResidueIdeals_one, one_mul, Finset.sum_eq_single 1 (fun _ _ hne ↦ by simp [hne])
      (fun hnot ↦ absurd h1mem hnot)]
    simp only [Set.mem_singleton_iff, ↓reduceIte]; exact Real.one_le_rpow hx (by positivity)
  · obtain ⟨b⟩ := idealCount_linearBounds K
    let T : Finset ℕ := Finset.Icc (m + 2) (2 * m - 1)
    let g : T → (Ideal (𝓞 K))⁰ → ℝ := fun k J ↦
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(k.1 : ℝ) / ((m : ℝ) + 1))
    have hg_sum : ∀ k : T, Summable (g k) := fun k ↦ by
      have hk := (Finset.mem_Icc.mp k.2).1
      have hgt : 1 < (k.1 : ℝ) / ((m : ℝ) + 1) := by
        rw [one_lt_div (by positivity)]; exact_mod_cast (show m + 1 < k.1 by omega)
      simpa [g, neg_div] using summable_absNorm_rpow_neg (K := K) hgt
    have hg_nn : ∀ (k : T) (J : (Ideal (𝓞 K))⁰), 0 ≤ g k J :=
      fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    let M : ℝ := ∏ k : T, ∑' J : (Ideal (𝓞 K))⁰, g k J
    have hMpos : 0 < M := Finset.prod_pos fun k _ ↦ by
      have hle := (hg_sum k).le_tsum (1 : (Ideal (𝓞 K))⁰) fun J _ ↦ hg_nn k J
      have h1 : (1 : ℝ) ≤ ∑' J : (Ideal (𝓞 K))⁰, g k J := by simpa [g] using hle
      linarith
    refine ⟨b.upper * M, mul_pos b.upper_pos hMpos, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let F := (idealsLE K x).filter (· ∈ mResidueIdeals K m)
    rw [show (∑ I ∈ idealsLE K x, if I ∈ mResidueIdeals K m then (1 : ℝ) else 0) = F.card by
      simp [F]]
    let B : Finset (T → (Ideal (𝓞 K))⁰) := Fintype.piFinset fun _ : T ↦ idealsLE K x
    let P : (T → (Ideal (𝓞 K))⁰) → ℝ := fun J ↦
      ∏ k : T, (Ideal.absNorm (J k : Ideal (𝓞 K)) : ℝ) ^ k.1
    let y : (T → (Ideal (𝓞 K))⁰) → ℝ := fun J ↦ (x / P J) ^ ((1 : ℝ) / ((m : ℝ) + 1))
    let G := B.sigma (fun J ↦ idealsLE K (y J))
    let φ : (Ideal (𝓞 K))⁰ → Sigma (fun _ : T → (Ideal (𝓞 K))⁰ ↦ (Ideal (𝓞 K))⁰) :=
      fun I ↦ ⟨fun k ↦ expPiece I k.1, expPiece I (m + 1)⟩
    have hcardFG : F.card ≤ G.card := by
      refine Finset.card_le_card_of_injOn φ (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
      · obtain ⟨hIx, hIm⟩ := Finset.mem_filter.mp hI; simp only [mem_normLE] at hIx
        have hprodI := mResidue_eq_mul_prod_expPiece hm2 hIm
        have hnormI : ((Ideal.absNorm (expPiece I (m + 1) : Ideal (𝓞 K)) : ℝ) ^ (m + 1)) *
            P (fun k ↦ expPiece I k.1) = Ideal.absNorm (I : Ideal (𝓞 K)) := by
          have h := congrArg (fun A : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)) hprodI
          simpa [P, Submonoid.coe_mul, SubmonoidClass.coe_pow, Submonoid.coe_finsetProd,
            map_mul, map_pow, map_prod] using h
        have hJ0ge1 : (1 : ℝ) ≤
            (Ideal.absNorm (expPiece I (m + 1) : Ideal (𝓞 K)) : ℝ) ^ (m + 1) :=
          one_le_pow₀ (one_le_absNorm_real_of_nonZeroDivisors _)
        have hPpos : 0 < P (fun k ↦ expPiece I k.1) := Finset.prod_pos fun k _ ↦
          pow_pos (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (expPiece I k.1)) _
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro k; simp only [mem_normLE]
          have hkpos : 1 ≤ k.1 := by have := (Finset.mem_Icc.mp k.2).1; omega
          have hkleP : (Ideal.absNorm (expPiece I k.1 : Ideal (𝓞 K)) : ℝ) ^ k.1 ≤
              P (fun k' ↦ expPiece I k'.1) := by
            have hnat := Finset.single_le_prod
              (f := fun k' : T ↦ Ideal.absNorm (expPiece I k'.1 : Ideal (𝓞 K)) ^ k'.1)
              (fun _ _ ↦ Nat.one_le_pow _ _ (Ideal.absNorm_pos_of_nonZeroDivisors _))
              (Finset.mem_univ k)
            simpa [P] using (Nat.cast_le (α := ℝ)).mpr hnat
          exact (le_self_pow₀ (one_le_absNorm_real_of_nonZeroDivisors _) (by omega)).trans
            (hkleP.trans ((le_mul_of_one_le_left hPpos.le hJ0ge1).trans (hnormI.trans_le hIx)))
        · simp only [mem_normLE]
          have hdiv : ((Ideal.absNorm (expPiece I (m + 1) : Ideal (𝓞 K)) : ℝ)) ^ ((m : ℝ) + 1) ≤
              x / P (fun k ↦ expPiece I k.1) := by
            rw [le_div_iff₀ hPpos, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]; exact hnormI.trans_le hIx
          have hnn : (0 : ℝ) ≤ Ideal.absNorm (expPiece I (m + 1) : Ideal (𝓞 K)) := Nat.cast_nonneg _
          exact (by rw [← Real.rpow_mul hnn, mul_one_div_cancel hm1pos.ne', Real.rpow_one] :
            (Ideal.absNorm (expPiece I (m + 1) : Ideal (𝓞 K)) : ℝ) = _).trans_le
            (Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hdiv (by positivity))
      · have h1 := mResidue_eq_mul_prod_expPiece hm2 (Finset.mem_filter.mp hI₁).2
        have h2 := mResidue_eq_mul_prod_expPiece hm2 (Finset.mem_filter.mp hI₂).2
        have hfst : (fun k : T ↦ expPiece I₁ k.1) = (fun k : T ↦ expPiece I₂ k.1) :=
          congrArg Sigma.fst heq
        have hsnd : expPiece I₁ (m + 1) = expPiece I₂ (m + 1) := by
          simpa [φ] using (Sigma.ext_iff.mp heq).2
        rw [← h1, ← h2, hsnd]; congr 1
        exact Finset.prod_congr rfl fun k _ ↦ by rw [congrFun hfst k]
    have hy_card : ∀ J : T → (Ideal (𝓞 K))⁰, ((idealsLE K (y J)).card : ℝ) ≤
        b.upper * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) * ∏ k : T, g k (J k) := fun J ↦ by
      have hPpos : 0 < P J := Finset.prod_pos fun k _ ↦
        pow_pos (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (J k)) _
      have hy_eq : y J = x ^ ((1 : ℝ) / ((m : ℝ) + 1)) * ∏ k : T, g k (J k) := by
        dsimp only [y]
        rw [Real.div_rpow hxpos.le hPpos.le, div_eq_mul_inv, ← Real.inv_rpow hPpos.le]
        dsimp only [P, g]; rw [← Finset.prod_inv_distrib, ← Real.finsetProd_rpow _ _
          (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) _]
        congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hNnn : (0 : ℝ) ≤ Ideal.absNorm (J k : Ideal (𝓞 K)) := Nat.cast_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_neg hNnn, ← Real.rpow_mul hNnn]; congr 1; ring
      have hy_bound : ((idealsLE K (y J)).card : ℝ) ≤ b.upper * y J := by
        rcases lt_or_ge (y J) 1 with hylt | hyge
        · rw [idealsLE_eq_empty_of_lt_one hylt, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg b.upper_pos.le (Real.rpow_nonneg (div_nonneg hxpos.le hPpos.le) _)
        · rw [← Nat.card_coe_normLE]; exact b.card_le (y J) hyge
      exact hy_bound.trans_eq (by rw [hy_eq, mul_assoc])
    have hprod_le : (∏ k : T, ∑ Jk ∈ idealsLE K x, g k Jk) ≤ M := by
      dsimp only [M]; gcongr with k _
      exact (hg_sum k).sum_le_tsum (idealsLE K x) fun Jk _ ↦ hg_nn k Jk
    calc (F.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hcardFG
      _ = ∑ J ∈ B, ((idealsLE K (y J)).card : ℝ) := by simp [G, Finset.card_sigma]
      _ ≤ ∑ J ∈ B, (b.upper * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) * ∏ k : T, g k (J k)) :=
        Finset.sum_le_sum fun J _ ↦ hy_card J
      _ = b.upper * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) * ∏ k : T, ∑ Jk ∈ idealsLE K x, g k Jk := by
        rw [← Finset.mul_sum, Finset.sum_prod_piFinset]
      _ ≤ b.upper * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) * M := mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg b.upper_pos.le (Real.rpow_nonneg hxpos.le _))
      _ = b.upper * M * x ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by ring

variable (K) in
/-- The total number of `m`-residue ideals of `𝓞 K` (`1 ≤ m`) of absolute norm at most `x` is
`O(x ^ (1 / (m + 1)))`. -/
theorem isBigO_card_mResidueIdeals_le {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE K x, if I ∈ mResidueIdeals K m then (1 : ℝ) else 0) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
  obtain ⟨C, _, hC⟩ := exists_sum_idealsLE_mResidueIdeals_le K hm; refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hnn : 0 ≤ ∑ I ∈ idealsLE K x, if I ∈ mResidueIdeals K m then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact hC x hx

/-- For every `1 ≤ m` and every ideal class `c : ClassGroup (𝓞 K)`, the number of `m`-residue
ideals in class `c` of absolute norm at most `x` is `O(x ^ (1 / (m + 1)))`. -/
theorem isBigO_sum_idealsLE_mResidueIdeals {m : ℕ} (hm : 1 ≤ m) (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE K x, idealClassInd K (mResidueIdeals K m) c I) =O[atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
  refine (IsBigO.of_bound 1 ?_).trans (isBigO_card_mResidueIdeals_le K hm); filter_upwards with x
  have h1 : 0 ≤ ∑ I ∈ idealsLE K x, idealClassInd K (mResidueIdeals K m) c I :=
    Finset.sum_nonneg fun I _ ↦ idealClassInd_nonneg _ _ I
  have h2 : 0 ≤ ∑ I ∈ idealsLE K x, if I ∈ mResidueIdeals K m then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  rw [idealClassInd_def]; split_ifs with ha hb
  · exact le_rfl
  · exact absurd ha.1 hb
  · norm_num
  · exact le_rfl

end Bounds

/-! ### 6. Convergence and Euler Product on `\mathcal{R}_m` -/

section EulerProduct
open TauCeti

/-- On relatively prime nonzero ideals, `I * J` belongs to `mResidueIdeals K m` if and only if both
`I` and `J` belong to `mResidueIdeals K m`. -/
theorem mul_mem_mResidueIdeals_iff_of_isRelPrime {K : Type*} [Field K] [NumberField K] {m : ℕ}
    {I J : (Ideal (𝓞 K))⁰} (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) :
    I * J ∈ mResidueIdeals K m ↔ I ∈ mResidueIdeals K m ∧ J ∈ mResidueIdeals K m := by
  simp only [mem_mResidueIdeals_iff, ← forall_and]; refine forall_congr' fun 𝔭 ↦ ?_
  rw [idealPrimeExp_mul]
  have hdisj : idealPrimeExp I 𝔭 = 0 ∨ idealPrimeExp J 𝔭 = 0 := by
    by_contra! hboth
    exact 𝔭.prime.not_isUnit (hIJ (dvd_iff_idealPrimeExp_ne_zero.mpr hboth.1)
      (dvd_iff_idealPrimeExp_ne_zero.mpr hboth.2))
  rcases hdisj with hI0 | hJ0
  · simp [hI0]
  · simp [hJ0]

variable (K : Type*) [Field K] [NumberField K]

/-- Bundled `TauCeti.EulerProductData` for the indicator function of `mResidueIdeals K m`. -/
noncomputable def mResidueEulerProductData (m : ℕ) : EulerProductData K where
  toIdealArithmeticFunction := fun I ↦ if I ∈ mResidueIdeals K m then 1 else 0
  isMultiplicative :=
    { map_one := by simp
      map_mul_of_isRelPrime := fun hIJ ↦ by
        simp only [mul_mem_mResidueIdeals_iff_of_isRelPrime hIJ]; split_ifs <;> simp_all }

@[simp] theorem toIdealArithmeticFunction_mResidueEulerProductData (m : ℕ) (I : (Ideal (𝓞 K))⁰) :
    (mResidueEulerProductData K m).toIdealArithmeticFunction I =
      if I ∈ mResidueIdeals K m then 1 else 0 := by simp [mResidueEulerProductData]
theorem mResidueEulerProductData_apply (m : ℕ) (I : (Ideal (𝓞 K))⁰) :
    mResidueEulerProductData K m I = if I ∈ mResidueIdeals K m then 1 else 0 :=
  toIdealArithmeticFunction_mResidueEulerProductData K m I

private theorem idealTerm_mResidue_inv (m : ℕ) (I : (Ideal (𝓞 K))⁰) :
    idealTerm K (mResidueEulerProductData K m).toIdealArithmeticFunction (1 / (m : ℂ)) I =
      ((if I ∈ mResidueIdeals K m then
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) else 0 : ℝ) : ℂ) := by
  by_cases hI : I ∈ mResidueIdeals K m
  · have hNpos : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 K)) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
    rw [ite_eq_left hI, idealTerm_def, toIdealArithmeticFunction_mResidueEulerProductData,
      ite_eq_left hI, one_div, ← Complex.cpow_neg,
      show (-(1 / (m : ℂ))) = ((-((1 : ℝ) / (m : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      show (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) = ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) : ℂ)
        by norm_cast, ← Complex.ofReal_cpow hNpos.le, neg_div]
  · rw [ite_eq_right hI, Complex.ofReal_zero, idealTerm_def,
      toIdealArithmeticFunction_mResidueEulerProductData, ite_eq_right hI, zero_div]

/-- For `1 ≤ m`, the ideal-indexed Dirichlet series of `mResidueEulerProductData K m` converges
absolutely at `s = 1 / m`. -/
theorem summable_idealTerm_mResidueEulerProductData {m : ℕ} (hm : 1 ≤ m) :
    Summable (idealTerm K (mResidueEulerProductData K m).toIdealArithmeticFunction
      (1 / (m : ℂ))) := by
  let f := (mResidueEulerProductData K m).toIdealArithmeticFunction
  have hf_nn : ∀ I : (Ideal (𝓞 K))⁰, 0 ≤ f I := fun I ↦ by
    dsimp only [f]; rw [toIdealArithmeticFunction_mResidueEulerProductData]; split_ifs <;> simp
  refine summable_idealTerm_of_nonneg K f hf_nn ?_
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖normCoeff K f k‖ =
      ∑ I ∈ idealsLE K (n : ℝ), (if I ∈ mResidueIdeals K m then (1 : ℝ) else 0) := fun n ↦ by
    have h1 := idealSummatory_eq_sum_Icc_normCoeff K f (n : ℝ)
    rw [idealSummatory_apply, Nat.floor_natCast] at h1
    have hcast : (∑ k ∈ Finset.Icc 1 n, normCoeff K f k) =
        ((∑ k ∈ Finset.Icc 1 n, ‖normCoeff K f k‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_normCoeff_eq_sum_norm_of_nonneg K f hf_nn, normCoeff_eq_sum_normFiber,
        Complex.ofReal_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp only [f]; rw [toIdealArithmeticFunction_mResidueEulerProductData]; split_ifs <;> simp
    have hlhs : (∑ I ∈ idealsLE K (n : ℝ), f I) =
        ((∑ I ∈ idealsLE K (n : ℝ), if I ∈ mResidueIdeals K m then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp only [f]; rw [toIdealArithmeticFunction_mResidueEulerProductData]; split_ifs <;> simp
    exact Complex.ofReal_injective (hcast.symm.trans (h1.symm.trans hlhs))
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖normCoeff K f k‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
    simp_rw [hsum_eq]
    exact (isBigO_card_mResidueIdeals_le K hm).comp_tendsto tendsto_natCast_atTop_atTop
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs_re : (1 / (m : ℂ)).re = (1 : ℝ) / (m : ℝ) := by
    rw [show (1 / (m : ℂ)) = (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  refine LSeriesSummable_of_sum_norm_bigO hO (by positivity) ?_
  rw [hs_re]; exact one_div_lt_one_div_of_lt hmpos (by linarith)

/-- For `1 ≤ m`, the series `∑_{I ∈ \mathcal{R}_m} N(I)^{-1/m}` is summable as an indicator series
over `(Ideal (𝓞 K))⁰`. -/
theorem summable_mResidueIdeals_rpow_neg_inv {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun I : (Ideal (𝓞 K))⁰ ↦ if I ∈ mResidueIdeals K m then
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) else 0) := by
  refine (summable_idealTerm_mResidueEulerProductData K hm).norm.congr fun I ↦ ?_
  have hnn : 0 ≤ if I ∈ mResidueIdeals K m then
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) else 0 := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_rfl
  rw [idealTerm_mResidue_inv, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Subtype summability of `N(I)^{-1/m}` over `I : mResidueIdeals K m` (`1 ≤ m`). -/
theorem summable_subtype_mResidueIdeals_rpow_neg_inv {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun I : mResidueIdeals K m ↦
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := by
  change Summable ((fun I : (Ideal (𝓞 K))⁰ ↦
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ∘ Subtype.val)
  rw [summable_subtype_iff_indicator]
  exact (summable_mResidueIdeals_rpow_neg_inv K hm).congr fun I ↦ by
    by_cases hI : I ∈ mResidueIdeals K m <;> simp [hI]

/-- Subtype summability of `N(I)^{-1/m}` over any filtered subset
`{I // I ∈ mResidueIdeals K m ∧ P I}` (`1 ≤ m`). -/
theorem summable_subtype_mResidueIdeals_and_rpow_neg_inv {m : ℕ} (hm : 1 ≤ m)
    (P : (Ideal (𝓞 K))⁰ → Prop) :
    Summable (fun I : {I : (Ideal (𝓞 K))⁰ // I ∈ mResidueIdeals K m ∧ P I} ↦
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := by
  let j : {I : (Ideal (𝓞 K))⁰ // I ∈ mResidueIdeals K m ∧ P I} → mResidueIdeals K m :=
    fun x ↦ ⟨x.1, x.2.1⟩
  exact (summable_subtype_mResidueIdeals_rpow_neg_inv K hm).comp_injective (i := j)
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : mResidueIdeals K m → _) h))

variable {K} in
private theorem eulerFactor_mResidueEulerProductData_inv {m : ℕ} (hm : 1 ≤ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) : (mResidueEulerProductData K m).eulerFactor 𝔭 (1 / (m : ℂ)) =
      ((1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  rw [EulerProductData.eulerFactor_eq_tsum]
  let S : Finset ℕ := insert 0 (Finset.Icc (m + 1) (2 * m - 1))
  have h0not : 0 ∉ Finset.Icc (m + 1) (2 * m - 1) := by rw [Finset.mem_Icc]; omega
  rw [tsum_eq_sum (s := S) fun e he ↦ ?_]
  · rw [Finset.sum_insert h0not, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
    congr 1
    · rw [HeightOneSpectrum.primeIdealPow_zero, idealTerm_mResidue_inv,
        ite_eq_left (one_mem_mResidueIdeals (K := K) m), Submonoid.coe_one, map_one, Nat.cast_one,
        Real.one_rpow, Complex.ofReal_one]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hmem : 𝔭.primeIdealPow i ∈ mResidueIdeals K m := by
        rw [mem_mResidueIdeals_iff]; intro 𝔮; by_cases h𝔮 : 𝔭 = 𝔮
        · subst h𝔮; rw [idealPrimeExp_primeIdealPow_self]; exact Or.inr ⟨hi1, hi2⟩
        · exact Or.inl (idealPrimeExp_primeIdealPow_of_ne h𝔮 i)
      rw [idealTerm_mResidue_inv, ite_eq_left hmem, HeightOneSpectrum.absNorm_primeIdealPow,
        Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring
  · have hnot : 𝔭.primeIdealPow e ∉ mResidueIdeals K m := fun hmem ↦ by
      have hself := (mem_mResidueIdeals_iff.mp hmem) 𝔭
      rw [idealPrimeExp_primeIdealPow_self] at hself
      exact he (by rw [Finset.mem_insert, Finset.mem_Icc]; exact hself)
    rw [idealTerm_mResidue_inv, ite_eq_right hnot, Complex.ofReal_zero]

/-- Analytic Euler-product identity for `mResidueIdeals K m` (`1 ≤ m`): the unrestricted product of
`1 + ∑_{i = m + 1}^{2m - 1} N(𝔭)^{-i/m}` over all height-one primes `𝔭` of `𝓞 K` converges to
`∑' I : mResidueIdeals K m, N(I)^{-1/m}`. -/
theorem hasProd_mResidueEulerFactor {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ 1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ)))
      (∑' I : mResidueIdeals K m,
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hs := summable_idealTerm_mResidueEulerProductData K hm
  have hprodC := (mResidueEulerProductData K m).hasProd_eulerFactor hs
  rw [LSeries_normCoeff K hs] at hprodC
  have htsumC : (∑' I : (Ideal (𝓞 K))⁰,
      idealTerm K (mResidueEulerProductData K m).toIdealArithmeticFunction (1 / (m : ℂ)) I) =
      ((∑' I : mResidueIdeals K m,
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
    rw [tsum_subtype (mResidueIdeals K m)
      (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))),
      Complex.ofReal_tsum]; refine tsum_congr fun I ↦ ?_
    rw [idealTerm_mResidue_inv]; by_cases hI : I ∈ mResidueIdeals K m <;> simp [hI]
  rw [htsumC] at hprodC; rw [HasProd, SummationFilter.unconditional_filter] at hprodC ⊢
  have hprodC' : Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
      ((∏ 𝔭 ∈ S, (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) : ℝ) : ℂ)) atTop
      (𝓝 ((∑' I : mResidueIdeals K m,
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) : ℝ) : ℂ)) := by
    refine hprodC.congr fun S ↦ ?_; rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ eulerFactor_mResidueEulerProductData_inv hm 𝔭
  have hre := (Complex.continuous_re.tendsto _).comp hprodC'
  rw [Complex.ofReal_re] at hre; exact hre.congr fun _ ↦ Complex.ofReal_re _

/-- Multipliability of the `m`-residue Euler factors over all height-one primes of `𝓞 K`
(`1 ≤ m`). -/
theorem multipliable_mResidueEulerFactor {m : ℕ} (hm : 1 ≤ m) :
    Multipliable (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ 1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) :=
  (hasProd_mResidueEulerFactor K hm).multipliable

/-- Equality between the `m`-residue Dirichlet sum `∑' I : mResidueIdeals K m, N(I)^{-1/m}` and its
Euler product over `HeightOneSpectrum (𝓞 K)` (`1 ≤ m`). -/
theorem tsum_mResidueIdeals_eq_tprod {m : ℕ} (hm : 1 ≤ m) :
    (∑' I : mResidueIdeals K m,
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =
      ∏' 𝔭 : HeightOneSpectrum (𝓞 K), (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) :=
  (hasProd_mResidueEulerFactor K hm).tprod_eq.symm

end EulerProduct
end Papers.arxiv_2610_12543
end
