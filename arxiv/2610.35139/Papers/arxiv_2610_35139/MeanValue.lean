module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs
public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.EulerProduct
public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Mertens
public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.PrimeCounting
public import Papers.arxiv_2610_35139.Preliminaries

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation

/-!
# Analytic Input Bridges and Weighted Mean-Value Theorems under Axiom A

This module connects Knopfmacher's Axiom A for the nonzero-ideal semigroup of a Dedekind domain `D`
(`Ring.HasFiniteQuotients D`) to the analytic prime-ideal hypotheses used in the weighted distortion
method, defines the weighted Euler product `H_{a, ρ}` and its squarefree Dirichlet-convolution
partner `h`, and proves the general and critical (`ρ = 1`) weighted mean-value theorems on ideals
along with their norm-dependent `idealWeightOfFun` specializations.

## Main declarations

- **Axiom A analytic input bridges**: `Papers.arxiv_2610_35139.hasMertensUpper_of_isAxiomA`,
  `Papers.arxiv_2610_35139.hasPrimeIdealUpper_of_isAxiomA`,
  `Papers.arxiv_2610_35139.axiomA_analytic`,
  `Papers.arxiv_2610_35139.axiomA_analytic_critical`,
  `Papers.arxiv_2610_35139.axiomA_analytic_subcritical`,
  `Papers.arxiv_2610_35139.hasMertensUpper_int`,
  `Papers.arxiv_2610_35139.hasPrimeIdealUpper_int`,
  `Papers.arxiv_2610_35139.hasMertensUpper_ringOfIntegers`,
  `Papers.arxiv_2610_35139.hasPrimeIdealUpper_ringOfIntegers`.
- **Weighted Euler product `H_{a, ρ}` and squarefree prime weight `h`**:
  `Papers.arxiv_2610_35139.weightedEulerProduct`,
  `Papers.arxiv_2610_35139.weightedEulerProduct_def`,
  `Papers.arxiv_2610_35139.weightedEulerProduct_one`,
  `Papers.arxiv_2610_35139.weightedEulerProduct_zero`,
  `Papers.arxiv_2610_35139.multipliable_weightedEulerProduct`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_def`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_of_squarefree`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_of_not_squarefree`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_one`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_primeIdealPow_one`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_primeIdealPow_of_two_le`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_mul_of_isRelPrime`,
  `Papers.arxiv_2610_35139.idealPrimeFactors_prod_primeIdealPow_one`,
  `Papers.arxiv_2610_35139.squarefree_prod_primeIdealPow_one`,
  `Papers.arxiv_2610_35139.prod_primeIdealPow_one_idealPrimeFactors`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_eq_prod_primeIdealPow_one`,
  `Papers.arxiv_2610_35139.squarefreePrimeWeight_nonneg`,
  `Papers.arxiv_2610_35139.idealMultWeight_eq_sum_squarefreePrimeWeight`,
  `Papers.arxiv_2610_35139.hasSum_squarefreePrimeWeight_div_rpow`,
  `Papers.arxiv_2610_35139.summable_squarefreePrimeWeight_div_rpow`,
  `Papers.arxiv_2610_35139.tsum_squarefreePrimeWeight_div_rpow`,
  `Papers.arxiv_2610_35139.one_le_weightedEulerProduct`,
  `Papers.arxiv_2610_35139.weightedEulerProduct_pos`.
- **Weighted mean-value theorems on ideals**: `Papers.arxiv_2610_35139.mem_idealsLE_sdiff`,
  `Papers.arxiv_2610_35139.sum_idealsLE_idealMultWeight_eq`,
  `Papers.arxiv_2610_35139.tendsto_idealSummatory_idealMultWeight_div_rpow`,
  `Papers.arxiv_2610_35139.idealSummatory_idealMultWeight_sub_isLittleO`,
  `Papers.arxiv_2610_35139.tendsto_sum_Ioc_idealMultWeight_div_rpow`,
  `Papers.arxiv_2610_35139.tendsto_idealSummatory_idealMultWeight_div_of_one`,
  `Papers.arxiv_2610_35139.idealSummatory_idealMultWeight_sub_isLittleO_of_one`,
  `Papers.arxiv_2610_35139.tendsto_sum_Ioc_idealMultWeight_div_of_one`,
  `Papers.arxiv_2610_35139.tendsto_idealSummatory_idealWeightOfFun_div_rpow`,
  `Papers.arxiv_2610_35139.idealSummatory_idealWeightOfFun_sub_isLittleO`,
  `Papers.arxiv_2610_35139.tendsto_sum_Ioc_idealWeightOfFun_div_rpow`,
  `Papers.arxiv_2610_35139.idealSummatory_idealWeightOfFun_sub_isLittleO_of_one`,
  `Papers.arxiv_2610_35139.tendsto_sum_Ioc_idealWeightOfFun_div_of_one`.

## Source correspondence

- `arXiv:2610.35139`:
  - Section 1:
    `idealSummatory_idealMultWeight_sub_isLittleO_of_one`,
    `tendsto_sum_Ioc_idealMultWeight_div_of_one`.
  - Section 2.1 (`\label{prop:AxiomAanalytic}`, `\eqref{eq:abstractPNT}`,
    `\eqref{eq:AxiomAMertensRho}`, `\eqref{eq:subcriticalPrimeSum}`,
    `\eqref{eq:subcriticalPrimeTail}`):
    `hasMertensUpper_of_isAxiomA`, `hasPrimeIdealUpper_of_isAxiomA`, `axiomA_analytic`,
    `axiomA_analytic_critical`, `axiomA_analytic_subcritical`, `hasMertensUpper_int`,
    `hasPrimeIdealUpper_int`, `hasMertensUpper_ringOfIntegers`,
    `hasPrimeIdealUpper_ringOfIntegers`.
  - Section 5.1 (`\label{cor:AxiomACritical}` analytic verification):
    `hasMertensUpper_of_isAxiomA`, `hasPrimeIdealUpper_of_isAxiomA`, `axiomA_analytic_critical`.
  - Section 5.2 (`\eqref{eq:Harho}`, `\eqref{eq:meanValueRho}`,
    `\eqref{eq:harmonicRho}`, `\eqref{eq:convolutionRho}`, `\eqref{eq:HaSeriesRho}`):
    `weightedEulerProduct`, `squarefreePrimeWeight`,
    `idealMultWeight_eq_sum_squarefreePrimeWeight`, `hasSum_squarefreePrimeWeight_div_rpow`,
    `tendsto_idealSummatory_idealMultWeight_div_rpow`,
    `idealSummatory_idealMultWeight_sub_isLittleO`, `tendsto_sum_Ioc_idealMultWeight_div_rpow`,
    and the `idealWeightOfFun` specializations for Section 5.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain PaperLib.IsDedekindDomain

open Asymptotics Filter MeasureTheory
open scoped nonZeroDivisors NumberField Topology

/-! ### Axiom A analytic input bridges -/

section AxiomAAnalyticInput

section General

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Axiom A with critical exponent `1` implies the Mertens-type prime-reciprocal upper bound
`HasMertensUpper D`. -/
theorem hasMertensUpper_of_isAxiomA (hA : IsAxiomA D 1) : HasMertensUpper D :=
  (hasMertensUpper_iff D).mpr hA.exists_primeSummatory_inv_le_log_log_add_of_one

/-- Axiom A with critical exponent `1` implies the Chebyshev-type prime-ideal upper bound
`HasPrimeIdealUpper D`. -/
theorem hasPrimeIdealUpper_of_isAxiomA (hA : IsAxiomA D 1) : HasPrimeIdealUpper D :=
  (hasPrimeIdealUpper_iff D).mpr hA.primeCount_isBigO_div_log_of_one

/-- Abstract prime-counting asymptotic and generalized Mertens formula under Axiom A with exponent
`ρ > 0`: `primeCount D x ~ x ^ ρ / (ρ * Real.log x)` and there exists a constant `C` such that
`∑ P ∈ primesLE D x, ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹ = Real.log (Real.log x) + C +
O((Real.log x)⁻¹)`. -/
theorem axiomA_analytic {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ((fun x : ℝ ↦ (primeCount D x : ℝ)) ~[Filter.atTop] fun x ↦ x ^ ρ / (ρ * Real.log x)) ∧
      ∃ C : ℝ,
        (fun x : ℝ ↦
          ∑ P ∈ primesLE D x, ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹ -
            Real.log (Real.log x) - C) =O[Filter.atTop] fun x ↦ (Real.log x)⁻¹ :=
  ⟨hA.primeCount_isEquivalent, mertensConstantRho D ρ, by
    simpa only [primeSummatory_apply] using hA.isBigO_primeSummatory_inv_rpow_sub_log_log⟩

/-- Under Axiom A with critical exponent `1`, both analytic prime-ideal hypotheses
`HasMertensUpper D` and `HasPrimeIdealUpper D` hold simultaneously. -/
theorem axiomA_analytic_critical (hA : IsAxiomA D 1) :
    HasMertensUpper D ∧ HasPrimeIdealUpper D :=
  ⟨hasMertensUpper_of_isAxiomA hA, hasPrimeIdealUpper_of_isAxiomA hA⟩

/-- Under Axiom A with subcritical exponent `0 < ρ < 1`, the prime-reciprocal series
`∑' P, (Ideal.absNorm P.asIdeal : ℝ)⁻¹` converges and its tail above `X` satisfies
`O(X ^ (ρ - 1) / Real.log X)`. -/
theorem axiomA_analytic_subcritical {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    Summable (fun P : HeightOneSpectrum D ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) ∧
      (fun X : ℝ ↦ ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
        (Ideal.absNorm (P : HeightOneSpectrum D).asIdeal : ℝ)⁻¹) =O[Filter.atTop]
          fun X ↦ X ^ (ρ - 1) / Real.log X :=
  ⟨hA.summable_inv_absNorm_of_lt_one hρ1, hA.tsum_tail_inv_absNorm_isBigO_of_lt_one hρ1⟩

end General

section Witnesses

/-- Concrete witness: the ring of rational integers `ℤ` satisfies `HasMertensUpper`. -/
theorem hasMertensUpper_int : HasMertensUpper ℤ :=
  hasMertensUpper_of_isAxiomA isAxiomA_int

/-- Concrete witness: the ring of rational integers `ℤ` satisfies `HasPrimeIdealUpper`. -/
theorem hasPrimeIdealUpper_int : HasPrimeIdealUpper ℤ :=
  hasPrimeIdealUpper_of_isAxiomA isAxiomA_int

/-- Concrete witness: the ring of integers `𝓞 K` of any number field `K` satisfies
`HasMertensUpper`. -/
theorem hasMertensUpper_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    HasMertensUpper (𝓞 K) :=
  hasMertensUpper_of_isAxiomA (isAxiomA_ringOfIntegers K)

/-- Concrete witness: the ring of integers `𝓞 K` of any number field `K` satisfies
`HasPrimeIdealUpper`. -/
theorem hasPrimeIdealUpper_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    HasPrimeIdealUpper (𝓞 K) :=
  hasPrimeIdealUpper_of_isAxiomA (isAxiomA_ringOfIntegers K)

end Witnesses

end AxiomAAnalyticInput

/-! ### Weighted Euler product `H_{a, ρ}` and squarefree prime weight `h` -/

section WeightedEulerProduct

section EulerProductDefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D]

/-- The weighted Euler product `H_{a, ρ} = ∏' P, (1 + a P / N(P) ^ ρ)` over height-one prime
ideals of `D`. -/
noncomputable def weightedEulerProduct (a : HeightOneSpectrum D → ℝ) (ρ : ℝ) : ℝ :=
  ∏' P : HeightOneSpectrum D, (1 + a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ)

/-- Definitional equality for `Papers.arxiv_2610_35139.weightedEulerProduct`. -/
theorem weightedEulerProduct_def (a : HeightOneSpectrum D → ℝ) (ρ : ℝ) :
    weightedEulerProduct D a ρ =
      ∏' P : HeightOneSpectrum D, (1 + a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :=
  rfl

/-- Evaluation of `weightedEulerProduct` at critical exponent `ρ = 1`. -/
theorem weightedEulerProduct_one (a : HeightOneSpectrum D → ℝ) :
    weightedEulerProduct D a 1 =
      ∏' P : HeightOneSpectrum D, (1 + a P / (Ideal.absNorm P.asIdeal : ℝ)) := by
  simp [weightedEulerProduct_def]

/-- At the zero prime-weight function, `weightedEulerProduct` equals `1`. -/
@[simp]
theorem weightedEulerProduct_zero (ρ : ℝ) : weightedEulerProduct D 0 ρ = 1 := by
  simp [weightedEulerProduct_def]

end EulerProductDefs

section SquarefreePrimeWeight

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- Summability of `a P / N(P) ^ ρ` over height-one primes implies convergence (`Multipliable`) of
the Euler factors `1 + a P / N(P) ^ ρ` defining `weightedEulerProduct D a ρ`. -/
theorem multipliable_weightedEulerProduct {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    Multipliable fun P : HeightOneSpectrum D ↦ 1 + a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ :=
  Real.multipliable_one_add_of_summable ha_sum

/-- The squarefree prime-product auxiliary weight `h` on nonzero ideals of `D`: equal to
`∏ P ∈ idealPrimeFactors I, a P` when `(I : Ideal D)` is squarefree, and `0` otherwise. -/
noncomputable def squarefreePrimeWeight (a : HeightOneSpectrum D → ℝ) (I : (Ideal D)⁰) : ℝ := by
  classical
  exact if Squarefree (I : Ideal D) then ∏ P ∈ idealPrimeFactors I, a P else 0

/-- Definitional equality for `Papers.arxiv_2610_35139.squarefreePrimeWeight`. -/
theorem squarefreePrimeWeight_def (a : HeightOneSpectrum D → ℝ) (I : (Ideal D)⁰) :
    squarefreePrimeWeight a I = by
      classical
      exact if Squarefree (I : Ideal D) then ∏ P ∈ idealPrimeFactors I, a P else 0 :=
  rfl

/-- On a squarefree nonzero ideal `I`, `squarefreePrimeWeight a I` is the product of `a P` over
`P ∈ idealPrimeFactors I`. -/
theorem squarefreePrimeWeight_of_squarefree (a : HeightOneSpectrum D → ℝ) {I : (Ideal D)⁰}
    (hI : Squarefree (I : Ideal D)) :
    squarefreePrimeWeight a I = ∏ P ∈ idealPrimeFactors I, a P := by
  classical
  rw [squarefreePrimeWeight_def, ite_eq_left hI]

/-- Away from squarefree ideals, `squarefreePrimeWeight` vanishes. -/
@[simp]
theorem squarefreePrimeWeight_of_not_squarefree (a : HeightOneSpectrum D → ℝ) {I : (Ideal D)⁰}
    (hI : ¬ Squarefree (I : Ideal D)) :
    squarefreePrimeWeight a I = 0 := by
  classical
  rw [squarefreePrimeWeight_def, ite_eq_right hI]

/-- At the unit ideal, `squarefreePrimeWeight` equals `1`. -/
@[simp]
theorem squarefreePrimeWeight_one (a : HeightOneSpectrum D → ℝ) :
    squarefreePrimeWeight a (1 : (Ideal D)⁰) = 1 := by
  rw [squarefreePrimeWeight_of_squarefree a (by simp), idealPrimeFactors_one, Finset.prod_empty]

/-- At a height-one prime `P`, `squarefreePrimeWeight a (P.primeIdealPow 1) = a P`. -/
theorem squarefreePrimeWeight_primeIdealPow_one (a : HeightOneSpectrum D → ℝ)
    (P : HeightOneSpectrum D) :
    squarefreePrimeWeight a (P.primeIdealPow 1) = a P := by
  have hsq : Squarefree ((P.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) := by
    rw [HeightOneSpectrum.coe_primeIdealPow, pow_one]
    exact P.prime.irreducible.squarefree
  rw [squarefreePrimeWeight_of_squarefree a hsq, idealPrimeFactors_primeIdealPow P zero_lt_one,
    Finset.prod_singleton]

/-- On higher prime powers `P ^ r` (`r ≥ 2`), `squarefreePrimeWeight` vanishes. -/
theorem squarefreePrimeWeight_primeIdealPow_of_two_le (a : HeightOneSpectrum D → ℝ)
    (P : HeightOneSpectrum D) {r : ℕ} (hr : 2 ≤ r) :
    squarefreePrimeWeight a (P.primeIdealPow r) = 0 := by
  refine squarefreePrimeWeight_of_not_squarefree a fun hsq ↦ ?_
  rw [HeightOneSpectrum.coe_primeIdealPow] at hsq
  rcases hsq.eq_zero_or_one_of_pow_of_not_isUnit P.prime.not_isUnit with rfl | rfl <;> omega

/-- Multiplicativity of `squarefreePrimeWeight` on relatively prime nonzero ideals. -/
theorem squarefreePrimeWeight_mul_of_isRelPrime (a : HeightOneSpectrum D → ℝ) {I J : (Ideal D)⁰}
    (hIJ : IsRelPrime (I : Ideal D) (J : Ideal D)) :
    squarefreePrimeWeight a (I * J) = squarefreePrimeWeight a I * squarefreePrimeWeight a J := by
  classical
  by_cases hI : Squarefree (I : Ideal D)
  · by_cases hJ : Squarefree (J : Ideal D)
    · have hIJsq : Squarefree ((I * J : (Ideal D)⁰) : Ideal D) := by
        rw [Submonoid.coe_mul]
        exact squarefree_mul_iff.mpr ⟨hIJ, hI, hJ⟩
      obtain ⟨hdisj, hunion⟩ := idealPrimeFactors_mul_of_isRelPrime hIJ
      rw [squarefreePrimeWeight_of_squarefree a hIJsq, squarefreePrimeWeight_of_squarefree a hI,
        squarefreePrimeWeight_of_squarefree a hJ, hunion, Finset.prod_union hdisj]
    · have hnot : ¬ Squarefree ((I * J : (Ideal D)⁰) : Ideal D) := by
        rw [Submonoid.coe_mul]
        exact mt Squarefree.of_mul_right hJ
      rw [squarefreePrimeWeight_of_not_squarefree a hnot,
        squarefreePrimeWeight_of_not_squarefree a hJ, mul_zero]
  · have hnot : ¬ Squarefree ((I * J : (Ideal D)⁰) : Ideal D) := by
      rw [Submonoid.coe_mul]
      exact mt Squarefree.of_mul_left hI
    rw [squarefreePrimeWeight_of_not_squarefree a hnot,
      squarefreePrimeWeight_of_not_squarefree a hI, zero_mul]

/-- If `a P ≥ 0` for every height-one prime `P`, then `squarefreePrimeWeight a I ≥ 0` for every
nonzero ideal `I`. -/
theorem squarefreePrimeWeight_nonneg {a : HeightOneSpectrum D → ℝ} (ha : ∀ P, 0 ≤ a P)
    (I : (Ideal D)⁰) :
    0 ≤ squarefreePrimeWeight a I := by
  classical
  rw [squarefreePrimeWeight_def]
  split_ifs
  · exact Finset.prod_nonneg fun P _ ↦ ha P
  · exact le_rfl

private theorem isRelPrime_asIdeal_of_ne {P Q : HeightOneSpectrum D} (hPQ : P ≠ Q) :
    IsRelPrime P.asIdeal Q.asIdeal :=
  (Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa using hPQ)).isRelPrime
    (Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨1, (pow_one _).symm⟩)

/-- The prime factors of the product of distinct height-one primes over `s` recover `s`. -/
@[simp]
theorem idealPrimeFactors_prod_primeIdealPow_one (s : Finset (HeightOneSpectrum D)) :
    idealPrimeFactors (∏ P ∈ s, P.primeIdealPow 1) = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    rw [Finset.prod_insert hPs, idealPrimeFactors_mul,
      idealPrimeFactors_primeIdealPow P zero_lt_one, ih, Finset.singleton_union]

/-- Every finite product of distinct height-one primes is squarefree. -/
theorem squarefree_prod_primeIdealPow_one (s : Finset (HeightOneSpectrum D)) :
    Squarefree ((∏ P ∈ s, P.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) := by
  have hcoe : ((∏ P ∈ s, P.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) = ∏ P ∈ s, P.asIdeal := by
    rw [Submonoid.coe_finsetProd]
    exact Finset.prod_congr rfl fun P _ ↦ by rw [HeightOneSpectrum.coe_primeIdealPow, pow_one]
  rw [hcoe]
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun P _ Q _ hPQ ↦ isRelPrime_asIdeal_of_ne hPQ)
    (fun P _ ↦ P.prime.irreducible.squarefree)

/-- Every squarefree nonzero ideal equals the product of the height-one primes in its prime
support. -/
theorem prod_primeIdealPow_one_idealPrimeFactors {I : (Ideal D)⁰}
    (hI : Squarefree (I : Ideal D)) :
    ∏ P ∈ idealPrimeFactors I, P.primeIdealPow 1 = I := by
  classical
  obtain ⟨S, e, hfac⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  have hIeq : I = ∏ P ∈ S, P.primeIdealPow (e P) := by
    refine Subtype.ext ?_
    rw [hfac, Submonoid.coe_finsetProd]
    exact Finset.prod_congr rfl fun P _ ↦ (HeightOneSpectrum.coe_primeIdealPow P (e P)).symm
  have he01 : ∀ P ∈ S, e P = 0 ∨ e P = 1 := by
    intro P hP
    have hdvd : P.asIdeal ^ e P ∣ (I : Ideal D) := by
      rw [hfac]
      exact Finset.dvd_prod_of_mem (fun Q ↦ Q.asIdeal ^ e Q) hP
    exact (hI.squarefree_of_dvd hdvd).eq_zero_or_one_of_pow_of_not_isUnit P.prime.not_isUnit
  set S₁ : Finset (HeightOneSpectrum D) := S.filter (fun P ↦ e P = 1)
  have hIS₁ : I = ∏ P ∈ S₁, P.primeIdealPow 1 := by
    rw [hIeq, ← Finset.prod_filter_mul_prod_filter_not S (fun P ↦ e P = 1)]
    have hleft : ∏ P ∈ S₁, P.primeIdealPow (e P) = ∏ P ∈ S₁, P.primeIdealPow 1 :=
      Finset.prod_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    have hright : ∏ P ∈ S.filter (fun P ↦ ¬ e P = 1), P.primeIdealPow (e P) = 1 := by
      refine Finset.prod_eq_one fun P hP ↦ ?_
      obtain ⟨hPS, hne1⟩ := Finset.mem_filter.mp hP
      rcases he01 P hPS with h0 | h1
      · rw [h0, HeightOneSpectrum.primeIdealPow_zero]
      · exact absurd h1 hne1
    rw [hleft, hright, mul_one]
  rw [hIS₁, idealPrimeFactors_prod_primeIdealPow_one]

/-- Evaluating `squarefreePrimeWeight a` on `∏ P ∈ s, P.primeIdealPow 1` yields `∏ P ∈ s, a P`. -/
theorem squarefreePrimeWeight_eq_prod_primeIdealPow_one (a : HeightOneSpectrum D → ℝ)
    (s : Finset (HeightOneSpectrum D)) :
    squarefreePrimeWeight a (∏ P ∈ s, P.primeIdealPow 1) = ∏ P ∈ s, a P := by
  rw [squarefreePrimeWeight_of_squarefree a (squarefree_prod_primeIdealPow_one s),
    idealPrimeFactors_prod_primeIdealPow_one]

private theorem prod_primeIdealPow_one_dvd_of_subset {I : (Ideal D)⁰}
    {s : Finset (HeightOneSpectrum D)} (hs : s ⊆ idealPrimeFactors I) :
    ((∏ P ∈ s, P.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) ∣ (I : Ideal D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    have hPI : P.asIdeal ∣ (I : Ideal D) :=
      mem_idealPrimeFactors_iff.mp (hs (Finset.mem_insert_self P s))
    have hsI : ((∏ Q ∈ s, Q.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) ∣ (I : Ideal D) :=
      ih ((Finset.subset_insert P s).trans hs)
    have hrel : IsRelPrime P.asIdeal ((∏ Q ∈ s, Q.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) := by
      rw [Submonoid.coe_finsetProd]
      refine IsRelPrime.prod_right fun Q hQ ↦ ?_
      rw [HeightOneSpectrum.coe_primeIdealPow, pow_one]
      exact isRelPrime_asIdeal_of_ne fun h ↦ hPs (h ▸ hQ)
    rw [Finset.prod_insert hPs, Submonoid.coe_mul, HeightOneSpectrum.coe_primeIdealPow, pow_one]
    exact hrel.mul_dvd hPI hsI

/-- **Dirichlet convolution identity `μ_a = 1 * h`**: for every nonzero ideal `I`,
`idealMultWeight a I` is the sum of `squarefreePrimeWeight a p.1` over factorizations
`p.1 * p.2 = I` in `idealDivisorsAntidiagonal I`. -/
theorem idealMultWeight_eq_sum_squarefreePrimeWeight (a : HeightOneSpectrum D → ℝ)
    (I : (Ideal D)⁰) :
    idealMultWeight a I =
      ∑ p ∈ idealDivisorsAntidiagonal I, squarefreePrimeWeight a p.1 := by
  classical
  rw [idealMultWeight_def, Finset.prod_one_add]
  have hfilt :
      ∑ p ∈ idealDivisorsAntidiagonal I, squarefreePrimeWeight a p.1 =
        ∑ p ∈ (idealDivisorsAntidiagonal I).filter
          (fun p : (Ideal D)⁰ × (Ideal D)⁰ ↦ Squarefree (p.1 : Ideal D)),
          squarefreePrimeWeight a p.1 := by
    refine (Finset.sum_filter_of_ne fun p _ hne ↦ ?_).symm
    by_contra hnot
    exact hne (squarefreePrimeWeight_of_not_squarefree a hnot)
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ ↦ idealPrimeFactors p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_powerset]
    exact idealPrimeFactors_subset_of_dvd
      (fst_dvd_of_mem_idealDivisorsAntidiagonal (Finset.mem_filter.mp hp).1)
  · intro p hp q hq heq
    have hp_sq : Squarefree (p.1 : Ideal D) := (Finset.mem_filter.mp hp).2
    have hq_sq : Squarefree (q.1 : Ideal D) := (Finset.mem_filter.mp hq).2
    have h1 : p.1 = q.1 := by
      rw [← prod_primeIdealPow_one_idealPrimeFactors hp_sq,
        ← prod_primeIdealPow_one_idealPrimeFactors hq_sq, heq]
    have hp_mul : p.1 * p.2 = I := mem_idealDivisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1
    have hq_mul : q.1 * q.2 = I := mem_idealDivisorsAntidiagonal.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext h1 (mul_left_cancel (a := p.1) (by rw [hp_mul, ← hq_mul, h1]))
  · intro s hs
    obtain ⟨C₀, hC₀⟩ := prod_primeIdealPow_one_dvd_of_subset (Finset.mem_powerset.mp hs)
    have hC₀_ne : C₀ ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero I (by simp [hC₀, h0])
    let C : (Ideal D)⁰ := ⟨C₀, mem_nonZeroDivisors_of_ne_zero hC₀_ne⟩
    refine ⟨(∏ P ∈ s, P.primeIdealPow 1, C), ?_, idealPrimeFactors_prod_primeIdealPow_one s⟩
    rw [Finset.mem_filter, mem_idealDivisorsAntidiagonal]
    exact ⟨Subtype.ext hC₀.symm, squarefree_prod_primeIdealPow_one s⟩
  · intro p hp
    exact squarefreePrimeWeight_of_squarefree a (Finset.mem_filter.mp hp).2

private theorem rpow_prod_natCast {ι : Type*} (s : Finset ι) (f : ι → ℕ) (ρ : ℝ) :
    ((∏ i ∈ s, f i : ℕ) : ℝ) ^ ρ = ∏ i ∈ s, (f i : ℝ) ^ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

/-- **Dirichlet series expansion of `weightedEulerProduct`**: for nonnegative prime weights `a`
with `a P / N(P) ^ ρ` summable, the ideal series `squarefreePrimeWeight a I / N(I) ^ ρ` has sum
`weightedEulerProduct D a ρ`. -/
theorem hasSum_squarefreePrimeWeight_div_rpow {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    HasSum (fun I : (Ideal D)⁰ ↦
        squarefreePrimeWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ)
      (weightedEulerProduct D a ρ) := by
  let f : HeightOneSpectrum D → ℝ := fun P ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ
  have hf_nn : ∀ P, 0 ≤ f P := fun P ↦
    div_nonneg (ha_nonneg P) (Real.rpow_nonneg (Nat.cast_nonneg _) ρ)
  have hprod_sum : Summable (fun s : Finset (HeightOneSpectrum D) ↦ ∏ P ∈ s, f P) :=
    summable_finsetProd_of_summable_nonneg hf_nn ha_sum
  have hfinset : HasSum (fun s : Finset (HeightOneSpectrum D) ↦ ∏ P ∈ s, f P)
      (weightedEulerProduct D a ρ) := by
    rw [weightedEulerProduct_def, show (∏' P, (1 + f P)) = ∑' s, ∏ P ∈ s, f P from
      tprod_one_add hprod_sum]
    exact hprod_sum.hasSum
  let φ : Finset (HeightOneSpectrum D) → (Ideal D)⁰ := fun s ↦ ∏ P ∈ s, P.primeIdealPow 1
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective idealPrimeFactors_prod_primeIdealPow_one
  let g : (Ideal D)⁰ → ℝ := fun I ↦
    squarefreePrimeWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ
  have hg_zero : ∀ I : (Ideal D)⁰, I ∉ Set.range φ → g I = 0 := by
    intro I hI
    have hnot : ¬ Squarefree (I : Ideal D) := fun hsq ↦
      hI ⟨idealPrimeFactors I, prod_primeIdealPow_one_idealPrimeFactors hsq⟩
    simp only [g, squarefreePrimeWeight_of_not_squarefree a hnot, zero_div]
  refine (hφ_inj.hasSum_iff hg_zero).mp (hfinset.congr_fun fun s ↦ ?_)
  dsimp only [Function.comp_apply, g, φ, f]
  have hnorm : Ideal.absNorm ((∏ P ∈ s, P.primeIdealPow 1 : (Ideal D)⁰) : Ideal D) =
      ∏ P ∈ s, Ideal.absNorm P.asIdeal := by
    rw [Submonoid.coe_finsetProd, map_prod]
    exact Finset.prod_congr rfl fun P _ ↦ by rw [HeightOneSpectrum.coe_primeIdealPow, pow_one]
  rw [squarefreePrimeWeight_eq_prod_primeIdealPow_one, hnorm, rpow_prod_natCast,
    Finset.prod_div_distrib]

/-- Under `0 ≤ a P` and summability of `a P / N(P) ^ ρ`, `squarefreePrimeWeight a I / N(I) ^ ρ` is
summable over all nonzero ideals `I`. -/
theorem summable_squarefreePrimeWeight_div_rpow {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    Summable fun I : (Ideal D)⁰ ↦
      squarefreePrimeWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ :=
  (hasSum_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum).summable

/-- Under `0 ≤ a P` and summability of `a P / N(P) ^ ρ`, the `tsum` of
`squarefreePrimeWeight a I / N(I) ^ ρ` over `(Ideal D)⁰` equals `weightedEulerProduct D a ρ`. -/
theorem tsum_squarefreePrimeWeight_div_rpow {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    (∑' I : (Ideal D)⁰, squarefreePrimeWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ) =
      weightedEulerProduct D a ρ :=
  (hasSum_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum).tsum_eq

/-- If `a P ≥ 0` for every height-one prime `P` and `a P / N(P) ^ ρ` is summable, then
`1 ≤ weightedEulerProduct D a ρ`. -/
theorem one_le_weightedEulerProduct {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    1 ≤ weightedEulerProduct D a ρ := by
  have hsum := summable_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum
  rw [← tsum_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum]
  have h1 : (1 : ℝ) = ∑ I ∈ ({1} : Finset ((Ideal D)⁰)),
      squarefreePrimeWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ := by
    simp
  rw [h1]
  exact hsum.sum_le_tsum {1} fun I _ ↦
    div_nonneg (squarefreePrimeWeight_nonneg ha_nonneg I) (Real.rpow_nonneg (Nat.cast_nonneg _) ρ)

/-- If `a P ≥ 0` for every height-one prime `P` and `a P / N(P) ^ ρ` is summable, then
`weightedEulerProduct D a ρ` is strictly positive. -/
theorem weightedEulerProduct_pos {a : HeightOneSpectrum D → ℝ} {ρ : ℝ}
    (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    0 < weightedEulerProduct D a ρ :=
  zero_lt_one.trans_le (one_le_weightedEulerProduct ha_nonneg ha_sum)

end SquarefreePrimeWeight

end WeightedEulerProduct

/-! ### Weighted mean-value theorems under Axiom A -/

section WeightedMeanValue

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Membership characterization for the half-open norm shell `idealsLE D y \ idealsLE D x`: a
nonzero ideal `I` belongs to `idealsLE D y \ idealsLE D x` iff `x < N(I) ≤ y`. -/
theorem mem_idealsLE_sdiff {x y : ℝ} {I : (Ideal D)⁰} :
    I ∈ idealsLE D y \ idealsLE D x ↔
      x < (Ideal.absNorm (I : Ideal D) : ℝ) ∧ (Ideal.absNorm (I : Ideal D) : ℝ) ≤ y := by
  rw [Finset.mem_sdiff, mem_idealsLE, mem_idealsLE, not_le, and_comm]

/-- **Dirichlet hyperbola identity for `idealMultWeight`**: summing `μ_a(I)` over `N(I) ≤ x` and
interchanging summation via `μ_a = 1 * h` yields `∑_{N(d) ≤ x} h(d) · N_D(x / N(d))`. -/
theorem sum_idealsLE_idealMultWeight_eq (a : HeightOneSpectrum D → ℝ) (x : ℝ) :
    ∑ I ∈ idealsLE D x, idealMultWeight a I =
      ∑ d ∈ idealsLE D x,
        squarefreePrimeWeight a d * (idealCount D (x / Ideal.absNorm (d : Ideal D)) : ℝ) := by
  classical
  have h1 :
      ∑ I ∈ idealsLE D x, idealMultWeight a I =
        ∑ y ∈ (idealsLE D x).sigma idealDivisorsAntidiagonal, squarefreePrimeWeight a y.2.1 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun I _ ↦ idealMultWeight_eq_sum_squarefreePrimeWeight a I
  have h2 :
      ∑ d ∈ idealsLE D x,
          squarefreePrimeWeight a d * (idealCount D (x / Ideal.absNorm (d : Ideal D)) : ℝ) =
        ∑ z ∈ (idealsLE D x).sigma (fun d ↦ idealsLE D (x / Ideal.absNorm (d : Ideal D))),
          squarefreePrimeWeight a z.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [idealCount_def]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, h2]
  refine Finset.sum_bij (fun y _ ↦ ⟨y.2.1, y.2.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨I, ⟨d, c⟩⟩ hy
    rw [Finset.mem_sigma, mem_idealsLE, mem_idealDivisorsAntidiagonal] at hy
    dsimp only at hy
    have hdpos : (0 : ℝ) < Ideal.absNorm (d : Ideal D) :=
      zero_lt_one.trans_le (one_le_absNorm_real d)
    have hmul : (Ideal.absNorm (d : Ideal D) : ℝ) * Ideal.absNorm (c : Ideal D) =
        Ideal.absNorm (I : Ideal D) := by
      rw [← hy.2, Submonoid.coe_mul, map_mul, Nat.cast_mul]
    rw [Finset.mem_sigma, mem_idealsLE, mem_idealsLE, le_div_iff₀ hdpos, mul_comm]
    refine ⟨?_, hmul.symm ▸ hy.1⟩
    calc (Ideal.absNorm (d : Ideal D) : ℝ)
        ≤ (Ideal.absNorm (d : Ideal D) : ℝ) * Ideal.absNorm (c : Ideal D) :=
          le_mul_of_one_le_right hdpos.le (one_le_absNorm_real c)
      _ = Ideal.absNorm (I : Ideal D) := hmul
      _ ≤ x := hy.1
  · rintro ⟨I₁, ⟨d₁, c₁⟩⟩ hy₁ ⟨I₂, ⟨d₂, c₂⟩⟩ hy₂ heq
    rw [Finset.mem_sigma, mem_idealDivisorsAntidiagonal] at hy₁ hy₂
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    have hc : c₁ = c₂ := by simpa [hd] using congrArg Sigma.snd heq
    subst hd hc
    cases hy₁.2.symm.trans hy₂.2
    rfl
  · rintro ⟨d, c⟩ hz
    rw [Finset.mem_sigma, mem_idealsLE, mem_idealsLE] at hz
    have hdpos : (0 : ℝ) < Ideal.absNorm (d : Ideal D) :=
      zero_lt_one.trans_le (one_le_absNorm_real d)
    refine ⟨⟨d * c, (d, c)⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, mem_idealsLE, mem_idealDivisorsAntidiagonal]
    exact ⟨by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm, ← le_div_iff₀ hdpos];
                exact hz.2, rfl⟩

private theorem exists_idealCount_div_rpow_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ B ≥ 0, ∀ y > (0 : ℝ), (idealCount D y : ℝ) / y ^ ρ ≤ B := by
  obtain ⟨η, hη, C, hC0, hC⟩ := hA.exists_abs_sub_le
  have hκ : 0 ≤ axiomAConstant D ρ := hA.axiomAConstant_pos.le
  refine ⟨C + axiomAConstant D ρ, add_nonneg hC0 hκ, fun y hy ↦ ?_⟩
  rcases lt_or_ge y 1 with hy1 | hy1
  · rw [idealCount_eq_zero_of_lt_one D hy1, Nat.cast_zero, zero_div]
    exact add_nonneg hC0 hκ
  · have hyρ : 0 < y ^ ρ := Real.rpow_pos_of_pos hy ρ
    rw [div_le_iff₀ hyρ]
    have hyη : y ^ η ≤ y ^ ρ := Real.rpow_le_rpow_of_exponent_le hy1 hη.2.le
    have hbd := (abs_le.mp (hC y hy1)).2
    calc (idealCount D y : ℝ)
        ≤ C * y ^ η + axiomAConstant D ρ * y ^ ρ := by linarith
      _ ≤ C * y ^ ρ + axiomAConstant D ρ * y ^ ρ := by gcongr
      _ = (C + axiomAConstant D ρ) * y ^ ρ := by ring

/-- **Weighted mean-value limit under Axiom A**: if `D` satisfies Axiom A with exponent `ρ`,
`a P ≥ 0` for all `P`, and `a P / N(P) ^ ρ` is summable, then
`(∑_{N(I) ≤ x} μ_a(I)) / x ^ ρ` tends to `axiomAConstant D ρ * weightedEulerProduct D a ρ` as
`x → ∞`. -/
theorem tendsto_idealSummatory_idealMultWeight_div_rpow {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    Tendsto (fun x : ℝ ↦ (∑ I ∈ idealsLE D x, idealMultWeight a I) / x ^ ρ)
      Filter.atTop (𝓝 (axiomAConstant D ρ * weightedEulerProduct D a ρ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_idealCount_div_rpow_le hA
  let w : (Ideal D)⁰ → ℝ := fun d ↦
    squarefreePrimeWeight a d / (Ideal.absNorm (d : Ideal D) : ℝ) ^ ρ
  let F : ℝ → (Ideal D)⁰ → ℝ := fun x d ↦
    w d * ((idealCount D (x / Ideal.absNorm (d : Ideal D)) : ℝ) /
      (x / Ideal.absNorm (d : Ideal D)) ^ ρ)
  have hw_nn (d : (Ideal D)⁰) : 0 ≤ w d :=
    div_nonneg (squarefreePrimeWeight_nonneg ha_nonneg d) (Real.rpow_nonneg (Nat.cast_nonneg _) ρ)
  have hdom : Summable fun d : (Ideal D)⁰ ↦ B * w d :=
    (summable_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum).mul_left B
  have hpt (d : (Ideal D)⁰) :
      Tendsto (fun x : ℝ ↦ F x d) Filter.atTop (𝓝 (w d * axiomAConstant D ρ)) := by
    have hdpos : (0 : ℝ) < Ideal.absNorm (d : Ideal D) :=
      zero_lt_one.trans_le (one_le_absNorm_real d)
    exact (hA.tendsto_idealCount_div_rpow.comp (tendsto_id.atTop_div_const hdpos)).const_mul (w d)
  have hbd : ∀ᶠ x : ℝ in Filter.atTop, ∀ d : (Ideal D)⁰, ‖F x d‖ ≤ B * w d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    have hdpos : (0 : ℝ) < Ideal.absNorm (d : Ideal D) :=
      zero_lt_one.trans_le (one_le_absNorm_real d)
    have hypos : 0 < x / Ideal.absNorm (d : Ideal D) := div_pos hx hdpos
    have hq_nn : 0 ≤ (idealCount D (x / Ideal.absNorm (d : Ideal D)) : ℝ) /
        (x / Ideal.absNorm (d : Ideal D)) ^ ρ :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hypos.le ρ)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn d) hq_nn), mul_comm B (w d)]
    exact mul_le_mul_of_nonneg_left (hB _ hypos) (hw_nn d)
  have htannery := tendsto_tsum_of_dominated_convergence hdom hpt hbd
  have hlim_eq : (∑' d : (Ideal D)⁰, w d * axiomAConstant D ρ) =
      axiomAConstant D ρ * weightedEulerProduct D a ρ := by
    rw [tsum_mul_right, tsum_squarefreePrimeWeight_div_rpow ha_nonneg ha_sum, mul_comm]
  rw [hlim_eq] at htannery
  refine htannery.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have htsum : (∑' d : (Ideal D)⁰, F x d) = ∑ d ∈ idealsLE D x, F x d := by
    refine tsum_eq_sum fun d hd ↦ ?_
    rw [mem_idealsLE, not_le] at hd
    have hdpos : (0 : ℝ) < Ideal.absNorm (d : Ideal D) :=
      zero_lt_one.trans_le (one_le_absNorm_real d)
    have hlt1 : x / Ideal.absNorm (d : Ideal D) < 1 := (div_lt_one hdpos).mpr hd
    simp only [F, idealCount_eq_zero_of_lt_one D hlt1, Nat.cast_zero, zero_div, mul_zero]
  rw [htsum, sum_idealsLE_idealMultWeight_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp only [F, w]
  set nd : ℝ := (Ideal.absNorm (d : Ideal D) : ℝ)
  have hnd : 0 < nd := zero_lt_one.trans_le (one_le_absNorm_real d)
  have hndρ : nd ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hnd ρ).ne'
  have hxρ : x ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hx ρ).ne'
  rw [Real.div_rpow hx.le hnd.le]
  field_simp [hndρ, hxρ]

/-- **Weighted mean-value theorem under Axiom A (summatory form)**: if `D` satisfies Axiom A with
exponent `ρ`, `a P ≥ 0` for all `P`, and `a P / N(P) ^ ρ` is summable, then
`∑_{N(I) ≤ x} μ_a(I) = axiomAConstant D ρ * weightedEulerProduct D a ρ * x ^ ρ + o(x ^ ρ)`. -/
theorem idealSummatory_idealMultWeight_sub_isLittleO {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE D x, idealMultWeight a I -
      axiomAConstant D ρ * weightedEulerProduct D a ρ * x ^ ρ) =o[Filter.atTop]
      fun x ↦ x ^ ρ := by
  set L : ℝ := axiomAConstant D ρ * weightedEulerProduct D a ρ
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
    exact absurd hzero (Real.rpow_pos_of_pos hx ρ).ne'
  · have hsub :=
      (tendsto_idealSummatory_idealMultWeight_div_rpow hA ha_nonneg ha_sum).sub_const L
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx ρ).ne']

private theorem sum_idealsLE_sdiff_div_rpow_eq (a : HeightOneSpectrum D → ℝ) (ρ K n : ℝ)
    (hn : 1 ≤ n) (hK : 1 < K) :
    ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealMultWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ =
      ((∑ I ∈ idealsLE D (K * n), idealMultWeight a I) / (K * n) ^ ρ -
          (∑ I ∈ idealsLE D n, idealMultWeight a I) / n ^ ρ) +
        ∫ t in n..(K * n),
          ρ * ((∑ I ∈ idealsLE D t, idealMultWeight a I) / t ^ ρ) * t⁻¹ := by
  let N : (Ideal D)⁰ → ℕ := fun I ↦ Ideal.absNorm (I : Ideal D)
  let w : (Ideal D)⁰ → ℝ := idealMultWeight a
  let g : ℝ → ℝ := fun t ↦ t ^ (-ρ)
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hKn : n ≤ K * n := le_mul_of_one_le_left hn0.le hK.le
  have hKn0 : 0 < K * n := hn0.trans_le hKn
  have hg_diff : ∀ t ∈ Set.Icc n (K * n), DifferentiableAt ℝ g t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hn0.trans_le ht.1).ne')).differentiableAt
  have hg_cont : ContinuousOn (fun t : ℝ ↦ -ρ * t ^ (-ρ - 1)) (Set.Icc n (K * n)) :=
    fun t ht ↦ ((Real.continuousAt_rpow_const t (-ρ - 1)
      (Or.inl (hn0.trans_le ht.1).ne')).const_mul (-ρ)).continuousWithinAt
  have hg_int : IntegrableOn (deriv g) (Set.Icc n (K * n)) := by
    simpa only [g, Real.deriv_rpow_const'] using hg_cont.integrableOn_Icc
  have habel := TauCeti.summatory_mul_eq_sub_sub_integral_mul N w hKn hg_diff hg_int
  have hL : TauCeti.summatory N (fun I ↦ w I * g (N I)) (K * n) -
      TauCeti.summatory N (fun I ↦ w I * g (N I)) n =
      ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealMultWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ := by
    rw [TauCeti.summatory_apply, TauCeti.summatory_apply, ← idealsLE_def, ← idealsLE_def,
      ← Finset.sum_sdiff_eq_sub (idealsLE_mono D hKn)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [w, g, N, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hS (t : ℝ) : TauCeti.summatory N w t = ∑ I ∈ idealsLE D t, idealMultWeight a I := by
    rw [TauCeti.summatory_apply, ← idealsLE_def]
  have hI : -∫ t in Set.Ioc n (K * n), deriv g t * TauCeti.summatory N w t =
      ∫ t in n..(K * n), ρ * ((∑ I ∈ idealsLE D t, idealMultWeight a I) / t ^ ρ) * t⁻¹ := by
    rw [← integral_neg, ← intervalIntegral.integral_of_le hKn]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hKn] at ht
    have ht0 : 0 < t := hn0.trans ht.1
    rw [hS t]
    simp only [g, Real.deriv_rpow_const']
    have hpow : t ^ (-ρ - 1) = (t ^ ρ)⁻¹ * t⁻¹ := by
      rw [show -ρ - 1 = -ρ + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg ht0.le,
        Real.rpow_neg_one]
    rw [hpow, div_eq_mul_inv]
    ring
  rw [hL, sub_eq_add_neg, hI, hS (K * n), hS n] at habel
  simp only [g, Real.rpow_neg hKn0.le, Real.rpow_neg hn0.le] at habel
  rw [habel]
  ring

/-- **Weighted mean-value theorem under Axiom A (dyadic/multiplicative interval form)**: for every
fixed `K > 1`, as `n → ∞`, `∑_{n < N(I) ≤ K * n} μ_a(I) / N(I) ^ ρ` tends to
`ρ * axiomAConstant D ρ * weightedEulerProduct D a ρ * Real.log K`. -/
theorem tendsto_sum_Ioc_idealMultWeight_div_rpow {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ)
    {K : ℝ} (hK : 1 < K) :
    Tendsto
      (fun n : ℝ ↦ ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealMultWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ)
      Filter.atTop
      (𝓝 (ρ * axiomAConstant D ρ * weightedEulerProduct D a ρ * Real.log K)) := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hlogK : 0 < Real.log K := Real.log_pos hK
  set L : ℝ := axiomAConstant D ρ * weightedEulerProduct D a ρ
  let Q : ℝ → ℝ := fun t ↦ (∑ I ∈ idealsLE D t, idealMultWeight a I) / t ^ ρ
  have hQ : Tendsto Q Filter.atTop (𝓝 L) :=
    tendsto_idealSummatory_idealMultWeight_div_rpow hA ha_nonneg ha_sum
  have hbdry : Tendsto (fun n : ℝ ↦ Q (K * n) - Q n) Filter.atTop (𝓝 0) := by
    simpa [sub_self] using (hQ.comp (tendsto_id.const_mul_atTop' hK0)).sub hQ
  have hint_lim : Tendsto (fun n : ℝ ↦ ∫ t in n..(K * n), ρ * Q t * t⁻¹)
      Filter.atTop (𝓝 (ρ * L * Real.log K)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := (ε / 2) / (ρ * Real.log K)
    have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos hρ hlogK)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hQ δ hδ
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
    have hn0 : 0 < n := zero_lt_one.trans_le hn1
    have hKn : n ≤ K * n := le_mul_of_one_le_left hn0.le hK.le
    have hKn0 : 0 < K * n := hn0.trans_le hKn
    let N : (Ideal D)⁰ → ℕ := fun I ↦ Ideal.absNorm (I : Ideal D)
    have hQ_int : IntervalIntegrable (fun t : ℝ ↦ ρ * Q t * t⁻¹) volume n (K * n) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hKn]
      have hcont : ContinuousOn (fun t : ℝ ↦ ρ * t ^ (-ρ - 1)) (Set.Icc n (K * n)) :=
        fun t ht ↦ ((Real.continuousAt_rpow_const t (-ρ - 1)
          (Or.inl (hn0.trans_le ht.1).ne')).const_mul ρ).continuousWithinAt
      refine (TauCeti.integrableOn_mul_summatory N (idealMultWeight a)
        hcont.integrableOn_Icc).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      have ht0 : 0 < t := hn0.trans_le ht.1
      dsimp only [Q]
      rw [TauCeti.summatory_apply, ← idealsLE_def, show -ρ - 1 = -ρ + (-1) by ring,
        Real.rpow_add ht0, Real.rpow_neg ht0.le, Real.rpow_neg_one, div_eq_mul_inv]
      ring
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume n (K * n) :=
      (continuousOn_inv₀.mono fun t ht ↦ by
        rw [Set.uIcc_of_le hKn] at ht; exact (hn0.trans_le ht.1).ne').intervalIntegrable
    have hconst_val : ∫ t in n..(K * n), ρ * L * t⁻¹ = ρ * L * Real.log K := by
      have heq : (fun t : ℝ ↦ ρ * L * t⁻¹) = fun t ↦ (ρ * L) * t⁻¹ := rfl
      rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hn0 hKn0,
        mul_div_cancel_right₀ K hn0.ne']
    rw [dist_eq_norm, ← hconst_val,
      ← intervalIntegral.integral_sub hQ_int (hinv_int.const_mul (ρ * L))]
    have hle : ‖∫ t in n..(K * n), (ρ * Q t * t⁻¹ - (ρ * L) * t⁻¹)‖ ≤
        ∫ t in n..(K * n), (ρ * δ) * t⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hKn ?_ (hinv_int.const_mul (ρ * δ))
      filter_upwards with t ht
      have ht0 : 0 < t := hn0.trans ht.1
      have htN₀ : N₀ ≤ t := hnN₀.trans ht.1.le
      have hdist : ‖Q t - L‖ ≤ δ := (hN₀ t htN₀).le
      calc ‖ρ * Q t * t⁻¹ - (ρ * L) * t⁻¹‖
          = ρ * ‖Q t - L‖ * t⁻¹ := by
            rw [show ρ * Q t * t⁻¹ - (ρ * L) * t⁻¹ = (ρ * t⁻¹) * (Q t - L) by ring,
              norm_mul, Real.norm_of_nonneg (mul_nonneg hρ.le (inv_nonneg.mpr ht0.le))]
            ring
        _ ≤ (ρ * δ) * t⁻¹ := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdist (inv_nonneg.mpr ht0.le)) hρ.le
    have hmaj_val : ∫ t in n..(K * n), (ρ * δ) * t⁻¹ = ε / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hn0 hKn0,
        mul_div_cancel_right₀ K hn0.ne']
      dsimp only [δ]
      field_simp [hρ.ne', hlogK.ne']
    exact (hle.trans_eq hmaj_val).trans_lt (half_lt_self hε)
  have hsum_lim : Tendsto
      (fun n : ℝ ↦ (Q (K * n) - Q n) + ∫ t in n..(K * n), ρ * Q t * t⁻¹)
      Filter.atTop (𝓝 (ρ * axiomAConstant D ρ * weightedEulerProduct D a ρ * Real.log K)) := by
    simpa [L, mul_assoc] using hbdry.add hint_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  exact (sum_idealsLE_sdiff_div_rpow_eq a ρ K n hn hK).symm

/-! ### Critical case `ρ = 1` and norm-dependent `idealWeightOfFun` specializations -/

/-- Critical (`ρ = 1`) weighted mean-value limit: under `IsAxiomA D 1`, `a P ≥ 0`, and summability
of `a P / N(P)`, `(∑_{N(I) ≤ x} μ_a(I)) / x` tends to
`axiomAConstant D 1 * weightedEulerProduct D a 1` as `x → ∞`. -/
theorem tendsto_idealSummatory_idealMultWeight_div_of_one (hA : IsAxiomA D 1)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ)) :
    Tendsto (fun x : ℝ ↦ (∑ I ∈ idealsLE D x, idealMultWeight a I) / x)
      Filter.atTop (𝓝 (axiomAConstant D 1 * weightedEulerProduct D a 1)) := by
  have ha_sum1 : Summable fun P : HeightOneSpectrum D ↦
      a P / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using ha_sum
  simpa only [Real.rpow_one] using
    tendsto_idealSummatory_idealMultWeight_div_rpow hA ha_nonneg ha_sum1

/-- Critical (`ρ = 1`) weighted mean-value theorem in summatory little-`o` form: under
`IsAxiomA D 1`, `a P ≥ 0`, and summability of `a P / N(P)`,
`∑_{N(I) ≤ x} μ_a(I) = axiomAConstant D 1 * weightedEulerProduct D a 1 * x + o(x)`. -/
theorem idealSummatory_idealMultWeight_sub_isLittleO_of_one (hA : IsAxiomA D 1)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ)) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE D x, idealMultWeight a I -
      axiomAConstant D 1 * weightedEulerProduct D a 1 * x) =o[Filter.atTop]
      fun x ↦ x := by
  have ha_sum1 : Summable fun P : HeightOneSpectrum D ↦
      a P / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using ha_sum
  simpa only [Real.rpow_one] using
    idealSummatory_idealMultWeight_sub_isLittleO hA ha_nonneg ha_sum1

/-- Critical (`ρ = 1`) weighted mean-value theorem on multiplicative shells `(n, K * n]`: for
every fixed `K > 1`, `∑_{n < N(I) ≤ K * n} μ_a(I) / N(I)` tends to
`axiomAConstant D 1 * weightedEulerProduct D a 1 * Real.log K` as `n → ∞`. -/
theorem tendsto_sum_Ioc_idealMultWeight_div_of_one (hA : IsAxiomA D 1)
    {a : HeightOneSpectrum D → ℝ} (ha_nonneg : ∀ P, 0 ≤ a P)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦ a P / (Ideal.absNorm P.asIdeal : ℝ))
    {K : ℝ} (hK : 1 < K) :
    Tendsto
      (fun n : ℝ ↦ ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealMultWeight a I / (Ideal.absNorm (I : Ideal D) : ℝ))
      Filter.atTop
      (𝓝 (axiomAConstant D 1 * weightedEulerProduct D a 1 * Real.log K)) := by
  have ha_sum1 : Summable fun P : HeightOneSpectrum D ↦
      a P / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using ha_sum
  simpa only [Real.rpow_one, one_mul] using
    tendsto_sum_Ioc_idealMultWeight_div_rpow hA ha_nonneg ha_sum1 hK

/-- Norm-dependent `idealWeightOfFun` specialization of
`tendsto_idealSummatory_idealMultWeight_div_rpow` for weights `a : ℝ → ℝ` nonnegative on
`[2, ∞)`. -/
theorem tendsto_idealSummatory_idealWeightOfFun_div_rpow {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : ℝ → ℝ} (ha_nonneg : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    Tendsto (fun x : ℝ ↦ (∑ I ∈ idealsLE D x, idealWeightOfFun D a I) / x ^ ρ)
      Filter.atTop
      (𝓝 (axiomAConstant D ρ *
        weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) ρ)) := by
  simp_rw [idealWeightOfFun_def]
  exact tendsto_idealSummatory_idealMultWeight_div_rpow hA
    (fun P ↦ ha_nonneg _ (two_le_absNorm_asIdeal_real P)) ha_sum

/-- Norm-dependent `idealWeightOfFun` specialization of
`idealSummatory_idealMultWeight_sub_isLittleO` for weights `a : ℝ → ℝ` nonnegative on `[2, ∞)`. -/
theorem idealSummatory_idealWeightOfFun_sub_isLittleO {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : ℝ → ℝ} (ha_nonneg : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE D x, idealWeightOfFun D a I -
      axiomAConstant D ρ *
        weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) ρ * x ^ ρ) =o[Filter.atTop]
      fun x ↦ x ^ ρ := by
  simp_rw [idealWeightOfFun_def]
  exact idealSummatory_idealMultWeight_sub_isLittleO hA
    (fun P ↦ ha_nonneg _ (two_le_absNorm_asIdeal_real P)) ha_sum

/-- Norm-dependent `idealWeightOfFun` specialization of `tendsto_sum_Ioc_idealMultWeight_div_rpow`
for weights `a : ℝ → ℝ` nonnegative on `[2, ∞)`. -/
theorem tendsto_sum_Ioc_idealWeightOfFun_div_rpow {ρ : ℝ} (hA : IsAxiomA D ρ)
    {a : ℝ → ℝ} (ha_nonneg : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ)
    {K : ℝ} (hK : 1 < K) :
    Tendsto
      (fun n : ℝ ↦ ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealWeightOfFun D a I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ)
      Filter.atTop
      (𝓝 (ρ * axiomAConstant D ρ *
        weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) ρ * Real.log K)) := by
  simp_rw [idealWeightOfFun_def]
  exact tendsto_sum_Ioc_idealMultWeight_div_rpow hA
    (fun P ↦ ha_nonneg _ (two_le_absNorm_asIdeal_real P)) ha_sum hK

/-- Critical (`ρ = 1`) norm-dependent `idealWeightOfFun` specialization in summatory little-`o`
form for weights `a : ℝ → ℝ` nonnegative on `[2, ∞)`. -/
theorem idealSummatory_idealWeightOfFun_sub_isLittleO_of_one (hA : IsAxiomA D 1)
    {a : ℝ → ℝ} (ha_nonneg : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) :
    (fun x : ℝ ↦ ∑ I ∈ idealsLE D x, idealWeightOfFun D a I -
      axiomAConstant D 1 *
        weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) 1 * x) =o[Filter.atTop]
      fun x ↦ x := by
  simp_rw [idealWeightOfFun_def]
  exact idealSummatory_idealMultWeight_sub_isLittleO_of_one hA
    (fun P ↦ ha_nonneg _ (two_le_absNorm_asIdeal_real P)) ha_sum

/-- Critical (`ρ = 1`) norm-dependent `idealWeightOfFun` specialization on multiplicative shells
`(n, K * n]` (`K > 1`) for weights `a : ℝ → ℝ` nonnegative on `[2, ∞)`. -/
theorem tendsto_sum_Ioc_idealWeightOfFun_div_of_one (hA : IsAxiomA D 1)
    {a : ℝ → ℝ} (ha_nonneg : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    {K : ℝ} (hK : 1 < K) :
    Tendsto
      (fun n : ℝ ↦ ∑ I ∈ idealsLE D (K * n) \ idealsLE D n,
        idealWeightOfFun D a I / (Ideal.absNorm (I : Ideal D) : ℝ))
      Filter.atTop
      (𝓝 (axiomAConstant D 1 *
        weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) 1 * Real.log K)) := by
  simp_rw [idealWeightOfFun_def]
  exact tendsto_sum_Ioc_idealMultWeight_div_of_one hA
    (fun P ↦ ha_nonneg _ (two_le_absNorm_asIdeal_real P)) ha_sum hK

end WeightedMeanValue

end Papers.arxiv_2610_35139
