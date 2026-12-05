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

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2610_35139.WeightedDensity

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting

/-!
# Multiplicative-Interval Density, Subcritical Axiom A Regime, and Concrete Covering Witnesses

This module formalizes Sections 5.3 and 5.4 of `arXiv:2610.35139` over a Dedekind domain `D` with
finite residue quotients (`Ring.HasFiniteQuotients D`), together with concrete non-degenerate
covering witnesses over `ℤ` and rings of integers `𝓞 L` of number fields:

1. **Interval density in the critical case (`ρ = 1`)**: combines the critical weighted mean-value
   theorem on multiplicative shells `(n, K * n]` with the weighted distortion criterion to prove
   uniform positive uncovered-density lower bounds for bounded-multiplicity families whose ideal
   norms lie in `(n, K * n]`, specialized to the iterated-logarithmic weight `explicitWeightFun ε`
   over general `IsAxiomA D 1` domains, `ℤ`, and `𝓞 L`.
2. **Subcritical Axiom A regime (`0 < ρ < 1`)**: defines the convergent subcritical Euler product
   `subcriticalEulerProduct D = ∏' P, (1 + (N(P) - 1)⁻¹)`, verifies that zero distortion
   (`θ = 0`) leaves all extended quotient measures equal to the uniform periodic density, and
   proves that sufficiently large bounded-multiplicity ideal moduli leave uncovered periodic
   density at least `1 - ε`.
3. **Intended-domain non-vacuity and equal-norm multiplicity-one witnesses**: exhibits two distinct
   height-one prime ideals of norm `5` in `𝓞 L` for any fourth cyclotomic field `L` (`ℚ(i)`),
   constructs multiplicity-one covering systems of distinct prime-power ideals sharing identical
   norms inside `(n, K * n]`, and establishes joint satisfiability of the weighted and interval
   density theorems on non-trivial multi-class families over `ℤ` and `𝓞 (CyclotomicField 4 ℚ)`
   whose uncovered periodic density lies strictly in `(0, 1)`.

## Main declarations

- **Critical-case interval density**:
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_exp_of_Ioc`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_const_of_Ioc`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_const_of_Ioc_of_simple_criterion`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_int`,
  `periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_ringOfIntegers`.
- **Subcritical Euler product and zero-distortion identities**:
  `Papers.arxiv_2610_35139.subcriticalEulerProduct`,
  `Papers.arxiv_2610_35139.subcriticalEulerProduct_def`,
  `Papers.arxiv_2610_35139.summable_inv_absNorm_sub_one_of_isAxiomA_lt_one`,
  `Papers.arxiv_2610_35139.multipliable_one_add_inv_absNorm_sub_one_of_isAxiomA_lt_one`,
  `Papers.arxiv_2610_35139.prod_one_add_inv_absNorm_sub_one_le`,
  `Papers.arxiv_2610_35139.one_le_subcriticalEulerProduct`,
  `Papers.arxiv_2610_35139.subcriticalEulerProduct_pos`,
  `Papers.arxiv_2610_35139.stageFactor_zero_theta`,
  `Papers.arxiv_2610_35139.distortExtMeas_zero_theta`,
  `Papers.arxiv_2610_35139.distortSetMeas_zero_theta`,
  `Papers.arxiv_2610_35139.periodicDensity_stageSet_eq_stageMoment1_zero`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_ge_of_subcritical`.
- **Concrete non-degenerate and equal-norm witnesses**:
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet_lt_one_of_nonempty`,
  `Papers.arxiv_2610_35139.exists_ne_heightOneSpectrum_absNorm_eq_five`,
  `Papers.arxiv_2610_35139.exists_equal_norm_covering_interval_witness`,
  `Papers.arxiv_2610_35139.exists_equal_norm_covering_interval_witness_cyclotomicFour`,
  `Papers.arxiv_2610_35139.exists_nondegenerate_covering_weighted_density_witness`.

## Source correspondence

- `arXiv:2610.35139`:
  - Section 5.3 (`\label{thm:interval}` and the multiplicity-one equal-norm remark on line 943):
    `periodicDensity_uncoveredSet_ge_exp_of_Ioc`,
    `periodicDensity_uncoveredSet_ge_const_of_Ioc`,
    `periodicDensity_uncoveredSet_ge_const_of_Ioc_of_simple_criterion`,
    `periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight`,
    `periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_int`,
    `periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_ringOfIntegers`,
    `exists_ne_heightOneSpectrum_absNorm_eq_five`,
    `exists_equal_norm_covering_interval_witness`,
    `exists_equal_norm_covering_interval_witness_cyclotomicFour`.
  - Section 5.4 (`\label{thm:subcritical}`, `\eqref{eq:subcriticalDensity}`,
    `\eqref{eq:subcriticalHigh}`):
    `subcriticalEulerProduct`, `prod_one_add_inv_absNorm_sub_one_le`,
    `stageFactor_zero_theta`, `distortExtMeas_zero_theta`, `distortSetMeas_zero_theta`,
    `periodicDensity_stageSet_eq_stageMoment1_zero`,
    `periodicDensity_uncoveredSet_ge_of_subcritical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain PaperLib.IsDedekindDomain

open Filter
open scoped nonZeroDivisors NumberField Topology

/-! ### Interval density in the critical case (`ρ = 1`) -/

section IntervalDensity

section GeneralD

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Explicit-constant form of the critical-case multiplicative-interval density bound: under
`IsAxiomA D 1`, positivity and decay of `a`, summability of `a(N(p)) / N(p)`, and the weighted
second-moment series criterion, for every `K > 1` and `s ≥ 1` there exists `M` such that any
finite family of multiplicity at most `s` with ideal norms in `(n, K * n]` (`n ≥ M`) has uncovered
periodic density at least `(1 / 2) * exp(-4 * s * (κ_D * H_a * log K + 1))`. -/
theorem periodicDensity_uncoveredSet_ge_exp_of_Ioc
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_sumA : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (ha_crit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal D) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal D) : ℝ) ≤ K * n) →
        (1 / 2 : ℝ) * Real.exp (-4 * (s : ℝ) *
          (axiomAConstant D 1 *
            weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) 1 * Real.log K +
              1)) ≤
          periodicDensity D (uncoveredSet a₀ I) := by
  classical
  obtain ⟨M₁, hM₁⟩ :=
    periodicDensity_uncoveredSet_ge_of_isAxiomA_one hA ha_pos ha_tend ha_crit hs
  have ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q := fun q hq ↦ (ha_pos q hq).le
  let L₀ : ℝ :=
    axiomAConstant D 1 * weightedEulerProduct D (fun P ↦ a (Ideal.absNorm P.asIdeal : ℝ)) 1 *
      Real.log K
  have htend := tendsto_sum_Ioc_idealWeightOfFun_div_of_one hA ha_nn ha_sumA hK
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htend.eventually (ge_mem_nhds (lt_add_one L₀)))
  refine ⟨max M₁ M₂, fun n hn {Λ} _ a₀ I hmult hIoc ↦ ?_⟩
  have hn₁ : M₁ ≤ n := (le_max_left M₁ M₂).trans hn
  have hn₂ : M₂ ≤ n := (le_max_right M₁ M₂).trans hn
  have hnorm_ge : ∀ l : Λ, M₁ ≤ (Ideal.absNorm (I l : Ideal D) : ℝ) := fun l ↦
    hn₁.trans (hIoc l).1.le
  have hmain := hM₁ a₀ I hmult hnorm_ge
  let shell : Finset (Ideal D)⁰ := idealsLE D (K * n) \ idealsLE D n
  have hmaps : ∀ l ∈ (Finset.univ : Finset Λ), I l ∈ shell := fun l _ ↦
    mem_idealsLE_sdiff.mpr (hIoc l)
  have hfib : ∑ l : Λ, idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ) ≤
      (s : ℝ) * ∑ J ∈ shell, idealWeightOfFun D a J / (Ideal.absNorm (J : Ideal D) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    have hcongr :
        ∑ l ∈ Finset.univ.filter (fun l : Λ ↦ I l = J),
          idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ) =
        ∑ _l ∈ Finset.univ.filter (fun l : Λ ↦ I l = J),
          idealWeightOfFun D a J / (Ideal.absNorm (J : Ideal D) : ℝ) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (div_nonneg (idealWeightOfFun_nonneg ha_nn J) (Nat.cast_nonneg _))
    exact_mod_cast (card_filter_le_coveringMultiplicity I J).trans hmult
  have hsum_le : ∑ l : Λ, idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ) ≤
      (s : ℝ) * (L₀ + 1) :=
    hfib.trans (mul_le_mul_of_nonneg_left (hM₂ n hn₂) (Nat.cast_nonneg s))
  have hexp_le :
      (1 / 2 : ℝ) * Real.exp (-4 * (s : ℝ) * (L₀ + 1)) ≤
        (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Λ,
          idealWeightOfFun D a (I l) / (Ideal.absNorm (I l : Ideal D) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  exact hexp_le.trans hmain

/-- Uniform multiplicative-interval density bound in the critical Axiom A case: under
`IsAxiomA D 1`, positivity and decay of `a`, summability of `a(N(p)) / N(p)`, and the weighted
second-moment series criterion, for every fixed `K > 1` and `s ≥ 1` there exist `M` and `c > 0`
such that every finite covering family of multiplicity at most `s` with ideal norms in `(n, K * n]`
(`n ≥ M`) has uncovered periodic density at least `c`. -/
theorem periodicDensity_uncoveredSet_ge_const_of_Ioc
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_sumA : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (ha_crit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∃ c > 0, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal D) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal D) : ℝ) ≤ K * n) →
        c ≤ periodicDensity D (uncoveredSet a₀ I) := by
  obtain ⟨M, hM⟩ := periodicDensity_uncoveredSet_ge_exp_of_Ioc hA ha_pos ha_tend ha_sumA ha_crit
    hK hs
  exact ⟨M, _, mul_pos (by norm_num) (Real.exp_pos _), hM⟩

/-- Simplified two-series specialization of `periodicDensity_uncoveredSet_ge_const_of_Ioc`: when
both `∑_p a(N(p)) / N(p)` and `∑_p (log N(p))^3 / (N(p)^2 a(N(p)))` converge under `IsAxiomA D 1`,
every bounded-multiplicity family of ideal moduli with norms in `(n, K * n]` (`n ≥ M`) has
uncovered periodic density bounded below by `c > 0`. -/
theorem periodicDensity_uncoveredSet_ge_const_of_Ioc_of_simple_criterion
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_pos : ∀ x ≥ (2 : ℝ), 0 < a x)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_sumA : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (ha_sumB : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)))
    {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∃ c > 0, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal D) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal D) : ℝ) ≤ K * n) →
        c ≤ periodicDensity D (uncoveredSet a₀ I) := by
  let S_A : ℝ := ∑' P : HeightOneSpectrum D,
    a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)
  have ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q := fun q hq ↦ (ha_pos q hq).le
  have ha_crit : Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
        Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) := by
    refine (ha_sumB.mul_left (Real.exp (3 * S_A))).of_nonneg_of_le (fun P ↦ ?_) (fun P ↦ ?_)
    · have ha_p := (ha_pos _ (two_le_absNorm_asIdeal_real P)).le
      have hlog_nn := Real.log_nonneg (by linarith [two_le_absNorm_asIdeal_real P] :
        (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
      positivity
    · have hexp_le : Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) ≤
          Real.exp (3 * S_A) :=
        Real.exp_le_exp.mpr (by gcongr; exact primeWeightedSum_le_tsum D ha_nn ha_sumA _)
      have ha_p := (ha_pos _ (two_le_absNorm_asIdeal_real P)).le
      have hlog_nn := Real.log_nonneg (by linarith [two_le_absNorm_asIdeal_real P] :
        (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
      calc (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 *
            Real.exp (3 * primeWeightedSum D a (Ideal.absNorm P.asIdeal : ℝ)) /
            ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ))
          ≤ (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 * Real.exp (3 * S_A) /
              ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ)) := by gcongr
        _ = Real.exp (3 * S_A) * ((Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ 3 /
              ((Ideal.absNorm P.asIdeal : ℝ) ^ 2 * a (Ideal.absNorm P.asIdeal : ℝ))) := by ring
  exact periodicDensity_uncoveredSet_ge_const_of_Ioc hA ha_pos ha_tend ha_sumA ha_crit hK hs

/-- Unconditional critical-Axiom-A interval density bound via `explicitWeightFun ε` (`ε > 0`):
assuming only `IsAxiomA D 1`, `1 < K`, and `1 ≤ s`, there exist `M` and `c > 0` such that every
finite family of multiplicity at most `s` with ideal norms in `(n, K * n]` (`n ≥ M`) has uncovered
periodic density at least `c`. -/
theorem periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight
    (hA : IsAxiomA D 1) {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∃ c > 0, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal D) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal D) : ℝ) ≤ K * n) →
        c ≤ periodicDensity D (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_const_of_Ioc_of_simple_criterion hA
    (fun _ hx ↦ explicitWeightFun_pos ε hx)
    (tendsto_explicitWeightFun_atTop ε)
    (summable_explicitWeightFun_div_absNorm (hasPrimeIdealUpper_of_isAxiomA hA) ε)
    (summable_log_cube_div_explicitWeightFun (hasPrimeIdealUpper_of_isAxiomA hA) hε)
    hK hs

end GeneralD

section ConcreteIntervalDensity

/-- Concrete multiplicative-interval uncovered-density lower bound over `ℤ` via
`explicitWeightFun ε`. -/
theorem periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_int
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∃ c > 0, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → ℤ) (I : Λ → (Ideal ℤ)⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ≤ K * n) →
        c ≤ periodicDensity ℤ (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight isAxiomA_int hε hK hs

/-- Concrete multiplicative-interval uncovered-density lower bound over the ring of integers `𝓞 L`
of any number field `L` via `explicitWeightFun ε`. -/
theorem periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_ringOfIntegers
    (L : Type*) [Field L] [NumberField L] {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : ℝ, ∃ c > 0, ∀ (n : ℝ), M ≤ n →
      ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → 𝓞 L) (I : Λ → (Ideal (𝓞 L))⁰),
        coveringMultiplicity I ≤ s →
        (∀ l : Λ, n < (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ≤ K * n) →
        c ≤ periodicDensity (𝓞 L) (uncoveredSet a₀ I) :=
  periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight (isAxiomA_ringOfIntegers L) hε hK hs

end ConcreteIntervalDensity

end IntervalDensity

/-! ### The subcritical Axiom A regime (`0 < ρ < 1`) -/

section SubcriticalEulerProductDef

variable (D : Type*) [CommRing D] [IsDedekindDomain D]

/-- The subcritical Euler product `C'_D = ∏' P, (1 + (N(P) - 1)⁻¹)` over all height-one prime
ideals of `D`. -/
noncomputable def subcriticalEulerProduct : ℝ :=
  ∏' P : HeightOneSpectrum D, (1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹)

/-- Definitional equality for `Papers.arxiv_2610_35139.subcriticalEulerProduct`. -/
theorem subcriticalEulerProduct_def :
    subcriticalEulerProduct D =
      ∏' P : HeightOneSpectrum D, (1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹) :=
  rfl

end SubcriticalEulerProductDef

section ZeroDistortion

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

/-- When the stage distortion threshold vector is identically `0`, every pointwise stage factor
`stageFactor a₀ I 0 i y` equals `1`. -/
theorem stageFactor_zero_theta (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) (y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :
    stageFactor a₀ I 0 i y = 1 := by
  classical
  let x := stageProj I i y
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a₀ I i
  rw [stageFactor_def]
  change (if stageAlpha a₀ I i x ≤ (0 : Fin (stageCount I) → ℝ) i then
      if y ∈ B then 0 else (1 - stageAlpha a₀ I i x)⁻¹
    else if y ∈ B then
      (stageAlpha a₀ I i x - (0 : Fin (stageCount I) → ℝ) i) /
        (stageAlpha a₀ I i x * (1 - (0 : Fin (stageCount I) → ℝ) i))
    else (1 - (0 : Fin (stageCount I) → ℝ) i)⁻¹) = 1
  simp only [Pi.zero_apply, sub_zero, mul_one, inv_one]
  by_cases hle : stageAlpha a₀ I i x ≤ 0
  · have hα0 : stageAlpha a₀ I i x = 0 := le_antisymm hle (stageAlpha_nonneg a₀ I i x)
    have hyB : y ∉ B := by
      intro hy
      have hfin : Finite (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
        Ring.HasFiniteQuotients.finiteQuotient (by
          simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero
            (stageModulus I (i.1 + 1)).2)
      have hcard_eq := (card_stageFiber_inter_and_compl a₀ I i x).1
      rw [hα0, zero_mul] at hcard_eq
      have hpos : 0 < Nat.card {y' : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
          stageProj I i y' = x ∧ y' ∈ B} :=
        @Nat.card_pos _ ⟨⟨y, rfl, hy⟩⟩ _
      have hpos_real : (0 : ℝ) < Nat.card {y' : D ⧸ (stageModulus I (i.1 + 1) : Ideal D) //
          stageProj I i y' = x ∧ y' ∈ B} := Nat.cast_pos.mpr hpos
      linarith
    rw [ite_eq_left hle, ite_eq_right hyB, hα0, sub_zero, inv_one]
  · have hα_pos : 0 < stageAlpha a₀ I i x := not_le.mp hle
    rw [ite_eq_right hle]
    split_ifs with hyB
    · exact div_self hα_pos.ne'
    · rfl

/-- Under zero distortion (`θ = 0`), the uniformly extended quotient measure `distortExtMeas` at
every stage `k` equals the initial uniform measure `distortExtMeas a₀ I 0 0`. -/
theorem distortExtMeas_zero_theta (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (k : Fin (stageCount I + 1)) (z : D ⧸ (coveringLcm I : Ideal D)) :
    distortExtMeas a₀ I 0 k z = distortExtMeas a₀ I 0 0 z := by
  rw [distortExtMeas_eq_prod_stageFactor]
  have hprod : (∏ j : Fin (stageCount I) with j.1 < k.1,
      stageFactor a₀ I 0 j (quotProj I (j.1 + 1) z)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ stageFactor_zero_theta a₀ I j _
  rw [hprod, one_mul]

/-- Under zero distortion (`θ = 0`), the set measure `distortSetMeas` at every stage `k` equals
`periodicDensityMod (coveringLcm I)`. -/
theorem distortSetMeas_zero_theta (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (k : Fin (stageCount I + 1)) (S : Set D) :
    distortSetMeas a₀ I 0 k S = periodicDensityMod (coveringLcm I) S := by
  classical
  have hfin : Finite (D ⧸ (coveringLcm I : Ideal D)) :=
    Ring.HasFiniteQuotients.finiteQuotient (by
      simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero (coveringLcm I).2)
  let hft : Fintype (D ⧸ (coveringLcm I : Ideal D)) := Fintype.ofFinite _
  rw [← distortSetMeas_zero a₀ I (0 : Fin (stageCount I) → ℝ) S,
    distortSetMeas_eq_sum, distortSetMeas_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · exact distortExtMeas_zero_theta a₀ I k z
  · rfl

/-- Under zero distortion (`θ = 0`), the periodic density of the `i`-th stage set `stageSet a₀ I i`
equals the first stage moment `stageMoment1 a₀ I 0 i`. -/
theorem periodicDensity_stageSet_eq_stageMoment1_zero (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
    (i : Fin (stageCount I)) :
    periodicDensity D (stageSet a₀ I i) = stageMoment1 a₀ I 0 i := by
  have hper : IsPeriodicMod (coveringLcm I) (stageSet a₀ I i) :=
    isPeriodicMod_mono (Ideal.dvd_iff_le.mp (stageModulus_dvd_coveringLcm I (i.1 + 1)))
      (isPeriodicMod_stageSet a₀ I i)
  rw [periodicDensity_eq_periodicDensityMod hper, stageMoment1_eq_distortSetMeas,
    distortSetMeas_zero_theta]

end ZeroDistortion

section SubcriticalRegime

private lemma stageIndices_smooth_of_norm_le {D Λ : Type*} [CommRing D] [IsDedekindDomain D]
    [Fintype Λ] (I : Λ → (Ideal D)⁰)
    {Y : ℝ} {i : Fin (stageCount I)} (hi : (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y)
    {l : Λ} (hl : l ∈ stageIndices I i) :
    ∀ P ∈ idealPrimeFactors (I l), (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := by
  intro P hP
  have hP_dvd : P.asIdeal ∣ (stageModulus I (i.1 + 1) : Ideal D) :=
    dvd_trans (mem_idealPrimeFactors_iff.mp hP) ((mem_stageIndices_iff I i l).mp hl).1
  rw [coe_stageModulus] at hP_dvd
  obtain ⟨j, hj, hpj⟩ := P.prime.exists_mem_finset_dvd hP_dvd
  have hPj : P = stagePrime I j := HeightOneSpectrum.ext
    ((stagePrime I j).isMaximal.eq_of_le P.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (P.prime.dvd_of_dvd_pow hpj))).symm
  have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
  rw [hPj]
  exact le_trans (by exact_mod_cast stagePrime_monotone I hji) hi

private abbrev SubcriticalSmoothIdeal (D : Type*) [CommRing D] [IsDedekindDomain D] (Y : ℝ) :=
  {J : (Ideal D)⁰ // ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y}

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with subcritical exponent `ρ < 1`, the shifted prime-reciprocal series
`∑' P, (N(P) - 1)⁻¹` converges. -/
theorem summable_inv_absNorm_sub_one_of_isAxiomA_lt_one {ρ : ℝ} (hA : IsAxiomA D ρ)
    (hρ1 : ρ < 1) :
    Summable fun P : HeightOneSpectrum D ↦ ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹ := by
  refine ((hA.summable_inv_absNorm_of_lt_one hρ1).mul_left 2).of_nonneg_of_le
    (fun P ↦ ?_) (fun P ↦ ?_)
  · have hq := two_le_absNorm_asIdeal_real P
    exact inv_nonneg.mpr (by linarith)
  · have hq := two_le_absNorm_asIdeal_real P
    rw [inv_eq_one_div, show 2 * (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
      2 / (Ideal.absNorm P.asIdeal : ℝ) from div_eq_mul_inv 2 _,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Under Axiom A with subcritical exponent `ρ < 1`, the Euler factors `1 + (N(P) - 1)⁻¹` are
multipliable over all height-one prime ideals of `D`. -/
theorem multipliable_one_add_inv_absNorm_sub_one_of_isAxiomA_lt_one {ρ : ℝ} (hA : IsAxiomA D ρ)
    (hρ1 : ρ < 1) :
    Multipliable fun P : HeightOneSpectrum D ↦ 1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹ :=
  Real.multipliable_one_add_of_summable (summable_inv_absNorm_sub_one_of_isAxiomA_lt_one hA hρ1)

/-- Under Axiom A with subcritical exponent `ρ < 1`, every finite product of `1 + (N(P) - 1)⁻¹`
is bounded above by `subcriticalEulerProduct D`. -/
theorem prod_one_add_inv_absNorm_sub_one_le {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1)
    (S : Finset (HeightOneSpectrum D)) :
    ∏ P ∈ S, (1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹) ≤ subcriticalEulerProduct D := by
  let f : HeightOneSpectrum D → ℝ := fun P ↦ 1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹
  have hf1 : ∀ P, 1 ≤ f P := fun P ↦ by
    have hq := two_le_absNorm_asIdeal_real P
    have hinv : 0 ≤ ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    dsimp only [f]
    linarith
  have hf_pos : ∀ P, 0 < f P := fun P ↦ zero_lt_one.trans_le (hf1 P)
  have hlog_sum : Summable fun P : HeightOneSpectrum D ↦ Real.log (f P) :=
    Real.summable_log_one_add_of_summable (summable_inv_absNorm_sub_one_of_isAxiomA_lt_one hA hρ1)
  have hprod_eq : ∏ P ∈ S, f P = Real.exp (∑ P ∈ S, Real.log (f P)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun P _ ↦ (Real.exp_log (hf_pos P)).symm
  rw [subcriticalEulerProduct_def]
  change ∏ P ∈ S, f P ≤ ∏' P, f P
  rw [hprod_eq, ← Real.rexp_tsum_eq_tprod hf_pos hlog_sum]
  exact Real.exp_le_exp.mpr
    (hlog_sum.sum_le_tsum S fun P _ ↦ Real.log_nonneg (hf1 P))

/-- Under Axiom A with subcritical exponent `ρ < 1`, `1 ≤ subcriticalEulerProduct D`. -/
theorem one_le_subcriticalEulerProduct {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    1 ≤ subcriticalEulerProduct D := by
  simpa using prod_one_add_inv_absNorm_sub_one_le hA hρ1 ∅

/-- Under Axiom A with subcritical exponent `ρ < 1`, `subcriticalEulerProduct D` is strictly
positive. -/
theorem subcriticalEulerProduct_pos {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    0 < subcriticalEulerProduct D :=
  zero_lt_one.trans_le (one_le_subcriticalEulerProduct hA hρ1)

private lemma exists_finset_sum_compl_lt {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Finset ι, ∀ t : Finset ι, Disjoint t s₀ → ∑ x ∈ t, f x < δ := by
  classical
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hev := hf.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' x, f x) hδ2))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hev
  have hs₀_lt : ∑' x, f x - δ / 2 < ∑ x ∈ s₀, f x := hs₀ s₀ le_rfl
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_le : ∑ x ∈ t, f x + ∑ x ∈ s₀, f x ≤ ∑' x, f x := by
    rw [← Finset.sum_union ht]
    exact hf.sum_le_tsum (t ∪ s₀) fun x _ ↦ hf_nn x
  linarith

private lemma summable_inv_prod_prime_pow_subcritical (S : Finset (HeightOneSpectrum D)) :
    Summable fun e : S → ℕ ↦ (∏ P : S, (Ideal.absNorm P.1.asIdeal : ℝ) ^ e P)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Summable.of_finite
  | @insert P s hPs ih =>
    let φ : (↥(insert P s) → ℕ) → ℕ × (↥s → ℕ) := fun e ↦
      (e ⟨P, Finset.mem_insert_self P s⟩, fun Q ↦ e ⟨Q.1, Finset.mem_insert_of_mem Q.2⟩)
    have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ funext fun Q ↦ by
      rcases Finset.mem_insert.mp Q.2 with hQP | hQs
      · rw [show Q = ⟨P, Finset.mem_insert_self P s⟩ from Subtype.ext hQP]
        exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨Q.1, hQs⟩
    have hprod_eq : ∀ e : ↥(insert P s) → ℕ,
        (∏ Q : ↥(insert P s), (Ideal.absNorm Q.1.asIdeal : ℝ) ^ e Q)⁻¹ =
          ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ (φ e).1 *
            (∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ (φ e).2 Q)⁻¹ := fun e ↦ by
      let e_ext : HeightOneSpectrum D → ℕ := fun Q ↦
        if h : Q ∈ insert P s then e ⟨Q, h⟩ else 0
      have h1 : ∏ Q : ↥(insert P s), (Ideal.absNorm Q.1.asIdeal : ℝ) ^ e Q =
          ∏ Q ∈ insert P s, (Ideal.absNorm Q.asIdeal : ℝ) ^ e_ext Q := by
        rw [← Finset.prod_coe_sort (insert P s)]
        exact Fintype.prod_congr _ _ fun Q ↦ by simp only [e_ext, dite_eq_left Q.2]
      have h2 : ∏ Q ∈ s, (Ideal.absNorm Q.asIdeal : ℝ) ^ e_ext Q =
          ∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ (φ e).2 Q := by
        rw [← Finset.prod_coe_sort s]
        exact Fintype.prod_congr _ _ fun Q ↦ by
          simp only [e_ext, φ, dite_eq_left (Finset.mem_insert_of_mem Q.2)]
      have hP_eq : (Ideal.absNorm P.asIdeal : ℝ) ^ e_ext P =
          (Ideal.absNorm P.asIdeal : ℝ) ^ (φ e).1 := by
        simp only [e_ext, φ, dite_eq_left (Finset.mem_insert_self P s)]
      rw [h1, Finset.prod_insert hPs, hP_eq, h2, mul_inv, inv_pow]
    have hgeom : Summable fun k : ℕ ↦ ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ k :=
      summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (lt_of_lt_of_le one_lt_two (two_le_absNorm_asIdeal_real P)))
    have hnn : (0 : ℕ × (↥s → ℕ) → ℝ) ≤ fun p ↦ ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ p.1 *
        (∏ Q : ↥s, (Ideal.absNorm Q.1.asIdeal : ℝ) ^ p.2 Q)⁻¹ :=
      fun _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
        (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
    have hprod_sum := (summable_prod_of_nonneg hnn).mpr
      ⟨fun k ↦ ih.mul_left (((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ k),
        by simp_rw [tsum_mul_left]; exact hgeom.mul_right _⟩
    exact (hprod_sum.comp_injective hφ_inj).congr fun e ↦ (hprod_eq e).symm

private lemma summable_inv_absNorm_smooth_subcritical (Y : ℝ) :
    Summable fun J : SubcriticalSmoothIdeal D Y ↦ (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ := by
  classical
  let toExp : SubcriticalSmoothIdeal D Y → (↥(primesLE D Y) → ℕ) := fun J P ↦
    Multiset.count P.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D))
  have hprod_eq : ∀ J : SubcriticalSmoothIdeal D Y,
      ∏ P : ↥(primesLE D Y), P.1.asIdeal ^ toExp J P = (J.1 : Ideal D) := fun J ↦ by
    have hJ0 : (J.1 : Ideal D) ≠ ⊥ := by
      simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero J.1.2
    let m := UniqueFactorizationMonoid.normalizedFactors (J.1 : Ideal D)
    let S_im := (primesLE D Y).image HeightOneSpectrum.asIdeal
    have hsub : m.toFinset ⊆ S_im := fun p hp ↦ by
      have hm := Multiset.mem_toFinset.mp hp
      have hpi := (Ideal.mem_normalizedFactors_iff hJ0).mp hm
      let P₀ : HeightOneSpectrum D := ⟨p, hpi.1, by
        simpa only [Submodule.zero_eq_bot] using
          UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm⟩
      exact Finset.mem_image.mpr ⟨P₀, mem_primesLE.mpr
        (J.2 P₀ (mem_idealPrimeFactors_iff.mpr (Ideal.dvd_iff_le.mpr hpi.2))), rfl⟩
    exact ((Finset.prod_image (f := fun p ↦ p ^ Multiset.count p m)
      (fun _ _ _ _ h ↦ HeightOneSpectrum.asIdeal_injective h)).trans
        (Finset.prod_coe_sort (primesLE D Y) _).symm).symm.trans
      ((Finset.prod_multiset_count_of_subset m S_im hsub).symm.trans
        (Ideal.prod_normalizedFactors_eq_self hJ0))
  have hinj : Function.Injective toExp := fun J₁ J₂ h ↦
    Subtype.ext (Subtype.ext (by rw [← hprod_eq J₁, ← hprod_eq J₂, h]))
  have hnorm_eq : ∀ J : SubcriticalSmoothIdeal D Y, (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ =
      (∏ P : ↥(primesLE D Y), (Ideal.absNorm P.1.asIdeal : ℝ) ^ toExp J P)⁻¹ := fun J ↦ by
    have hn : Ideal.absNorm (J.1 : Ideal D) =
        ∏ P : ↥(primesLE D Y), Ideal.absNorm P.1.asIdeal ^ toExp J P := by
      rw [← hprod_eq J, map_prod]; exact Finset.prod_congr rfl fun P _ ↦ map_pow _ _ _
    rw [hn, Nat.cast_prod]; simp_rw [Nat.cast_pow]
  simp_rw [hnorm_eq]
  exact (summable_inv_prod_prime_pow_subcritical (primesLE D Y)).comp_injective hinj

private lemma exists_finset_smooth_tail_lt (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ (2 : ℝ), ∀ (U : Finset (Ideal D)⁰),
      (∀ J ∈ U, ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y) →
      (∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ)) →
      ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ < δ := by
  classical
  obtain ⟨G₀, hG₀_tail⟩ := exists_finset_sum_compl_lt
    (summable_inv_absNorm_smooth_subcritical (D := D) Y) (fun _ ↦ by positivity) hδ
  let M : ℝ := max 2 ((G₀.sup fun J ↦ Ideal.absNorm (J.1 : Ideal D) : ℕ) + 1 : ℝ)
  refine ⟨M, le_max_left _ _, fun U hU_smooth hU_ge ↦ ?_⟩
  let V : Finset (SubcriticalSmoothIdeal D Y) :=
    Finset.univ.image fun J : ↥U ↦ (⟨J.1, hU_smooth J.1 J.2⟩ : SubcriticalSmoothIdeal D Y)
  have hV_disj : Disjoint V G₀ := Finset.disjoint_left.mpr fun J hJV hJG ↦ by
    obtain ⟨J₀, _, rfl⟩ := Finset.mem_image.mp hJV
    have hnat := Nat.lt_succ_of_le (Finset.le_sup
      (f := fun J : SubcriticalSmoothIdeal D Y ↦ Ideal.absNorm (J.1 : Ideal D)) hJG)
    have hlt : (Ideal.absNorm (J₀.1 : Ideal D) : ℝ) < M :=
      (by exact_mod_cast hnat : (Ideal.absNorm (J₀.1 : Ideal D) : ℝ) <
        ((G₀.sup fun J ↦ Ideal.absNorm (J.1 : Ideal D) : ℕ) : ℝ) + 1).trans_le (le_max_right _ _)
    linarith [hU_ge J₀.1 J₀.2]
  have hU_eq_V : ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ =
      ∑ J ∈ V, (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹ := by
    rw [← Finset.sum_attach U (fun J ↦ (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹),
      ← Finset.univ_eq_attach]
    exact (Finset.sum_image
      (f := fun J : SubcriticalSmoothIdeal D Y ↦ (Ideal.absNorm (J.1 : Ideal D) : ℝ)⁻¹)
      (g := fun J : ↥U ↦ (⟨J.1, hU_smooth J.1 J.2⟩ : SubcriticalSmoothIdeal D Y))
      fun _ _ _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : SubcriticalSmoothIdeal D Y → (Ideal D)⁰) h)).symm
  rw [hU_eq_V]; exact hG₀_tail V hV_disj

private lemma subcritical_small_stage_sum_lt {Λ : Type*} [Fintype Λ] (a₀ : Λ → D)
    (I : Λ → (Ideal D)⁰) {Y : ℝ} {s : ℕ} (hs : 1 ≤ s) (hmult : coveringMultiplicity I ≤ s)
    {M : ℝ} (hM : ∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) {δ : ℝ}
    (hU_tail : ∀ U : Finset (Ideal D)⁰,
      (∀ J ∈ U, ∀ P ∈ idealPrimeFactors J, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y) →
      (∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ)) →
      ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ < δ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (stageCount I) ↦
        (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y),
      stageMoment1 a₀ I 0 i < (s : ℝ) * δ := by
  classical
  have hθ0 : ∀ j : Fin (stageCount I), (0 : Fin (stageCount I) → ℝ) j ∈ Set.Icc 0 (1 / 2) :=
    fun _ ↦ by simp [Set.mem_Icc]
  have hnu0 : ∀ J : Ideal D, distortNu I 0 J = 1 := fun J ↦ by
    rw [distortNu_def]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  let S_sm := Finset.univ.filter fun i : Fin (stageCount I) ↦
    (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y
  have hstage : ∀ i ∈ S_sm, stageMoment1 a₀ I 0 i ≤
      ∑ l ∈ stageIndices I i, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ := fun i _ ↦ by
    refine (stageMoment1_le_sharp a₀ I hθ0 i).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    rw [hnu0, one_div, absNorm_eq_absNorm_stagePrefix_mul_of_mem_stageIndices I i hl,
      Nat.cast_mul, Nat.cast_pow]
    exact le_of_eq (by ring)
  let B : Finset Λ := S_sm.biUnion (stageIndices I)
  have hdisj : (S_sm : Set (Fin (stageCount I))).PairwiseDisjoint (stageIndices I) :=
    fun _ _ _ _ h ↦ stageIndices_disjoint I h
  have hsum_B : ∑ i ∈ S_sm, stageMoment1 a₀ I 0 i ≤
      ∑ l ∈ B, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ :=
    (Finset.sum_le_sum hstage).trans_eq (Finset.sum_biUnion hdisj).symm
  let U : Finset (Ideal D)⁰ := B.image I
  have hfib : ∑ l ∈ B, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ ≤
      (s : ℝ) * ∑ J ∈ U, (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := B) (t := U) (g := I)
        (fun l hl ↦ Finset.mem_image_of_mem I hl), Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    have hcongr : ∑ l ∈ B with I l = J, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ =
        ∑ _l ∈ B.filter (fun l ↦ I l = J), (Ideal.absNorm (J : Ideal D) : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        ((card_filter_le_coveringMultiplicity I J).trans hmult)
  have hU_smooth : ∀ J ∈ U, ∀ P ∈ idealPrimeFactors J,
      (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := fun J hJ ↦ by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨i, hi, hli⟩ := Finset.mem_biUnion.mp hl
    exact stageIndices_smooth_of_norm_le I (Finset.mem_filter.mp hi).2 hli
  have hU_ge : ∀ J ∈ U, M ≤ (Ideal.absNorm (J : Ideal D) : ℝ) := fun J hJ ↦ by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hM l
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  exact (hsum_B.trans hfib).trans_lt (mul_lt_mul_of_pos_left (hU_tail U hU_smooth hU_ge) hs_pos)

/-- Subcritical Axiom A covering-density theorem: under `IsAxiomA D ρ` with `ρ < 1`, for every
multiplicity bound `s ≥ 1` and every `ε > 0` there exists `M` such that every finite family
`{a_λ + I_λ}` of multiplicity at most `s` with `N(I_λ) ≥ M` has uncovered periodic density at
least `1 - ε`. -/
theorem periodicDensity_uncoveredSet_ge_of_subcritical
    {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰),
      coveringMultiplicity I ≤ s →
      (∀ l : Λ, M ≤ (Ideal.absNorm (I l : Ideal D) : ℝ)) →
      1 - ε ≤ periodicDensity D (uncoveredSet a₀ I) := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hC_pos : 0 < subcriticalEulerProduct D := subcriticalEulerProduct_pos hA hρ1
  have hsC_pos : 0 < (s : ℝ) * subcriticalEulerProduct D := mul_pos hs_pos hC_pos
  have hf_nn : ∀ P : HeightOneSpectrum D, 0 ≤ ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹ := fun P ↦ by
    have hq := two_le_absNorm_asIdeal_real P
    exact inv_nonneg.mpr (by linarith)
  obtain ⟨F₀, hF₀_tail⟩ := exists_finset_sum_compl_lt
    (summable_inv_absNorm_sub_one_of_isAxiomA_lt_one hA hρ1) hf_nn
    (div_pos (half_pos hε) hsC_pos)
  let Y : ℝ := (F₀.sup fun P ↦ Ideal.absNorm P.asIdeal : ℕ)
  have hF₀ : ∀ P ∈ F₀, (Ideal.absNorm P.asIdeal : ℝ) ≤ Y := fun P hP ↦
    Nat.cast_le.mpr (Finset.le_sup (f := fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) hP)
  obtain ⟨M, hM2, hU_tail⟩ := exists_finset_smooth_tail_lt (D := D) Y
    (div_pos (half_pos hε) hs_pos)
  refine ⟨M, fun {Λ} _ a₀ I hmult hI ↦ ?_⟩
  have hI_top : ∀ l : Λ, (I l : Ideal D) ≠ ⊤ := fun l htop ↦ by
    have h2 : (2 : ℝ) ≤ Ideal.absNorm (I l : Ideal D) := hM2.trans (hI l)
    rw [htop, Ideal.absNorm_top, Nat.cast_one] at h2
    linarith
  have hθ0 : ∀ j : Fin (stageCount I), (0 : Fin (stageCount I) → ℝ) j ∈ Set.Icc 0 (1 / 2) :=
    fun _ ↦ by simp [Set.mem_Icc]
  let S_lg := Finset.univ.filter fun i : Fin (stageCount I) ↦
    ¬ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y
  have hlg_term : ∀ i ∈ S_lg, stageMoment1 a₀ I 0 i ≤
      ((s : ℝ) * subcriticalEulerProduct D) *
        ((Ideal.absNorm (stagePrime I i).asIdeal : ℝ) - 1)⁻¹ := fun i _ ↦ by
    have hm1 := stageMoment1_le_prod a₀ I hmult hθ0 i
    let S_i := Finset.univ.filter fun j : Fin (stageCount I) ↦ j.1 < i.1
    have hinj_i : Set.InjOn (stagePrime I) S_i := fun x _ y _ h ↦ stagePrime_injective I h
    have hprod_le :
        (∏ j ∈ S_i, (1 + 1 / ((1 - (0 : Fin (stageCount I) → ℝ) j) *
          ((stagePrime I j).asIdeal.absNorm - 1 : ℝ)))) ≤ subcriticalEulerProduct D := by
      have hrew : (∏ j ∈ S_i, (1 + 1 / ((1 - (0 : Fin (stageCount I) → ℝ) j) *
          ((stagePrime I j).asIdeal.absNorm - 1 : ℝ)))) =
          ∏ P ∈ S_i.image (stagePrime I), (1 + ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹) := by
        rw [Finset.prod_image hinj_i]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [one_div]
      rw [hrew]
      exact prod_one_add_inv_absNorm_sub_one_le hA hρ1 _
    have hqi : (2 : ℝ) ≤ Ideal.absNorm (stagePrime I i).asIdeal :=
      two_le_absNorm_asIdeal_real (stagePrime I i)
    calc stageMoment1 a₀ I 0 i
        ≤ (s : ℝ) / ((stagePrime I i).asIdeal.absNorm - 1 : ℝ) * subcriticalEulerProduct D :=
          hm1.trans (mul_le_mul_of_nonneg_left hprod_le
            (div_nonneg (Nat.cast_nonneg s) (by linarith)))
      _ = ((s : ℝ) * subcriticalEulerProduct D) *
            ((Ideal.absNorm (stagePrime I i).asIdeal : ℝ) - 1)⁻¹ := by ring
  let T : Finset (HeightOneSpectrum D) := S_lg.image (stagePrime I)
  have hT_disj : Disjoint T F₀ := Finset.disjoint_left.mpr fun P hPT hPF ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hPT
    exact (Finset.mem_filter.mp hi).2 (hF₀ _ hPF)
  have hinj_lg : Set.InjOn (stagePrime I) S_lg := fun x _ y _ h ↦ stagePrime_injective I h
  have hsum_lg : ∑ i ∈ S_lg, stageMoment1 a₀ I 0 i < ε / 2 := by
    calc ∑ i ∈ S_lg, stageMoment1 a₀ I 0 i
        ≤ ∑ i ∈ S_lg, ((s : ℝ) * subcriticalEulerProduct D) *
            ((Ideal.absNorm (stagePrime I i).asIdeal : ℝ) - 1)⁻¹ := Finset.sum_le_sum hlg_term
      _ = ((s : ℝ) * subcriticalEulerProduct D) *
            ∑ P ∈ T, ((Ideal.absNorm P.asIdeal : ℝ) - 1)⁻¹ := by
          rw [← Finset.mul_sum, Finset.sum_image hinj_lg]
      _ < ((s : ℝ) * subcriticalEulerProduct D) *
            ((ε / 2) / ((s : ℝ) * subcriticalEulerProduct D)) :=
          mul_lt_mul_of_pos_left (hF₀_tail T hT_disj) hsC_pos
      _ = ε / 2 := mul_div_cancel₀ _ hsC_pos.ne'
  have hsum_sm : ∑ i ∈ Finset.univ.filter (fun i : Fin (stageCount I) ↦
        (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y),
      stageMoment1 a₀ I 0 i < ε / 2 := by
    refine (subcritical_small_stage_sum_lt a₀ I hs hmult hI hU_tail).trans_eq ?_
    exact mul_div_cancel₀ _ hs_pos.ne'
  have hsum_all : ∑ i : Fin (stageCount I), periodicDensity D (stageSet a₀ I i) < ε := by
    simp_rw [periodicDensity_stageSet_eq_stageMoment1_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (stageCount I) ↦ (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ Y)]
    linarith
  have hper_stage : ∀ i : Fin (stageCount I), IsPeriodic D (stageSet a₀ I i) := fun i ↦
    ⟨stageModulus I (i.1 + 1), isPeriodicMod_stageSet a₀ I i⟩
  have hunion_lt : periodicDensity D (⋃ i : Fin (stageCount I), stageSet a₀ I i) < ε :=
    (periodicDensity_iUnion_le hper_stage).trans_lt hsum_all
  have huncov : periodicDensity D (uncoveredSet a₀ I) =
      1 - periodicDensity D (⋃ i : Fin (stageCount I), stageSet a₀ I i) := by
    rw [uncoveredSet_eq_compl_iUnion_stageSet a₀ I hI_top,
      periodicDensity_compl (isPeriodic_iUnion hper_stage)]
  linarith

end SubcriticalRegime

/-! ### Non-degenerate intended-domain and equal-norm covering witnesses -/

section NonemptyDensityUpperBound

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]
  [Finite Λ] [Nonempty Λ]

/-- Any nonempty finite family of residue cosets leaves an uncovered set of periodic density
strictly less than `1`. -/
theorem periodicDensity_uncoveredSet_lt_one_of_nonempty (a₀ : Λ → D) (I : Λ → (Ideal D)⁰) :
    periodicDensity D (uncoveredSet a₀ I) < 1 := by
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  have hsub : uncoveredSet a₀ I ⊆ (coset (a₀ l₀) (I l₀ : Ideal D))ᶜ := fun x hx hx₀ ↦
    (mem_uncoveredSet_iff a₀ I x).mp hx l₀ hx₀
  have hle := periodicDensity_mono (isPeriodic_uncoveredSet a₀ I)
    (isPeriodic_coset (a₀ l₀) (I l₀)).compl hsub
  rw [periodicDensity_compl (isPeriodic_coset (a₀ l₀) (I l₀)), periodicDensity_coset] at hle
  have hpos : 0 < (Ideal.absNorm (I l₀ : Ideal D) : ℝ)⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans_le (one_le_absNorm_real (I l₀)))
  linarith

end NonemptyDensityUpperBound

section IntendedDomainWitnesses

/-- In the ring of integers `𝓞 L` of any fourth cyclotomic extension `L` of `ℚ` (i.e. `ℤ[i]`),
there exist two distinct height-one prime ideals sharing the same absolute norm `5`. -/
theorem exists_ne_heightOneSpectrum_absNorm_eq_five
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {4} ℚ L] :
    ∃ P₁ P₂ : HeightOneSpectrum (𝓞 L),
      P₁ ≠ P₂ ∧ Ideal.absNorm P₁.asIdeal = 5 ∧ Ideal.absNorm P₂.asIdeal = 5 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ L
  let θ : 𝓞 L := hζ.toInteger
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 + 1 := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hgen : Algebra.adjoin ℚ {(θ : L)} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hn₁ : Ideal.absNorm (Ideal.span {2 + θ}) = 5 :=
    TauCeti.NumberField.GaussianRationals.absNorm_span_two_add hmin hgen
  have hn₂ : Ideal.absNorm (Ideal.span {2 - θ}) = 5 :=
    TauCeti.NumberField.GaussianRationals.absNorm_span_two_sub hmin hgen
  have hne : Ideal.span {2 + θ} ≠ Ideal.span {2 - θ} :=
    TauCeti.NumberField.GaussianRationals.span_two_add_ne_span_two_sub hmin
  have hirr : Irreducible (5 : ℕ) := (Nat.irreducible_iff_nat_prime 5).mpr Nat.prime_five
  let P₁ : HeightOneSpectrum (𝓞 L) :=
    ⟨Ideal.span {2 + θ}, Ideal.isPrime_of_irreducible_absNorm (hn₁ ▸ hirr),
      fun h ↦ by simp [h] at hn₁⟩
  let P₂ : HeightOneSpectrum (𝓞 L) :=
    ⟨Ideal.span {2 - θ}, Ideal.isPrime_of_irreducible_absNorm (hn₂ ▸ hirr),
      fun h ↦ by simp [h] at hn₂⟩
  exact ⟨P₁, P₂, fun h ↦ hne (congrArg HeightOneSpectrum.asIdeal h), hn₁, hn₂⟩

private lemma exists_pow_five_div_ge (M c : ℝ) (hc : 0 < c) :
    ∃ r : ℕ, 1 ≤ r ∧ M ≤ (5 : ℝ) ^ r / c := by
  have htend : Tendsto (fun r : ℕ ↦ (5 : ℝ) ^ r / c) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5)).atTop_div_const hc
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop M)
  exact ⟨max r₀ 1, le_max_right r₀ 1, hr₀ (max r₀ 1) (le_max_left r₀ 1)⟩

/-- Multiplicity-one equal-norm covering witness over `𝓞 L` (`IsCyclotomicExtension {4} ℚ L`):
for every `ε > 0`, `K > 1`, `s ≥ 1`, and threshold `M₀`, there exist `c > 0`, `n ≥ M₀`, and a
two-class covering family `(a₀, I)` on `𝓞 L` of multiplicity `1` (`I 0 ≠ I 1`) whose two moduli
have equal norms inside `(n, K * n]` and whose uncovered periodic density satisfies both the
explicit weighted lower bound, `c ≤ d(R)`, and `d(R) < 1`. -/
theorem exists_equal_norm_covering_interval_witness
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {4} ℚ L]
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) (M₀ : ℝ) :
    ∃ c > 0, ∃ n ≥ M₀, ∃ (a₀ : Fin 2 → 𝓞 L) (I : Fin 2 → (Ideal (𝓞 L))⁰),
      coveringMultiplicity I = 1 ∧
      I 0 ≠ I 1 ∧
      Ideal.absNorm (I 0 : Ideal (𝓞 L)) = Ideal.absNorm (I 1 : Ideal (𝓞 L)) ∧
      (∀ l : Fin 2, n < (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ∧
        (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ≤ K * n) ∧
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Fin 2,
        idealWeightOfFun (𝓞 L) (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ)) ≤
        periodicDensity (𝓞 L) (uncoveredSet a₀ I) ∧
      c ≤ periodicDensity (𝓞 L) (uncoveredSet a₀ I) ∧
      periodicDensity (𝓞 L) (uncoveredSet a₀ I) < 1 := by
  obtain ⟨M₁, hM₁⟩ := periodicDensity_uncoveredSet_ge_explicitWeight_ringOfIntegers L hε hs
  obtain ⟨M₂, c, hc_pos, hM₂⟩ :=
    periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_ringOfIntegers L hε hK hs
  obtain ⟨P₁, P₂, hP_ne, hN₁, hN₂⟩ := exists_ne_heightOneSpectrum_absNorm_eq_five L
  let mid : ℝ := (K + 1) / 2
  have hmid_gt : 1 < mid := by dsimp only [mid]; linarith
  have hmid_le : mid ≤ K := by dsimp only [mid]; linarith
  have hmid_pos : 0 < mid := zero_lt_one.trans hmid_gt
  let M_all : ℝ := max M₀ (max M₁ M₂)
  obtain ⟨r, hr1, hrM⟩ := exists_pow_five_div_ge M_all mid hmid_pos
  let n : ℝ := (5 : ℝ) ^ r / mid
  let a₀ : Fin 2 → 𝓞 L := ![0, 1]
  let I : Fin 2 → (Ideal (𝓞 L))⁰ := ![P₁.primeIdealPow r, P₂.primeIdealPow r]
  have hI_ne : I 0 ≠ I 1 := by
    intro heq
    have hpow : P₁.asIdeal ^ r = P₂.asIdeal ^ r := by
      simpa only [I, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        HeightOneSpectrum.coe_primeIdealPow] using congrArg Subtype.val heq
    have hdvd : P₁.asIdeal ∣ P₂.asIdeal :=
      P₁.prime.dvd_of_dvd_pow (hpow ▸ dvd_pow_self P₁.asIdeal (by omega))
    exact hP_ne (HeightOneSpectrum.ext
      (P₂.isMaximal.eq_of_le P₁.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm)
  have hinj : Function.Injective I := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hI_ne
    · exact absurd hij.symm hI_ne
    · rfl
  have hmult1 : coveringMultiplicity I = 1 :=
    le_antisymm ((coveringMultiplicity_le_one_iff_injective I).mpr hinj)
      (coveringMultiplicity_pos_of_nonempty I)
  have hnorm_val : ∀ l : Fin 2, Ideal.absNorm (I l : Ideal (𝓞 L)) = 5 ^ r := fun l ↦ by
    fin_cases l
    · simp [I, HeightOneSpectrum.coe_primeIdealPow, hN₁]
    · simp [I, HeightOneSpectrum.coe_primeIdealPow, hN₂]
  have hIoc : ∀ l : Fin 2, n < (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ∧
      (Ideal.absNorm (I l : Ideal (𝓞 L)) : ℝ) ≤ K * n := fun l ↦ by
    rw [hnorm_val l, Nat.cast_pow, Nat.cast_ofNat]
    have h5r_pos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [n]
      exact div_lt_self h5r_pos hmid_gt
    · dsimp only [n]
      calc (5 : ℝ) ^ r = mid * ((5 : ℝ) ^ r / mid) := (mul_div_cancel₀ _ hmid_pos.ne').symm
        _ ≤ K * ((5 : ℝ) ^ r / mid) :=
            mul_le_mul_of_nonneg_right hmid_le (div_pos h5r_pos hmid_pos).le
  have hn_M₀ : M₀ ≤ n := (le_max_left M₀ _).trans hrM
  have hn_M₁ : M₁ ≤ n := ((le_max_left M₁ M₂).trans (le_max_right M₀ _)).trans hrM
  have hn_M₂ : M₂ ≤ n := ((le_max_right M₁ M₂).trans (le_max_right M₀ _)).trans hrM
  have hmult_s : coveringMultiplicity I ≤ s := hmult1.le.trans hs
  exact ⟨c, hc_pos, n, hn_M₀, a₀, I, hmult1, hI_ne, by rw [hnorm_val 0, hnorm_val 1], hIoc,
    hM₁ a₀ I hmult_s (fun l ↦ hn_M₁.trans (hIoc l).1.le),
    hM₂ n hn_M₂ a₀ I hmult_s hIoc,
    periodicDensity_uncoveredSet_lt_one_of_nonempty a₀ I⟩

/-- Concrete unconditional specialization of `exists_equal_norm_covering_interval_witness` to the
Gaussian rational field `CyclotomicField 4 ℚ` (`𝓞 (CyclotomicField 4 ℚ) ≅ ℤ[i]`). -/
theorem exists_equal_norm_covering_interval_witness_cyclotomicFour
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s) (M₀ : ℝ) :
    ∃ c > 0, ∃ n ≥ M₀,
      ∃ (a₀ : Fin 2 → 𝓞 (CyclotomicField 4 ℚ))
        (I : Fin 2 → (Ideal (𝓞 (CyclotomicField 4 ℚ)))⁰),
        coveringMultiplicity I = 1 ∧
        I 0 ≠ I 1 ∧
        Ideal.absNorm (I 0 : Ideal (𝓞 (CyclotomicField 4 ℚ))) =
          Ideal.absNorm (I 1 : Ideal (𝓞 (CyclotomicField 4 ℚ))) ∧
        (∀ l : Fin 2, n < (Ideal.absNorm (I l : Ideal (𝓞 (CyclotomicField 4 ℚ))) : ℝ) ∧
          (Ideal.absNorm (I l : Ideal (𝓞 (CyclotomicField 4 ℚ))) : ℝ) ≤ K * n) ∧
        (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Fin 2,
          idealWeightOfFun (𝓞 (CyclotomicField 4 ℚ)) (explicitWeightFun ε) (I l) /
            (Ideal.absNorm (I l : Ideal (𝓞 (CyclotomicField 4 ℚ))) : ℝ)) ≤
          periodicDensity (𝓞 (CyclotomicField 4 ℚ)) (uncoveredSet a₀ I) ∧
        c ≤ periodicDensity (𝓞 (CyclotomicField 4 ℚ)) (uncoveredSet a₀ I) ∧
        periodicDensity (𝓞 (CyclotomicField 4 ℚ)) (uncoveredSet a₀ I) < 1 := by
  have hcyc : @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _
      DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ
    exact Subsingleton.elim _ _
  exact @exists_equal_norm_covering_interval_witness (CyclotomicField 4 ℚ) _ _ hcyc
    ε hε K hK s hs M₀

/-- Concrete non-degenerate joint-satisfiability witness over `ℤ`: for every `ε > 0`, `K > 1`,
`s ≥ 1`, cardinality `m ≥ 1`, and threshold `M₀`, there exist `c > 0`, `n ≥ M₀`, and an explicit
`m`-element family `(a₀, I)` of pairwise distinct proper ideals of `ℤ` (`coveringMultiplicity I =
1`) with norms in `(n, K * n]` jointly satisfying the explicit weighted density bound, the uniform
interval density bound `c ≤ d(R)`, and `d(R) < 1`. -/
theorem exists_nondegenerate_covering_weighted_density_witness
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 1 < K) {s : ℕ} (hs : 1 ≤ s)
    {m : ℕ} (hm : 1 ≤ m) (M₀ : ℝ) :
    ∃ c > 0, ∃ n ≥ M₀, ∃ (a₀ : Fin m → ℤ) (I : Fin m → (Ideal ℤ)⁰),
      coveringMultiplicity I = 1 ∧
      (∀ l : Fin m, (I l : Ideal ℤ) ≠ ⊤) ∧
      (∀ l : Fin m, n < (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ∧
        (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ≤ K * n) ∧
      (1 / 2 : ℝ) * Real.exp (-4 * ∑ l : Fin m,
        idealWeightOfFun ℤ (explicitWeightFun ε) (I l) /
          (Ideal.absNorm (I l : Ideal ℤ) : ℝ)) ≤
        periodicDensity ℤ (uncoveredSet a₀ I) ∧
      c ≤ periodicDensity ℤ (uncoveredSet a₀ I) ∧
      periodicDensity ℤ (uncoveredSet a₀ I) < 1 := by
  obtain ⟨M₁, hM₁⟩ := periodicDensity_uncoveredSet_ge_explicitWeight_int hε hs
  obtain ⟨M₂, c, hc_pos, hM₂⟩ :=
    periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight_int hε hK hs
  have hK1 : 0 < K - 1 := sub_pos.mpr hK
  let B : ℝ := max (max M₀ (max M₁ M₂)) (max 2 ((m : ℝ) / (K - 1)))
  let N : ℕ := ⌈B⌉₊ + 1
  have hB_le_N : B ≤ (N : ℝ) := by
    dsimp only [N]
    exact (Nat.le_ceil B).trans (by push_cast; linarith)
  have hN_pos : 1 ≤ N := by omega
  let a₀ : Fin m → ℤ := fun l ↦ (l.1 : ℤ)
  let I : Fin m → (Ideal ℤ)⁰ := fun l ↦
    ⟨Ideal.span {((N + l.1 + 1 : ℕ) : ℤ)}, by
      rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot, ne_eq,
        Ideal.span_singleton_eq_bot]
      exact_mod_cast (by omega : N + l.1 + 1 ≠ 0)⟩
  have hnorm_I : ∀ l : Fin m, Ideal.absNorm (I l : Ideal ℤ) = N + l.1 + 1 := fun l ↦ by
    dsimp only [I]
    rw [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  have hinj : Function.Injective I := fun l₁ l₂ h ↦ by
    have hn_eq : Ideal.absNorm (I l₁ : Ideal ℤ) = Ideal.absNorm (I l₂ : Ideal ℤ) :=
      congrArg (fun J : (Ideal ℤ)⁰ ↦ Ideal.absNorm (J : Ideal ℤ)) h
    rw [hnorm_I l₁, hnorm_I l₂] at hn_eq
    exact Fin.ext (by omega)
  have hne_fin : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmult1 : coveringMultiplicity I = 1 :=
    le_antisymm ((coveringMultiplicity_le_one_iff_injective I).mpr hinj)
      (coveringMultiplicity_pos_of_nonempty I)
  have hI_proper : ∀ l : Fin m, (I l : Ideal ℤ) ≠ ⊤ := fun l htop ↦ by
    have hn1 : Ideal.absNorm (I l : Ideal ℤ) = 1 := by rw [htop, Ideal.absNorm_top]
    rw [hnorm_I l] at hn1
    omega
  have hm_le : (m : ℝ) ≤ (K - 1) * (N : ℝ) := by
    have hdiv : (m : ℝ) / (K - 1) ≤ (N : ℝ) :=
      ((le_max_right 2 _).trans (le_max_right _ _)).trans hB_le_N
    rwa [div_le_iff₀ hK1, mul_comm] at hdiv
  have hIoc : ∀ l : Fin m, (N : ℝ) < (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ∧
      (Ideal.absNorm (I l : Ideal ℤ) : ℝ) ≤ K * (N : ℝ) := fun l ↦ by
    rw [hnorm_I l]
    have hl_le : (l.1 + 1 : ℕ) ≤ m := l.2
    have hl_real : ((l.1 : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hl_le
    push_cast
    refine ⟨by linarith, ?_⟩
    calc (N : ℝ) + (l.1 : ℝ) + 1 ≤ (N : ℝ) + (m : ℝ) := by linarith
      _ ≤ (N : ℝ) + (K - 1) * (N : ℝ) := by linarith
      _ = K * (N : ℝ) := by ring
  have hn_M₀ : M₀ ≤ (N : ℝ) := ((le_max_left M₀ _).trans (le_max_left _ _)).trans hB_le_N
  have hn_M₁ : M₁ ≤ (N : ℝ) :=
    (((le_max_left M₁ M₂).trans (le_max_right M₀ _)).trans (le_max_left _ _)).trans hB_le_N
  have hn_M₂ : M₂ ≤ (N : ℝ) :=
    (((le_max_right M₁ M₂).trans (le_max_right M₀ _)).trans (le_max_left _ _)).trans hB_le_N
  have hmult_s : coveringMultiplicity I ≤ s := hmult1.le.trans hs
  exact ⟨c, hc_pos, (N : ℝ), hn_M₀, a₀, I, hmult1, hI_proper, hIoc,
    hM₁ a₀ I hmult_s (fun l ↦ hn_M₁.trans (hIoc l).1.le),
    hM₂ (N : ℝ) hn_M₂ a₀ I hmult_s hIoc,
    periodicDensity_uncoveredSet_lt_one_of_nonempty a₀ I⟩

end IntendedDomainWitnesses

end Papers.arxiv_2610_35139
