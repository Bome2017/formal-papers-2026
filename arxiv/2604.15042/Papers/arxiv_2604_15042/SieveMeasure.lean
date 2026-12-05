module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_15042.CRTExpansion
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveIntegral

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Sieve Probability Measure and Normalization Asymptotics

This module constructs the discrete probability measure `Papers.arxiv_2604_15042.sieveMeasure`
induced by the Maynard-type sieve weights `Papers.arxiv_2604_15042.sieveWeight` for both signed
shifts $\sigma \in \{\mathrm{false}, \mathrm{true}\}$, establishes its probability, support,
integration, and Proposition `prop:mainpropaxioms` part (A) properties, and proves the uniform
normalization asymptotic `Papers.arxiv_2604_15042.eventually_sieveMass_asymp` (Lemma
`\label{lem:sieve-integral}`, equation `\eqref{eq:sieve-normalization}`), matching
`arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.sieveMass`, `Papers.arxiv_2604_15042.sieveMass_def`: total sieve
  weight $P(1) = \sum_{n \in [x, 2x]} \nu(n)$.
- `Papers.arxiv_2604_15042.sieveMeasure`, `Papers.arxiv_2604_15042.sieveMeasure_def`,
  `Papers.arxiv_2604_15042.instIsProbabilityMeasureSieveMeasure`: discrete probability measure
  weighted by $\nu(n) / P(1)$ (with fallback `Measure.dirac 0` outside the positive-mass regime).
- `Papers.arxiv_2604_15042.integrable_sieveMeasure`,
  `Papers.arxiv_2604_15042.integral_sieveMeasure`,
  `Papers.arxiv_2604_15042.sieveMeasure_real_apply`,
  `Papers.arxiv_2604_15042.sieveMeasure_real_dvd_eq`: exact evaluation of probabilities and
  expectations against `sieveWeight` and `sieveSum`.
- `Papers.arxiv_2604_15042.sieveMeasure_support_eq_one`,
  `Papers.arxiv_2604_15042.ae_sieveMeasure_support`: almost-sure containment in $[x, 2x]$ and
  divisibility by $W = \prod_{p \le w} p^4$ (Proposition `\label{prop:mainpropaxioms}` part (A)).
- `Papers.arxiv_2604_15042.eventually_sieveMass_asymp`: normalization asymptotic
  $P(1) = (1 + o(1)) \frac{x}{W} \mathrm{sieveMainProd}(x, A)$ and lower bound
  $P(1) \ge \frac{1}{2} x^{38/100}$.
- `Papers.arxiv_2604_15042.sieveMeasure_real_dvd_le_of_crt`: pointwise CRT bridge bound with
  $4 x^{-35/100}$ remainder.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.1 (`\label{sec:mainpropsetup}`,
  `prop:mainpropaxioms` (A)): `Papers.arxiv_2604_15042.sieveMeasure`,
  `Papers.arxiv_2604_15042.sieveMeasure_support_eq_one`,
  `Papers.arxiv_2604_15042.ae_sieveMeasure_support`.
- `main__1_.tex` (v3), Subsection 6.2 (`\label{lem:sieve-integral}`,
  equation `\eqref{eq:sieve-normalization}`):
  `Papers.arxiv_2604_15042.eventually_sieveMass_asymp`,
  `Papers.arxiv_2604_15042.sieveMeasure_real_dvd_le_of_crt`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Total Sieve Mass and Discrete Probability Measure -/

section MeasureDef

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, add_apply, ih]

private lemma integrable_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integral_zero_measure]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his,
      integral_add_measure (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_measure fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Total sieve mass `P(1) = ∑_{n ∈ [x, 2x]} sieveWeight η σ x A n` for
`η = gevreyAutoconvBumpTilted`. -/
@[expose] noncomputable def sieveMass (σ : Bool) (x A : ℝ) : ℝ :=
  sieveSum gevreyAutoconvBumpTilted σ x A 1 1

/-- Defining equation for `sieveMass`. -/
lemma sieveMass_def (σ : Bool) (x A : ℝ) :
    sieveMass σ x A = sieveSum gevreyAutoconvBumpTilted σ x A 1 1 := rfl

/-- `sieveMass σ x A` equals the sum of `sieveWeight` over `Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊`. -/
lemma sieveMass_eq_sum (σ : Bool) (x A : ℝ) :
    sieveMass σ x A =
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, sieveWeight gevreyAutoconvBumpTilted σ x A n :=
  sieveSum_one_eq_sum_sieveWeight gevreyAutoconvBumpTilted σ x A 1

/-- `sieveMass σ x A` equals `sieveSum gevreyAutoconvBumpTilted σ x A kStar 1` for every `kStar`. -/
lemma sieveMass_eq_sieveSum_one (σ : Bool) (x A : ℝ) (kStar : ℕ) :
    sieveMass σ x A = sieveSum gevreyAutoconvBumpTilted σ x A kStar 1 := by
  rw [sieveMass_eq_sum, sieveSum_one_eq_sum_sieveWeight]

/-- `sieveMass σ x A` is everywhere nonnegative. -/
theorem sieveMass_nonneg (σ : Bool) (x A : ℝ) : 0 ≤ sieveMass σ x A :=
  sieveSum_nonneg gevreyAutoconvBumpTilted σ x A 1 1

/-- Discrete sieve probability measure on `ℕ` weighted by `ν(n) / P(1)`, with fallback
`Measure.dirac 0` when `sieveMass σ x A ≤ 0`. -/
@[expose] noncomputable def sieveMeasure (σ : Bool) (x A : ℝ) : Measure ℕ :=
  if 0 < sieveMass σ x A then
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) •
        Measure.dirac n
  else Measure.dirac 0

/-- Defining equation for `sieveMeasure`. -/
lemma sieveMeasure_def (σ : Bool) (x A : ℝ) :
    sieveMeasure σ x A =
      if 0 < sieveMass σ x A then
        ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) •
            Measure.dirac n
      else Measure.dirac 0 := rfl

lemma sieveMeasure_of_pos {σ : Bool} {x A : ℝ} (hx : 0 < sieveMass σ x A) :
    sieveMeasure σ x A =
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) •
          Measure.dirac n :=
  ite_eq_left hx

/-- Exact evaluation of `sieveMeasure σ x A S` when `0 < sieveMass σ x A`. -/
theorem sieveMeasure_apply_of_pos {σ : Bool} {x A : ℝ} (hx : 0 < sieveMass σ x A) (S : Set ℕ) :
    sieveMeasure σ x A S =
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        S.indicator (fun n ↦
          ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A)) n := by
  classical
  rw [sieveMeasure_of_pos hx, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' n MeasurableSet.of_discrete,
    Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

instance instIsProbabilityMeasureSieveMeasure (σ : Bool) (x A : ℝ) :
    IsProbabilityMeasure (sieveMeasure σ x A) := by
  constructor
  by_cases hx : 0 < sieveMass σ x A
  · rw [sieveMeasure_apply_of_pos hx Set.univ]
    have hsum :
        (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          (Set.univ : Set ℕ).indicator (fun n ↦
            ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A)) n) =
        ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
          ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦
      div_nonneg (sieveWeight_nonneg _ _ _ _ _) hx.le),
      ← Finset.sum_div, ← sieveMass_eq_sum, div_self hx.ne', ENNReal.ofReal_one]
  · rw [sieveMeasure_def, ite_eq_right hx, measure_univ]

/-- Exact real probability formula `(sieveMeasure σ x A).real S` when `0 < sieveMass σ x A`. -/
theorem sieveMeasure_real_apply {σ : Bool} {x A : ℝ} (hx : 0 < sieveMass σ x A) (S : Set ℕ) :
    (sieveMeasure σ x A).real S =
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        S.indicator (sieveWeight gevreyAutoconvBumpTilted σ x A) n) / sieveMass σ x A := by
  classical
  rw [Measure.real, sieveMeasure_apply_of_pos hx S]
  have hconv :
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        S.indicator (fun n ↦
          ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A)) n) =
      ENNReal.ofReal ((∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        S.indicator (sieveWeight gevreyAutoconvBumpTilted σ x A) n) / sieveMass σ x A) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by
      rw [Set.indicator_apply]
      split_ifs
      · exact div_nonneg (sieveWeight_nonneg _ _ _ _ _) hx.le
      · exact (zero_div (sieveMass σ x A)).ge)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [zero_div]
  rw [hconv, ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun n _ ↦
    Set.indicator_nonneg (fun m _ ↦ sieveWeight_nonneg _ _ _ _ m) n) hx.le)]

/-- Exact identification `(sieveMeasure σ x A).real {n | dStar ∣ signedShift σ n kStar} =
P_{kStar}(dStar) / P(1)` when `0 < sieveMass σ x A`. -/
theorem sieveMeasure_real_dvd_eq {σ : Bool} {x A : ℝ} (hx : 0 < sieveMass σ x A)
    (kStar dStar : ℕ) :
    (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} =
      sieveSum gevreyAutoconvBumpTilted σ x A kStar dStar / sieveMass σ x A := by
  classical
  rw [sieveMeasure_real_apply hx, sieveSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Set.indicator_apply]

/-- Every function `f : ℕ → ℝ` is integrable against `sieveMeasure σ x A`. -/
theorem integrable_sieveMeasure (f : ℕ → ℝ) (σ : Bool) (x A : ℝ) :
    Integrable f (sieveMeasure σ x A) := by
  by_cases hx : 0 < sieveMass σ x A
  · have hne : (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hs0 : sieveMass σ x A = 0 := by rw [sieveMass_eq_sum, hempty, Finset.sum_empty]
      linarith
    let M : ℝ := (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).sup' hne (fun n ↦ |f n|)
    have hsupp : (sieveMeasure σ x A) {n : ℕ | n ∉ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊} = 0 := by
      rw [sieveMeasure_apply_of_pos hx]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      exact Set.indicator_of_notMem (by simpa using hn) _
    have hae : ∀ᵐ n ∂(sieveMeasure σ x A), ‖f n‖ ≤ M := by
      rw [ae_iff]
      refine measure_mono_null (fun n hn ↦ ?_) hsupp
      simp only [Set.mem_ofPred_eq, not_le] at hn ⊢
      intro hmem
      exact absurd (Finset.le_sup' (fun k ↦ |f k|) hmem) (not_le_of_gt hn)
    exact Integrable.mono' (integrable_const M)
      (Measurable.aestronglyMeasurable (measurable_of_countable f)) hae
  · rw [sieveMeasure_def, ite_eq_right hx]
    exact integrable_dirac eNorm_lt_top

/-- Exact evaluation of the Bochner integral `∫ n, f n ∂(sieveMeasure σ x A)` when
`0 < sieveMass σ x A`. -/
theorem integral_sieveMeasure {σ : Bool} {x A : ℝ} (hx : 0 < sieveMass σ x A) (f : ℕ → ℝ) :
    ∫ n, f n ∂(sieveMeasure σ x A) =
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊, sieveWeight gevreyAutoconvBumpTilted σ x A n * f n) /
        sieveMass σ x A := by
  rw [sieveMeasure_of_pos hx]
  have hint_term : ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
      Integrable f
        (ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) •
          Measure.dirac n) := fun n _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure hint_term, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (sieveWeight_nonneg _ _ _ _ _) hx.le)]
  ring

end MeasureDef

/-! ### 2. Support and Divisibility Axiom (Proposition `prop:mainpropaxioms` (A)) -/

section Support

/-- When `0 < sieveMass σ x A` and `0 ≤ x`, the sieve probability measure concentrates full mass `1`
on integers `n ∈ [x, 2x]` divisible by `modulusW x`. -/
theorem sieveMeasure_support_eq_one {σ : Bool} {x A : ℝ} (hx0 : 0 ≤ x)
    (hx : 0 < sieveMass σ x A) :
    sieveMeasure σ x A
        ({n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n} : Set ℕ) = 1 := by
  rw [sieveMeasure_apply_of_pos hx]
  let S : Set ℕ := {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n}
  have hsum_eq :
      (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        S.indicator (fun n ↦
          ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A)) n) =
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        ENNReal.ofReal (sieveWeight gevreyAutoconvBumpTilted σ x A n / sieveMass σ x A) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hn
    by_cases hW : modulusW x ∣ n
    · have hmem : n ∈ S := ⟨hn.1, hn.2, hW⟩
      exact Set.indicator_of_mem hmem _
    · have hnot : n ∉ S := fun h ↦ hW h.2.2
      rw [Set.indicator_of_notMem hnot, sieveWeight_eq_zero_of_not_dvd_modulusW hW,
        zero_div, ENNReal.ofReal_zero]
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦
    div_nonneg (sieveWeight_nonneg _ _ _ _ _) hx.le),
    ← Finset.sum_div, ← sieveMass_eq_sum, div_self hx.ne', ENNReal.ofReal_one]

/-- Almost-sure support and fourth-power divisibility for `sieveMeasure σ x A`
(Proposition `prop:mainpropaxioms` (A)). -/
theorem ae_sieveMeasure_support {σ : Bool} {x A : ℝ} (hx1 : 1 ≤ x)
    (hx : 0 < sieveMass σ x A) :
    ∀ᵐ (n : ℕ) ∂(sieveMeasure σ x A),
      x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n ∧
        (∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n) := by
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := wParam_nonneg hx1
  let S : Set ℕ := {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n}
  have h1 : sieveMeasure σ x A S = 1 := sieveMeasure_support_eq_one hx0 hx
  have hcompl : sieveMeasure σ x A Sᶜ = 0 := by
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, h1]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun n hn ↦ ?_) hcompl
  intro ⟨hlo, hhi, hW⟩
  exact hn ⟨hlo, hhi, hW, fun p hp hpw ↦ (prime_pow_four_dvd_modulusW_of_le hw0 hp hpw).trans hW⟩

end Support

/-! ### 3. Normalization Asymptotic (`lem:sieve-integral` `\eqref{eq:sieve-normalization}`) -/

section Normalization

/-- Asymptotic formula for the total sieve mass `sieveMass σ x A`
(Lemma `lem:sieve-integral`, equation `eq:sieve-normalization`):
`sieveMass σ x A = (1 + O((log x)^(-1/2))) * (x / W) * sieveMainProd x A`, with lower bound
`(1 / 2) * x^(38 / 100) ≤ sieveMass σ x A`. -/
theorem eventually_sieveMass_asymp {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (38 / 100 : ℝ) ≤ (x / (modulusW x : ℝ)) * sieveMainProd x A ∧
      ∀ σ : Bool,
        |sieveMass σ x A - (x / (modulusW x : ℝ)) * sieveMainProd x A| ≤
          2 * (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ∧
        (1 / 2 : ℝ) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ≤ sieveMass σ x A ∧
        sieveMass σ x A ≤ 2 * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ∧
        (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) ≤ sieveMass σ x A ∧
        0 < sieveMass σ x A := by
  have hpow_err : ∀ᶠ x : ℝ in atTop,
      2 * (Real.log x) ^ (1 / 2 : ℝ) ≤ x ^ (35 / 100 : ℝ) := by
    have hlt := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hlt, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with x hx hL1 hx0
    have hL0 : 0 ≤ Real.log x := zero_le_one.trans hL1
    rw [Real.norm_eq_abs, abs_of_nonneg hL0,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hx
    have hr : (Real.log x) ^ (1 / 2 : ℝ) ≤ ((1 / 4 : ℝ) * x ^ (7 / 10 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hL0 hx (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le] at hr
    have h4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have h720 : ((7 / 10 : ℝ) * (1 / 2 : ℝ)) = 35 / 100 := by norm_num
    rw [h4, h720] at hr
    linarith
  have h2log_small : ∀ᶠ x : ℝ in atTop,
      2 * (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have ht : Tendsto (fun x : ℝ ↦ 2 * (Real.log x) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          Real.tendsto_log_atTop).const_mul 2
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_one_le_KParam, eventually_modulusW_le,
    eventually_sieveMainProd_ge hA, eventually_sieveSum_crt_approx hA,
    eventually_sieveMainTerm_one_approx hA, hpow_err, h2log_small,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hx2 _ hW_le hprod_ge hcrt hm1 hpow_err_x h2log_x hL1
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hW_pos : (0 : ℝ) < (modulusW x : ℝ) := by exact_mod_cast modulusW_pos x
  have hKPlus1 : ((1 : ℕ) : ℝ) ≤ KPlusParam x := by
    rw [KPlusParam_def, Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hmain_ge : x ^ (38 / 100 : ℝ) ≤ (x / (modulusW x : ℝ)) * sieveMainProd x A := by
    have hdiv : x / x ^ (61 / 100 : ℝ) ≤ x / (modulusW x : ℝ) :=
      div_le_div_of_nonneg_left hx0.le hW_pos hW_le
    have hmul : (x / x ^ (61 / 100 : ℝ)) * x ^ (-(1 / 100 : ℝ)) ≤
        (x / (modulusW x : ℝ)) * sieveMainProd x A :=
      mul_le_mul hdiv hprod_ge (by positivity) (by positivity)
    have heq : (x / x ^ (61 / 100 : ℝ)) * x ^ (-(1 / 100 : ℝ)) = x ^ (38 / 100 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_assoc, ← Real.rpow_add hx0]
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1; norm_num
    linarith
  refine ⟨hmain_ge, fun σ ↦ ?_⟩
  have hmain_pos : 0 < (x / (modulusW x : ℝ)) * sieveMainProd x A :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hmain_ge
  have hcrt1 := hcrt σ 1 le_rfl hKPlus1 1 le_rfl squarefree_one (Nat.coprime_one_left _)
  have hm1_x := hm1 1
  have hterm_diff :
      |(x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A 1 1 -
        (x / (modulusW x : ℝ)) * sieveMainProd x A| ≤
      (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) := by
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos hx0 hW_pos)]
    calc (x / (modulusW x : ℝ)) *
            |sieveMainTerm gevreyAutoconvBumpTilted x A 1 1 - sieveMainProd x A|
        ≤ (x / (modulusW x : ℝ)) * ((Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_left hm1_x (div_nonneg hx0.le hW_pos.le)
      _ = _ := by ring
  have hcrt_absorb : 2 * x ^ (3 / 100 : ℝ) ≤
      (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) := by
    have hlog_pos : 0 < (Real.log x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have h1 : 2 * x ^ (3 / 100 : ℝ) ≤ (Real.log x) ^ (-(1 / 2 : ℝ)) * x ^ (38 / 100 : ℝ) := by
      rw [Real.rpow_neg hL0.le, inv_mul_eq_div, le_div_iff₀ hlog_pos]
      have hmul : 2 * x ^ (3 / 100 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) =
          x ^ (3 / 100 : ℝ) * (2 * (Real.log x) ^ (1 / 2 : ℝ)) := by ring
      rw [hmul]
      calc x ^ (3 / 100 : ℝ) * (2 * (Real.log x) ^ (1 / 2 : ℝ))
          ≤ x ^ (3 / 100 : ℝ) * x ^ (35 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_err_x (by positivity)
        _ = x ^ (38 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hmain_ge (by positivity))
  have hdiff :
      |sieveMass σ x A - (x / (modulusW x : ℝ)) * sieveMainProd x A| ≤
        2 * (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) := by
    rw [sieveMass_def]
    calc |sieveSum gevreyAutoconvBumpTilted σ x A 1 1 -
            (x / (modulusW x : ℝ)) * sieveMainProd x A|
        ≤ |sieveSum gevreyAutoconvBumpTilted σ x A 1 1 -
              (x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A 1 1| +
            |(x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A 1 1 -
              (x / (modulusW x : ℝ)) * sieveMainProd x A| := abs_sub_le _ _ _
      _ ≤ 2 * x ^ (3 / 100 : ℝ) +
            (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) :=
          add_le_add hcrt1 hterm_diff
      _ ≤ 2 * (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) := by
          linarith
  have hbd := abs_le.mp hdiff
  have hδ : 2 * (Real.log x) ^ (-(1 / 2 : ℝ)) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ≤
      (1 / 2 : ℝ) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) :=
    mul_le_mul_of_nonneg_right h2log_x hmain_pos.le
  have hlo : (1 / 2 : ℝ) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ≤ sieveMass σ x A := by
    linarith
  have hhi : sieveMass σ x A ≤ 2 * ((x / (modulusW x : ℝ)) * sieveMainProd x A) := by linarith
  have hx38 : (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) ≤ sieveMass σ x A :=
    (mul_le_mul_of_nonneg_left hmain_ge (by norm_num)).trans hlo
  have hpos : 0 < sieveMass σ x A :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0 _)) hx38
  exact ⟨hdiff, hlo, hhi, hx38, hpos⟩

/-- Pointwise bridge converting a `sieveMainTerm` bound plus CRT error into a `sieveMeasure`
divisibility bound once `sieveMass σ x A` is within `[1/2, 2]` of `(x / W) * sieveMainProd x A`,
`0 < sieveMainProd x A`, and `(1 / 2) * x ^ (38 / 100) ≤ sieveMass σ x A`. -/
theorem sieveMeasure_real_dvd_le_of_crt {σ : Bool} {x A : ℝ} {kStar dStar : ℕ}
    (hx38 : (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) ≤ sieveMass σ x A)
    (hlo : (1 / 2 : ℝ) * ((x / (modulusW x : ℝ)) * sieveMainProd x A) ≤ sieveMass σ x A)
    (hmp_pos : 0 < sieveMainProd x A)
    (hcrt : |sieveSum gevreyAutoconvBumpTilted σ x A kStar dStar -
        (x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| ≤
      2 * x ^ (3 / 100 : ℝ))
    (hx_pos : 0 < x) :
    (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} ≤
      2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| / sieveMainProd x A) +
        4 * x ^ (-(35 / 100 : ℝ)) := by
  have hx0 : 0 ≤ x := hx_pos.le
  have hx38_pos : 0 < (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) := by positivity
  have hm_pos : 0 < sieveMass σ x A := hx38_pos.trans_le hx38
  rw [sieveMeasure_real_dvd_eq hm_pos]
  have hnum_le : sieveSum gevreyAutoconvBumpTilted σ x A kStar dStar ≤
      (x / (modulusW x : ℝ)) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| +
        2 * x ^ (3 / 100 : ℝ) := by
    have hW_nn : 0 ≤ x / (modulusW x : ℝ) := by positivity
    have h1 := (abs_le.mp hcrt).2
    have h2 :
        (x / (modulusW x : ℝ)) * sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar ≤
          (x / (modulusW x : ℝ)) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hW_nn
    linarith
  have hdiv_le := div_le_div_of_nonneg_right hnum_le hm_pos.le
  rw [add_div] at hdiv_le
  have h1 :
      (x / (modulusW x : ℝ)) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| /
          sieveMass σ x A ≤
        2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| / sieveMainProd x A) := by
    have hWnat_ne : (modulusW x : ℝ) ≠ 0 := by exact_mod_cast (modulusW_pos x).ne'
    have hW_pos : 0 < x / (modulusW x : ℝ) := div_pos hx_pos (by exact_mod_cast modulusW_pos x)
    calc (x / (modulusW x : ℝ)) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| /
            sieveMass σ x A
        ≤ (x / (modulusW x : ℝ)) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| /
            ((1 / 2 : ℝ) * ((x / (modulusW x : ℝ)) * sieveMainProd x A)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = 2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| / sieveMainProd x A) := by
          field_simp [hWnat_ne, hW_pos.ne', hmp_pos.ne']
  have h2 : 2 * x ^ (3 / 100 : ℝ) / sieveMass σ x A ≤ 4 * x ^ (-(35 / 100 : ℝ)) := by
    calc 2 * x ^ (3 / 100 : ℝ) / sieveMass σ x A
        ≤ 2 * x ^ (3 / 100 : ℝ) / ((1 / 2 : ℝ) * x ^ (38 / 100 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hx38_pos hx38
      _ = 4 * (x ^ (3 / 100 : ℝ) * (x ^ (38 / 100 : ℝ))⁻¹) := by ring
      _ = 4 * x ^ (-(35 / 100 : ℝ)) := by
          rw [← Real.rpow_neg hx0, ← Real.rpow_add hx_pos]
          congr 2; norm_num
  linarith

end Normalization

end Papers.arxiv_2604_15042
