module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_02665.Defs
public import Papers.arxiv_2609_02665.ExactIntegerWedge
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary Local Time Distributions and First-Crossing Times

Formalization of Section 3 of Grebenkov's study of survival in a partially reactive planar wedge
of opening angle `α`. Using the generating-function identity `S_q(t | x_0) = E_{x_0}[e^{-q ℓ_t}]`,
the long-time asymptotic survival probability determines the boundary local time probability
density (and Dirac atom at `ℓ = 0` for trajectories that never touch the boundary when
`α = π / n`), as well as the first-crossing time `T_ℓ = inf {t > 0 : ℓ_t > ℓ}` duality and
first-crossing probability density functions.

## Main declarations

- `Papers.arxiv_2609_02665.expectation_exp_neg_mul_eq_laplaceTransform`,
  `Papers.arxiv_2609_02665.tendsto_laplaceTransform_reflecting`,
  `Papers.arxiv_2609_02665.apexLocalTimePdfAsymp`,
  `Papers.arxiv_2609_02665.integral_exp_neg_mul_apexLocalTimePdfAsymp`:
  Probabilistic Laplace-transform representation `E[e^{-q ℓ_t}]`, reflecting limit `q → 0⁺`,
  small-`ℓ / √(D t)` asymptotic boundary local time PDF at the apex, and its Laplace transform.
- `Papers.arxiv_2609_02665.exactLocalTimeRegularDensity`,
  `Papers.arxiv_2609_02665.exactLocalTimeRegularDensity_apex`,
  `Papers.arxiv_2609_02665.exactLocalTimeAsympMeasure`,
  `Papers.arxiv_2609_02665.exactLocalTimeAsympMeasure_singleton_zero`,
  `Papers.arxiv_2609_02665.exactLocalTimeAsympMeasure_apex_singleton_zero`,
  `Papers.arxiv_2609_02665.laplaceTransform_exactLocalTimeAsympMeasure`,
  `Papers.arxiv_2609_02665.tendsto_laplaceTransform_exactLocalTimeAsympMeasure_absorbing`:
  Asymptotic boundary local time measure on `ℝ≥0` for `α = π / n`, apex consistency with Eq. (23),
  verification that its Laplace transform reproduces `matchedSurvivalAsymptotic`, and absorbing
  `q → ∞` limit recovering the `{0}` Dirac atom weight `absorbingOuterAsymptotic`.
- `Papers.arxiv_2609_02665.firstCrossingTime`,
  `Papers.arxiv_2609_02665.measure_lt_eq_measure_gt_firstCrossingTime`,
  `Papers.arxiv_2609_02665.lt_firstCrossingTime_iff`,
  `Papers.arxiv_2609_02665.firstCrossingTime_lt_iff`:
  Level-crossing duality `P(ℓ_t < ℓ) = P(T_ℓ > t)` for nondecreasing processes with atomless
  marginals and pathwise equivalence for strictly increasing continuous paths.
- `Papers.arxiv_2609_02665.apexFirstCrossingPdfAsymp`,
  `Papers.arxiv_2609_02665.apexFirstCrossingPdfAsymp_eq`,
  `Papers.arxiv_2609_02665.exactFirstCrossingPdfAsymp`,
  `Papers.arxiv_2609_02665.exactFirstCrossingPdfAsymp_eq`,
  `Papers.arxiv_2609_02665.exactFirstCrossingPdfAsymp_apex`,
  `Papers.arxiv_2609_02665.printedEq630Unrepaired`,
  `Papers.arxiv_2609_02665.printedEq630Unrepaired_one_eq`,
  `Papers.arxiv_2609_02665.printedEq630Unrepaired_apex_eq_factorial_mul`,
  `Papers.arxiv_2609_02665.printedEq630Unrepaired_ne_exactFirstCrossingPdfAsymp_of_two_le`,
  `Papers.arxiv_2609_02665.printedEq630Unrepaired_ne_exactFirstCrossingPdfAsymp_two`:
  Asymptotic first-crossing PDFs at the apex and for `α = π / n`, accidental `n = 1` agreement of
  printed Eq. (27) (, wedge_v6.tex:630), exact `n!` apex overestimate for all
  `n ≥ 1`, and formal disproofs for every `n ≥ 2` (including `n = 2`).

## Source correspondence

- `wedge_v6.tex`, Section 3 (lines 562–633),
  Eqs. (22)–(27).

## Formalization notes

- In printed Eq. (27) (, wedge_v6.tex:630), the factor `1 / (n - m)!`
  resulting from integrating `ℓ'^{n - 1 - m} / Γ(n - m)` over `(0, ℓ)` is omitted; see
  `exactFirstCrossingPdfAsymp_eq`, `printedEq630Unrepaired_ne_exactFirstCrossingPdfAsymp_of_two_le`,
  and `Papers/arxiv_2609_02665/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_02665

open Real Finset Filter MeasureTheory
open scoped ENNReal NNReal Topology Papers.arxiv_2609_02665

/-! ### 1. Generating-Function Identity, Apex Local Time PDF, and Laplace Transform -/

/-- Generating-function representation Eq. (22): for any measure `P` on `Ω` and `AEMeasurable`
boundary local time `L : Ω → ℝ≥0`, `∫ ω, exp(-q L(ω)) dP(ω)` equals the Laplace transform
`TauCeti.laplaceTransform (P.map L) q` of the law of `L`. -/
theorem expectation_exp_neg_mul_eq_laplaceTransform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ≥0}
    (hL : AEMeasurable L P) (q : ℝ) :
    (∫ ω, Real.exp (-(q * (L ω : ℝ))) ∂P) = TauCeti.laplaceTransform (P.map L) q := by
  have hcont : Continuous (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ)))) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)
  rw [TauCeti.laplaceTransform_apply, integral_map hL hcont.aestronglyMeasurable]

/-- Reflecting-boundary limit (`q → 0⁺`) of the local-time Laplace transform: for any finite
measure `μ` on `ℝ≥0`, `TauCeti.laplaceTransform μ q → μ.real Set.univ` as `q → 0` in `[0, ∞)`. -/
theorem tendsto_laplaceTransform_reflecting
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Filter.Tendsto (TauCeti.laplaceTransform μ)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (μ.real Set.univ)) := by
  have hcont := (TauCeti.continuousOn_Ici_laplaceTransform μ).continuousWithinAt
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  simpa [TauCeti.laplaceTransform_zero] using hcont.tendsto

/-- Asymptotic probability density function of the boundary local time `ℓ_t` for a particle
starting at the wedge apex (`x_0 = 0`) in the regime `ℓ / √(D t) ≪ 1` (Eq. (23)). -/
noncomputable def apexLocalTimePdfAsymp (α B₀ D t l : ℝ) : ℝ :=
  (B₀ / Real.Gamma (wedgeExponent α)) *
    ((l / Real.sqrt (D * t)) ^ (wedgeExponent α - 1) / Real.sqrt (D * t))

lemma apexLocalTimePdfAsymp_def (α B₀ D t l : ℝ) :
    apexLocalTimePdfAsymp α B₀ D t l =
      (B₀ / Real.Gamma (wedgeExponent α)) *
        ((l / Real.sqrt (D * t)) ^ (wedgeExponent α - 1) / Real.sqrt (D * t)) := by
  unfold apexLocalTimePdfAsymp; rfl

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    IntegrableOn (fun l : ℝ ↦ l ^ (a - 1) * Real.exp (-(q * l))) (Set.Ioi 0) := by
  have hcomp : IntegrableOn (fun l : ℝ ↦ Real.exp (-(q * l)) * (q * l) ^ (a - 1)) (Set.Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) 0 hq).mpr
      (by simpa using Real.GammaIntegral_convergent ha)
  have hscale :
      IntegrableOn (fun l : ℝ ↦ q ^ (-(a - 1)) * (Real.exp (-(q * l)) * (q * l) ^ (a - 1)))
        (Set.Ioi 0) := hcomp.const_mul (q ^ (-(a - 1)))
  refine hscale.congr_fun (fun l hl ↦ ?_) measurableSet_Ioi
  have hq_cancel : q ^ (-(a - 1)) * q ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero]
  dsimp only
  rw [Real.mul_rpow (le_of_lt hq) (le_of_lt hl)]
  calc
    q ^ (-(a - 1)) * (Real.exp (-(q * l)) * (q ^ (a - 1) * l ^ (a - 1)))
      = (q ^ (-(a - 1)) * q ^ (a - 1)) * (l ^ (a - 1) * Real.exp (-(q * l))) := by ring
    _ = l ^ (a - 1) * Real.exp (-(q * l)) := by rw [hq_cancel, one_mul]

private lemma integrableOn_finset_sum_Ioi
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ ∑ i ∈ s, f i x) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_Ioi
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma apexLocalTimePdfAsymp_eq_rpow
    {α B₀ D s l : ℝ} (hD : 0 < D) (hs : 0 < s) (hl : 0 < l) :
    apexLocalTimePdfAsymp α B₀ D s l =
      ((B₀ / Real.Gamma (wedgeExponent α)) * (Real.sqrt (D * s)) ^ (-wedgeExponent α)) *
        l ^ (wedgeExponent α - 1) := by
  have hs_pos : 0 < Real.sqrt (D * s) := Real.sqrt_pos.mpr (mul_pos hD hs)
  rw [apexLocalTimePdfAsymp_def, Real.div_rpow (le_of_lt hl) (le_of_lt hs_pos)]
  have hpow_s : ((Real.sqrt (D * s)) ^ (wedgeExponent α - 1))⁻¹ * (Real.sqrt (D * s))⁻¹ =
      (Real.sqrt (D * s)) ^ (-wedgeExponent α) := by
    rw [← Real.rpow_neg (le_of_lt hs_pos), ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
    congr 1
    ring
  rw [← hpow_s]
  simp only [div_eq_mul_inv]
  ring

/-- The Laplace transform of the asymptotic apex local time PDF recovers the leading
small-scale survival asymptotic `B_0 * (q * √(D t))^{-π / α}` (Eqs. (22) and (23)). -/
theorem integral_exp_neg_mul_apexLocalTimePdfAsymp
    {α B₀ D t q : ℝ} (hα : 0 < α) (hD : 0 < D) (ht : 0 < t) (hq : 0 < q) :
    ∫ l in Set.Ioi (0 : ℝ), Real.exp (-q * l) * apexLocalTimePdfAsymp α B₀ D t l =
      B₀ * (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) := by
  have hν_pos : 0 < wedgeExponent α := by
    rw [wedgeExponent_def]
    exact div_pos Real.pi_pos hα
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hgamma_ne : Real.Gamma (wedgeExponent α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hν_pos)
  set c : ℝ := (B₀ / Real.Gamma (wedgeExponent α)) * (Real.sqrt (D * t)) ^ (-wedgeExponent α)
  have hcongr : Set.EqOn
      (fun l : ℝ ↦ Real.exp (-q * l) * apexLocalTimePdfAsymp α B₀ D t l)
      (fun l : ℝ ↦ c * (l ^ (wedgeExponent α - 1) * Real.exp (-(q * l)))) (Set.Ioi 0) := by
    intro l hl
    dsimp only [c]
    rw [apexLocalTimePdfAsymp_eq_rpow hD ht hl]
    simp only [neg_mul]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hν_pos hq]
  have hq_pow : (1 / q) ^ wedgeExponent α = q ^ (-wedgeExponent α) := by
    rw [one_div, Real.inv_rpow (le_of_lt hq), ← Real.rpow_neg (le_of_lt hq)]
  have hmul_pow : q ^ (-wedgeExponent α) * (Real.sqrt (D * t)) ^ (-wedgeExponent α) =
      (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) :=
    (Real.mul_rpow (le_of_lt hq) (le_of_lt hs_pos)).symm
  dsimp only [c]
  rw [hq_pow, ← hmul_pow]
  field_simp

/-! ### 2. Spatial Boundary Local Time Measure for `α = π / n` -/

/-- Regular part of the asymptotic boundary local time density on `(0, ∞)` for an integer-ratio
wedge `α = π / n` and arbitrary starting point `(r, φ)` (Eq. (24)). -/
noncomputable def exactLocalTimeRegularDensity (n : ℕ) (D t r φ l : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
    (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2)) *
    (l ^ ((n : ℝ) - 1) *
      ∑ m ∈ range n,
        wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((r / l) ^ m / Real.Gamma ((n - m : ℕ) : ℝ)))

lemma exactLocalTimeRegularDensity_def (n : ℕ) (D t r φ l : ℝ) :
    exactLocalTimeRegularDensity n D t r φ l =
      ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
        (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2)) *
        (l ^ ((n : ℝ) - 1) *
           ∑ m ∈ range n,
            wedgeCoeff n m * Real.cos ((m : ℝ) * φ) *
              ((r / l) ^ m / Real.Gamma ((n - m : ℕ) : ℝ))) := by
  unfold exactLocalTimeRegularDensity; rfl

/-- At the apex `r = 0`, the regular part `exactLocalTimeRegularDensity` for `α = π / n` (`n ≥ 1`)
reduces to `apexLocalTimePdfAsymp` (consistency of Eq. (24) with Eq. (23)). -/
theorem exactLocalTimeRegularDensity_apex
    {n : ℕ} (hn : 1 ≤ n) {D t l : ℝ} (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) (φ : ℝ) :
    exactLocalTimeRegularDensity n D t 0 φ l =
      apexLocalTimePdfAsymp (Real.pi / (n : ℝ)) (exactWedgePrefactor n 1 0 0) D t l := by
  have hn_ne : n ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hν : wedgeExponent (Real.pi / ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) :=
    wedgeExponent_pi_div_nat (Nat.succ_ne_zero k)
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr hDt_pos
  rw [exactLocalTimeRegularDensity_def, apexLocalTimePdfAsymp_eq_rpow hD ht hl, hν,
    exactWedgePrefactor_apex]
  conv_lhs =>
    arg 2
    arg 2
    rw [Finset.sum_range_succ']
  have htail : ∑ m ∈ range k,
      wedgeCoeff (k + 1) (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) *
        ((0 / l) ^ (m + 1) / Real.Gamma ((k + 1 - (m + 1) : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero m)]
  rw [htail, zero_add]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, wedgeCoeff_zero, pow_zero, Nat.sub_zero,
    mul_one, one_mul, one_div]
  have hs_rpow :
      (Real.sqrt (D * t)) ^ (-((k + 1 : ℕ) : ℝ)) = ((D * t) ^ (((k + 1 : ℕ) : ℝ) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hDt_pos), ← Real.rpow_neg (le_of_lt hDt_pos)]
    congr 1
    ring
  rw [hs_rpow]
  simp only [div_eq_mul_inv]
  ring

/-- Asymptotic boundary local time distribution `μ_as(t | x_0)` on `ℝ≥0` for `α = π / n`,
combining the Dirac atom at `0` for trajectories that avoid the boundary with the regular
density on `(0, ∞)` (Eq. (24)). -/
noncomputable def exactLocalTimeAsympMeasure (n : ℕ) (D t r φ : ℝ) :
    MeasureTheory.Measure ℝ≥0 :=
  ENNReal.ofReal (absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ) •
      MeasureTheory.Measure.dirac 0 +
    (MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)).withDensity
      (fun l ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ (l : ℝ)))

lemma exactLocalTimeAsympMeasure_def (n : ℕ) (D t r φ : ℝ) :
    exactLocalTimeAsympMeasure n D t r φ =
      ENNReal.ofReal (absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ) •
          MeasureTheory.Measure.dirac 0 +
        (MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)).withDensity
          (fun l ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ (l : ℝ))) := by
  unfold exactLocalTimeAsympMeasure; rfl

private lemma cos_nat_mul_nonneg_of_in_wedge
    {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) {φ : ℝ}
    (hφ_low : -(Real.pi / (2 * (n : ℝ))) ≤ φ) (hφ_high : φ ≤ Real.pi / (2 * (n : ℝ))) :
    0 ≤ Real.cos ((m : ℝ) * φ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
  have hbound : (m : ℝ) * (Real.pi / (2 * (n : ℝ))) ≤ Real.pi / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hφ_low hm_nonneg
    rw [mul_neg] at h1
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hφ_high hm_nonneg
    linarith

/-- Nonnegativity of the no-contact Dirac atom weight inside the closed wedge
`-π / (2n) ≤ φ ≤ π / (2n)`. -/
theorem absorbingOuterAsymptotic_pi_div_nat_nonneg
    {n : ℕ} (hn : 1 ≤ n) {D t r φ : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hr : 0 ≤ r)
    (hφ_low : -(Real.pi / (2 * (n : ℝ))) ≤ φ) (hφ_high : φ ≤ Real.pi / (2 * (n : ℝ))) :
    0 ≤ absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ := by
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat (by omega)
  rw [absorbingOuterAsymptotic_def, hν, absorbingAmplitude_def, Real.rpow_natCast]
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hA : 0 ≤ (2 : ℝ) ^ (2 - (n : ℝ)) * Real.Gamma (1 + (n : ℝ) / 2) /
      (Real.pi * Real.Gamma (1 + (n : ℝ))) := by positivity
  exact mul_nonneg (mul_nonneg hA (pow_nonneg (div_nonneg hr (le_of_lt hs_pos)) n))
    (cos_nat_mul_nonneg_of_in_wedge hn le_rfl hφ_low hφ_high)

/-- Nonnegativity of the regular boundary local time density for `l > 0` inside the closed
wedge `-π / (2n) ≤ φ ≤ π / (2n)`. -/
theorem exactLocalTimeRegularDensity_nonneg
    {n : ℕ} (hn : 1 ≤ n) {D t r φ l : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hr : 0 ≤ r)
    (hφ_low : -(Real.pi / (2 * (n : ℝ))) ≤ φ) (hφ_high : φ ≤ Real.pi / (2 * (n : ℝ)))
    (hl : 0 < l) :
    0 ≤ exactLocalTimeRegularDensity n D t r φ l := by
  rw [exactLocalTimeRegularDensity_def]
  have hpref : 0 ≤ ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
      (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2)) := by positivity
  refine mul_nonneg hpref (mul_nonneg (Real.rpow_nonneg (le_of_lt hl) _) ?_)
  refine Finset.sum_nonneg fun m hm ↦ ?_
  have hm_lt : m < n := Finset.mem_range.mp hm
  exact mul_nonneg
    (mul_nonneg (le_of_lt (wedgeCoeff_pos_of_le hn (le_of_lt hm_lt)))
      (cos_nat_mul_nonneg_of_in_wedge hn (le_of_lt hm_lt) hφ_low hφ_high))
    (div_nonneg (pow_nonneg (div_nonneg hr (le_of_lt hl)) m)
      (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)))

private lemma comap_subtype_val_singleton_zero :
    (MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)) {0} = 0 := by
  have hemb : MeasurableEmbedding (Subtype.val : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [hemb.comap_apply, Set.image_singleton]
  simp

/-- The point mass of `exactLocalTimeAsympMeasure n D t r φ` at `{0}` equals the leading
absorbing-wedge survival probability `S_∞(t | x_0)` (Section 3, lines 596–600). -/
theorem exactLocalTimeAsympMeasure_singleton_zero
    (n : ℕ) (D t r φ : ℝ) :
    exactLocalTimeAsympMeasure n D t r φ {0} =
      ENNReal.ofReal (absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ) := by
  set ν₀ : Measure ℝ≥0 := MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)
  have hnull : (ν₀.withDensity
      (fun l : ℝ≥0 ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ (l : ℝ)))) {0} = 0 := by
    rw [withDensity_apply _ (MeasurableSet.singleton 0)]
    exact setLIntegral_measure_zero _ _ comap_subtype_val_singleton_zero
  rw [exactLocalTimeAsympMeasure_def]
  change (ENNReal.ofReal (absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ) •
      MeasureTheory.Measure.dirac (0 : ℝ≥0)) {0} +
    (ν₀.withDensity
      (fun l : ℝ≥0 ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ (l : ℝ)))) {0} = _
  rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0), smul_eq_mul, mul_one,
    hnull, add_zero]

/-- At the apex `r = 0`, the no-contact Dirac atom at `{0}` vanishes (`S_∞(t | 0) = 0`). -/
theorem exactLocalTimeAsympMeasure_apex_singleton_zero
    {n : ℕ} (hn : 1 ≤ n) (D t φ : ℝ) :
    exactLocalTimeAsympMeasure n D t 0 φ {0} = 0 := by
  have hα : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  rw [exactLocalTimeAsympMeasure_singleton_zero,
    absorbingOuterAsymptotic_apex_eq_zero hα, ENNReal.ofReal_zero]

private lemma exactLocalTimeRegularDensity_eq_sum_rpow
    (n : ℕ) (D t r φ : ℝ) {l : ℝ} (hl : 0 < l) :
    exactLocalTimeRegularDensity n D t r φ l =
      ∑ m ∈ range n,
        ((((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
            (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2))) *
          wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m / Real.Gamma ((n - m : ℕ) : ℝ)) *
          l ^ (((n - m : ℕ) : ℝ) - 1) := by
  rw [exactLocalTimeRegularDensity_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun m hm ↦ ?_
  have hm_lt : m < n := Finset.mem_range.mp hm
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm_lt)
  have hpow_l : l ^ ((n : ℝ) - 1) * (l ^ m)⁻¹ = l ^ (((n - m : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hl), ← Real.rpow_add hl, hsub]
    congr 1
    ring
  rw [div_pow, ← hpow_l]
  simp only [div_eq_mul_inv]
  ring

private lemma integrableOn_exp_neg_mul_exactLocalTimeRegularDensity
    (n : ℕ) {D t r φ q : ℝ} (hq : 0 < q) :
    IntegrableOn
      (fun l : ℝ ↦ Real.exp (-(q * l)) * exactLocalTimeRegularDensity n D t r φ l)
      (Set.Ioi 0) := by
  set C : ℝ := ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
    (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2))
  have hsum_int : IntegrableOn
      (fun l : ℝ ↦ ∑ m ∈ range n,
        (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m / Real.Gamma ((n - m : ℕ) : ℝ)) *
          (l ^ (((n - m : ℕ) : ℝ) - 1) * Real.exp (-(q * l)))) (Set.Ioi 0) := by
    refine integrableOn_finset_sum_Ioi (range n) _ fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (integrableOn_rpow_mul_exp_neg_mul_Ioi hnm_pos hq).const_mul _
  refine hsum_int.congr_fun (fun l hl ↦ ?_) measurableSet_Ioi
  dsimp only [C]
  rw [exactLocalTimeRegularDensity_eq_sum_rpow n D t r φ hl, Finset.mul_sum]
  exact Finset.sum_congr (M := ℝ) rfl fun m _ ↦ by ring

/-- Laplace transform of the regular part of the asymptotic boundary local time density on
`(0, ∞)` for `α = π / n`. -/
theorem integral_exp_neg_mul_exactLocalTimeRegularDensity
    (n : ℕ) {D t r φ q : ℝ} (hq : 0 < q) :
    ∫ l in Set.Ioi (0 : ℝ),
        Real.exp (-q * l) * exactLocalTimeRegularDensity n D t r φ l =
      ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
        (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2)) *
        q ^ (-(n : ℝ)) *
        ∑ m ∈ range n, wedgeCoeff n m * (q * r) ^ m * Real.cos ((m : ℝ) * φ) := by
  set C : ℝ := ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
    (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2))
  have hcongr : Set.EqOn
      (fun l : ℝ ↦ Real.exp (-q * l) * exactLocalTimeRegularDensity n D t r φ l)
      (fun l : ℝ ↦ ∑ m ∈ range n,
        (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m / Real.Gamma ((n - m : ℕ) : ℝ)) *
          (l ^ (((n - m : ℕ) : ℝ) - 1) * Real.exp (-(q * l)))) (Set.Ioi 0) := by
    intro l hl
    dsimp only [C]
    rw [exactLocalTimeRegularDensity_eq_sum_rpow n D t r φ hl, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ ?_
    simp only [neg_mul]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_finset_sum_Ioi (range n) _ fun m hm ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_congr (M := ℝ) rfl fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgamma_ne : Real.Gamma ((n - m : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hnm_pos)
    have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm_lt)
    have hq_pow : (1 / q) ^ ((n - m : ℕ) : ℝ) = q ^ (m : ℝ) * q ^ (-(n : ℝ)) := by
      rw [one_div, Real.inv_rpow (le_of_lt hq), ← Real.rpow_neg (le_of_lt hq), hsub,
        show -((n : ℝ) - (m : ℝ)) = (m : ℝ) + -(n : ℝ) by ring, Real.rpow_add hq]
    rw [MeasureTheory.integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hnm_pos hq,
      hq_pow, Real.rpow_natCast, mul_pow]
    field_simp
  · have hm_lt : m < n := Finset.mem_range.mp hm
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (integrableOn_rpow_mul_exp_neg_mul_Ioi hnm_pos hq).const_mul _

private lemma measurable_exactLocalTimeRegularDensity (n : ℕ) (D t r φ : ℝ) :
    Measurable (exactLocalTimeRegularDensity n D t r φ) := by
  unfold exactLocalTimeRegularDensity
  refine Measurable.mul measurable_const (Measurable.mul (measurable_id.pow_const _) ?_)
  refine Finset.measurable_sum (range n) fun m _ ↦ ?_
  exact Measurable.mul measurable_const
    ((measurable_const.div measurable_id).pow_const m |>.div measurable_const)

/-- For every `q > 0`, the Laplace transform `TauCeti.laplaceTransform` of the asymptotic
boundary local time measure `μ_as(t | x_0)` equals `matchedSurvivalAsymptotic` for
`α = π / n` (Eqs. (22) and (24)). -/
theorem laplaceTransform_exactLocalTimeAsympMeasure
    {n : ℕ} (hn : 1 ≤ n) {D t r φ q : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hr : 0 ≤ r)
    (hφ_low : -(Real.pi / (2 * (n : ℝ))) ≤ φ) (hφ_high : φ ≤ Real.pi / (2 * (n : ℝ)))
    (hq : 0 < q) :
    TauCeti.laplaceTransform (exactLocalTimeAsympMeasure n D t r φ) q =
      matchedSurvivalAsymptotic (Real.pi / (n : ℝ)) (exactConnectionCoeff n)
        (exactInnerPoly n) q D t r φ := by
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat (by omega)
  set c₀ : ℝ := absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ
  have hc₀ : 0 ≤ c₀ := absorbingOuterAsymptotic_pi_div_nat_nonneg hn hD ht hr hφ_low hφ_high
  set ν₀ : Measure ℝ≥0 := MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)
  set μ₁ : Measure ℝ≥0 := ENNReal.ofReal c₀ • MeasureTheory.Measure.dirac 0
  set μ₂ : Measure ℝ≥0 :=
    ν₀.withDensity (fun l : ℝ≥0 ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ l))
  have hemb : MeasurableEmbedding (Subtype.val : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hrange : Set.range (Subtype.val : ℝ≥0 → ℝ) = Set.Ici (0 : ℝ) := by
    ext x
    simp
  have hmap_ν₀ :
      Measure.map (Subtype.val : ℝ≥0 → ℝ)
          (MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ)) =
        volume.restrict (Set.Ici (0 : ℝ)) := by
    rw [hemb.map_comap, hrange]
  have hdens_meas :
      Measurable (fun l : ℝ≥0 ↦ ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ l)) :=
    ((measurable_exactLocalTimeRegularDensity n D t r φ).comp measurable_subtype_coe).ennreal_ofReal
  have hae_pos : ∀ᵐ l : ℝ≥0 ∂ν₀, 0 < (l : ℝ) := by
    rw [ae_iff]
    refine measure_mono_null (fun l hl ↦ ?_) comap_subtype_val_singleton_zero
    simp only [Set.mem_ofPred_eq, not_lt] at hl
    exact Set.mem_singleton_iff.mpr (le_antisymm hl l.2)
  have hint_Ici : IntegrableOn
      (fun l : ℝ ↦ Real.exp (-(q * l)) * exactLocalTimeRegularDensity n D t r φ l) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_neg_mul_exactLocalTimeRegularDensity n hq)
  have hint_ν₀ : Integrable
      (fun l : ℝ≥0 ↦ Real.exp (-(q * (l : ℝ))) *
        (ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ l)).toReal) ν₀ := by
    have hint_map :
        Integrable
          (fun l : ℝ ↦ Real.exp (-(q * l)) * exactLocalTimeRegularDensity n D t r φ l)
          (Measure.map (Subtype.val : ℝ≥0 → ℝ)
            (MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ))) := by rwa [hmap_ν₀]
    have h1 :
        Integrable
          (fun l : ℝ≥0 ↦ Real.exp (-(q * (l : ℝ))) * exactLocalTimeRegularDensity n D t r φ l)
          ν₀ :=
      (integrable_map_measure hint_map.aestronglyMeasurable
        hemb.measurable.aemeasurable).mp hint_map
    refine h1.congr ?_
    filter_upwards [hae_pos] with l hl
    rw [ENNReal.toReal_ofReal (exactLocalTimeRegularDensity_nonneg hn hD ht hr hφ_low hφ_high hl)]
  have hint_μ₁ : Integrable (fun l : ℝ≥0 ↦ Real.exp (-(q * (l : ℝ)))) μ₁ :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_μ₂ : Integrable (fun l : ℝ≥0 ↦ Real.exp (-(q * (l : ℝ)))) μ₂ :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
      (hint_ν₀.congr (ae_of_all _ fun l ↦ by simp [smul_eq_mul, mul_comm]))
  have hμ₁_val : TauCeti.laplaceTransform μ₁ q = c₀ := by
    rw [TauCeti.laplaceTransform_smul_measure, TauCeti.laplaceTransform_dirac,
      ENNReal.toReal_ofReal hc₀]
    simp
  have hμ₂_val : TauCeti.laplaceTransform μ₂ q =
      ∫ l in Set.Ioi (0 : ℝ), Real.exp (-q * l) * exactLocalTimeRegularDensity n D t r φ l := by
    rw [TauCeti.laplaceTransform_apply,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae_eq : (fun l : ℝ≥0 ↦
        (ENNReal.ofReal (exactLocalTimeRegularDensity n D t r φ l)).toReal •
          Real.exp (-(q * (l : ℝ)))) =ᵐ[ν₀]
        (fun l : ℝ≥0 ↦ Real.exp (-(q * (l : ℝ))) * exactLocalTimeRegularDensity n D t r φ l) := by
      filter_upwards [hae_pos] with l hl
      rw [ENNReal.toReal_ofReal
        (exactLocalTimeRegularDensity_nonneg hn hD ht hr hφ_low hφ_high hl), smul_eq_mul, mul_comm]
    rw [integral_congr_ae hae_eq]
    refine (hemb.integral_map (μ := MeasureTheory.volume.comap (Subtype.val : ℝ≥0 → ℝ))
      (fun l : ℝ ↦ Real.exp (-(q * l)) * exactLocalTimeRegularDensity n D t r φ l)).symm.trans ?_
    rw [hmap_ν₀, MeasureTheory.integral_Ici_eq_integral_Ioi]
    simp only [neg_mul]
  change TauCeti.laplaceTransform (μ₁ + μ₂) q = _
  rw [TauCeti.laplaceTransform_add_measure μ₁ μ₂ hint_μ₁ hint_μ₂, hμ₁_val, hμ₂_val,
    integral_exp_neg_mul_exactLocalTimeRegularDensity n hq]
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hs_pow : (Real.sqrt (D * t)) ^ n = (D * t) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hDt_pos)]
    congr 1
    ring
  have hc₀_eq : c₀ = ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
      (Real.Gamma (1 + (n : ℝ) / 2) / (D * t) ^ ((n : ℝ) / 2)) * q ^ (-(n : ℝ)) *
      (wedgeCoeff n n * (q * r) ^ n * Real.cos ((n : ℝ) * φ)) := by
    dsimp only [c₀]
    rw [absorbingOuterAsymptotic_def, hν, absorbingAmplitude_def, Real.rpow_natCast, div_pow,
      hs_pow, wedgeCoeff_self hn, add_comm (1 : ℝ) (n : ℝ), Real.Gamma_nat_eq_factorial n,
      mul_pow, Real.rpow_neg (le_of_lt hq), Real.rpow_natCast]
    have hq_ne : q ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hq)
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdt_ne : (D * t) ^ ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hDt_pos _)
    field_simp
  rw [hc₀_eq, ← mul_add, add_comm (wedgeCoeff n n * (q * r) ^ n * Real.cos ((n : ℝ) * φ)),
    ← Finset.sum_range_succ, ← exactInnerPoly_def, matchedSurvivalAsymptotic_def,
    matchedPrefactor_pi_div_nat hn, exactWedgePrefactor_def, hν,
    Real.mul_rpow (le_of_lt hq) (le_of_lt hs_pos), Real.rpow_neg (le_of_lt hs_pos),
    Real.rpow_natCast, hs_pow]
  have hdt_ne : (D * t) ^ ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hDt_pos _)
  field_simp

/-- Absorbing limit (`q → ∞`) of the local-time Laplace transform for `α = π / n`: for any interior
wedge starting point, `TauCeti.laplaceTransform (exactLocalTimeAsympMeasure n D t r φ) q` converges
to `absorbingOuterAsymptotic (π / n) D t r φ` (the Dirac point mass at `{0}`, Section 3,
lines 596–600). -/
theorem tendsto_laplaceTransform_exactLocalTimeAsympMeasure_absorbing
    {n : ℕ} (hn : 1 ≤ n) {D t r φ : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hmem : InWedgePolar (Real.pi / (n : ℝ)) r φ) :
    Filter.Tendsto
      (fun q ↦ TauCeti.laplaceTransform (exactLocalTimeAsympMeasure n D t r φ) q)
      Filter.atTop
      (nhds (absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ)) := by
  rcases hmem with ⟨hr, hφ_low, hφ_high⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ_low_le : -(Real.pi / (2 * (n : ℝ))) ≤ φ := by
    have heq : -(Real.pi / (n : ℝ)) / 2 = -(Real.pi / (2 * (n : ℝ))) := by ring
    linarith
  have hφ_high_le : φ ≤ Real.pi / (2 * (n : ℝ)) := by
    have heq : (Real.pi / (n : ℝ)) / 2 = Real.pi / (2 * (n : ℝ)) := by ring
    linarith
  have hcos_pos : 0 < Real.cos ((n : ℝ) * φ) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h1 := mul_lt_mul_of_pos_left hφ_low hn_pos
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have h2 : (n : ℝ) * (-(Real.pi / (n : ℝ)) / 2) = -(Real.pi / 2) := by field_simp
      linarith
    · have h1 := mul_lt_mul_of_pos_left hφ_high hn_pos
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have h2 : (n : ℝ) * ((Real.pi / (n : ℝ)) / 2) = Real.pi / 2 := by field_simp
      linarith
  set S_abs : ℝ := absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ
  have hS_abs_ne : S_abs ≠ 0 := by
    dsimp only [S_abs]
    rw [absorbingOuterAsymptotic_def, wedgeExponent_pi_div_nat (by omega)]
    have hA_pos : 0 < absorbingAmplitude (n : ℝ) := absorbingAmplitude_pos hn_pos
    have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
    have hrpow_pos : 0 < (r / Real.sqrt (D * t)) ^ (n : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hr hs_pos) _
    exact ne_of_gt (mul_pos (mul_pos hA_pos hrpow_pos) hcos_pos)
  have hcross :=
    (tendsto_crossover_to_absorbing hn hD ht hr (ne_of_gt hcos_pos)).mul_const S_abs
  rw [one_mul] at hcross
  refine hcross.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [laplaceTransform_exactLocalTimeAsympMeasure hn hD ht (le_of_lt hr) hφ_low_le hφ_high_le hq]
  exact div_mul_cancel₀ _ hS_abs_ne

/-! ### 3. First-Crossing Time Duality and First-Crossing PDFs -/

/-- First-crossing time `T_ℓ = inf {t > 0 : L(t) > ℓ}` at which a path `L : ℝ → ℝ` first
exceeds threshold `ℓ` (line 607). -/
noncomputable def firstCrossingTime (L : ℝ → ℝ) (l : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ l < L t}

lemma firstCrossingTime_def (L : ℝ → ℝ) (l : ℝ) :
    firstCrossingTime L l = sInf {t : ℝ | 0 < t ∧ l < L t} := by
  unfold firstCrossingTime; rfl

private lemma firstCrossingSet_bddBelow (L : ℝ → ℝ) (l : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ l < L t} :=
  ⟨0, fun _ ht ↦ le_of_lt ht.1⟩

/-- If `L` is nondecreasing and `L(t) < ℓ`, then `t ≤ T_ℓ`. -/
theorem firstCrossingTime_ge_of_lt
    {L : ℝ → ℝ} (hmono : Monotone L) (hunb : ∀ l : ℝ, ∃ t : ℝ, 0 < t ∧ l < L t)
    {t l : ℝ} (hlt : L t < l) :
    t ≤ firstCrossingTime L l := by
  rw [firstCrossingTime_def]
  exact le_csInf (hunb l) fun _ hs ↦ le_of_lt (hmono.reflect_lt (lt_trans hlt hs.2))

/-- If `L` is nondecreasing and `T_ℓ < t`, then `ℓ ≤ L(t)`. -/
theorem le_of_firstCrossingTime_lt
    {L : ℝ → ℝ} (hmono : Monotone L) (hunb : ∀ l : ℝ, ∃ t : ℝ, 0 < t ∧ l < L t)
    {t l : ℝ} (hlt : firstCrossingTime L l < t) :
    l ≤ L t := by
  rw [firstCrossingTime_def] at hlt
  have hne : {s : ℝ | 0 < s ∧ l < L s}.Nonempty := hunb l
  rcases exists_lt_of_csInf_lt hne hlt with ⟨s, hs, hst⟩
  exact le_trans (le_of_lt hs.2) (hmono (le_of_lt hst))

/-- Measure-theoretic level-crossing duality `P(ℓ_t < ℓ) = P(T_ℓ > t)` for any pathwise
nondecreasing (`Monotone`) process `L : Ω → ℝ → ℝ` (not requiring strict monotonicity!) with
atomless marginals `P(L_t = ℓ) = 0` and `P(T_ℓ = t) = 0` (Section 3, lines 609–611). -/
theorem measure_lt_eq_measure_gt_firstCrossingTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ → ℝ}
    (hmono : ∀ ω, Monotone (L ω))
    (hunb : ∀ ω (l : ℝ), ∃ s : ℝ, 0 < s ∧ l < L ω s)
    {t l : ℝ} (ht : 0 < t)
    (h_atom_L : P {ω | L ω t = l} = 0)
    (h_atom_T : P {ω | firstCrossingTime (L ω) l = t} = 0) :
    P {ω | L ω t < l} = P {ω | t < firstCrossingTime (L ω) l} := by
  refine le_antisymm ?_ ?_
  · have hsub :
        {ω | L ω t < l} ⊆
          {ω | t < firstCrossingTime (L ω) l} ∪ {ω | firstCrossingTime (L ω) l = t} := by
      intro ω hω
      have hle : t ≤ firstCrossingTime (L ω) l :=
        firstCrossingTime_ge_of_lt (hmono ω) (hunb ω) hω
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq.symm
    calc
      P {ω | L ω t < l}
        ≤ P ({ω | t < firstCrossingTime (L ω) l} ∪ {ω | firstCrossingTime (L ω) l = t}) :=
          measure_mono hsub
      _ ≤ P {ω | t < firstCrossingTime (L ω) l} + P {ω | firstCrossingTime (L ω) l = t} :=
          measure_union_le _ _
      _ = P {ω | t < firstCrossingTime (L ω) l} := by rw [h_atom_T, add_zero]
  · have hsub :
        {ω | t < firstCrossingTime (L ω) l} ⊆ {ω | L ω t < l} ∪ {ω | L ω t = l} := by
      intro ω hω
      have hle : L ω t ≤ l := by
        by_contra! hgt
        have hinf : firstCrossingTime (L ω) l ≤ t := by
          rw [firstCrossingTime_def]
          exact csInf_le (firstCrossingSet_bddBelow (L ω) l) ⟨ht, hgt⟩
        have hω' : t < firstCrossingTime (L ω) l := hω
        linarith
      exact lt_or_eq_of_le hle
    calc
      P {ω | t < firstCrossingTime (L ω) l}
        ≤ P ({ω | L ω t < l} ∪ {ω | L ω t = l}) := measure_mono hsub
      _ ≤ P {ω | L ω t < l} + P {ω | L ω t = l} := measure_union_le _ _
      _ = P {ω | L ω t < l} := by rw [h_atom_L, add_zero]

/-- Level-crossing duality `{L(t) < ℓ} ↔ {t < T_ℓ}` at `t > 0` for continuous strictly
increasing paths on `(0, ∞)`. -/
theorem lt_firstCrossingTime_iff
    {L : ℝ → ℝ} (hstrict : StrictMonoOn L (Set.Ioi 0))
    (hcont : ContinuousOn L (Set.Ioi 0))
    (hunb : ∀ l : ℝ, ∃ t : ℝ, 0 < t ∧ l < L t)
    {t l : ℝ} (ht : 0 < t) :
    L t < l ↔ t < firstCrossingTime L l := by
  rw [firstCrossingTime_def]
  constructor
  · intro hlt
    have hnhds : {s : ℝ | L s < l} ∈ nhds t :=
      (hcont.continuousAt (Ioi_mem_nhds ht)).preimage_mem_nhds (Iio_mem_nhds hlt)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr_pos, hball⟩
    refine lt_of_lt_of_le (by linarith : t < t + r / 2) (le_csInf (hunb l) fun s hs ↦ ?_)
    by_contra! hsu
    rcases le_or_gt s t with hst | hts
    · have hLs : L s ≤ L t := hstrict.monotoneOn hs.1 ht hst
      linarith [hs.2]
    · have hs_ball : s ∈ Metric.ball t r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        linarith
      have hLs_lt : L s < l := hball hs_ball
      linarith [hs.2]
  · intro hlt
    by_contra! hle
    set u : ℝ := (t + sInf {s : ℝ | 0 < s ∧ l < L s}) / 2
    have hu_pos : 0 < u := by
      dsimp only [u]
      linarith
    have ht_lt_u : t < u := by
      dsimp only [u]
      linarith
    have hu_lt_inf : u < sInf {s : ℝ | 0 < s ∧ l < L s} := by
      dsimp only [u]
      linarith
    have hLu : l < L u := lt_of_le_of_lt hle (hstrict ht hu_pos ht_lt_u)
    have hinf_le : sInf {s : ℝ | 0 < s ∧ l < L s} ≤ u :=
      csInf_le (firstCrossingSet_bddBelow L l) ⟨hu_pos, hLu⟩
    linarith

/-- Level-crossing duality `{T_ℓ < t} ↔ {ℓ < L(t)}` at `t > 0` for continuous strictly
increasing paths on `(0, ∞)`. -/
theorem firstCrossingTime_lt_iff
    {L : ℝ → ℝ} (hstrict : StrictMonoOn L (Set.Ioi 0))
    (hcont : ContinuousOn L (Set.Ioi 0))
    (hunb : ∀ l : ℝ, ∃ t : ℝ, 0 < t ∧ l < L t)
    {t l : ℝ} (ht : 0 < t) :
    firstCrossingTime L l < t ↔ l < L t := by
  rw [firstCrossingTime_def]
  constructor
  · intro hlt
    have hne : {s : ℝ | 0 < s ∧ l < L s}.Nonempty := hunb l
    rcases exists_lt_of_csInf_lt hne hlt with ⟨s, hs, hst⟩
    exact lt_trans hs.2 (hstrict hs.1 ht hst)
  · intro hlt
    have hnhds : {s : ℝ | l < L s} ∈ nhds t :=
      (hcont.continuousAt (Ioi_mem_nhds ht)).preimage_mem_nhds (Ioi_mem_nhds hlt)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr_pos, hball⟩
    set s : ℝ := max (t / 2) (t - r / 2)
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_lt_t : s < t := max_lt (by linarith) (by linarith)
    have hs_ball : s ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_t), neg_sub]
      have : t - r / 2 ≤ s := le_max_right _ _
      linarith
    have hLs : l < L s := hball hs_ball
    exact lt_of_le_of_lt (csInf_le (firstCrossingSet_bddBelow L l) ⟨hs_pos, hLs⟩) hs_lt_t

/-- Asymptotic first-crossing time PDF `U(ℓ, t | 0) = -∂_t ∫_0^ℓ ρ(ℓ', t | 0) dℓ'` for a
particle starting at the wedge apex (Eq. (25)). -/
noncomputable def apexFirstCrossingPdfAsymp (α B₀ D t l : ℝ) : ℝ :=
  -deriv (fun s ↦ ∫ l' in (0 : ℝ)..l, apexLocalTimePdfAsymp α B₀ D s l') t

lemma apexFirstCrossingPdfAsymp_def (α B₀ D t l : ℝ) :
    apexFirstCrossingPdfAsymp α B₀ D t l =
      -deriv (fun s ↦ ∫ l' in (0 : ℝ)..l, apexLocalTimePdfAsymp α B₀ D s l') t := by
  unfold apexFirstCrossingPdfAsymp; rfl

private lemma sqrt_mul_rpow_neg
    {D s ν : ℝ} (hD : 0 < D) (hs : 0 < s) :
    (Real.sqrt (D * s)) ^ (-ν) = D ^ (-(ν / 2)) * s ^ (-(ν / 2)) := by
  have hDs : 0 < D * s := mul_pos hD hs
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hDs),
    Real.mul_rpow (le_of_lt hD) (le_of_lt hs), show (1 : ℝ) / 2 * -ν = -(ν / 2) by ring]

private lemma two_rpow_two_sub_mul_half (n : ℕ) :
    (2 : ℝ) ^ (2 - (n : ℝ)) * ((1 : ℝ) / 2) = (2 : ℝ) ^ (1 - (n : ℝ)) := by
  have hsplit : (2 : ℝ) ^ (2 - (n : ℝ)) = (2 : ℝ) ^ (1 - (n : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [hsplit, Real.rpow_one]
  ring

private lemma nat_mul_Gamma_nat {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.Gamma (m : ℝ) = (m.factorial : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk, Nat.factorial_succ]
  push_cast
  rw [Real.Gamma_nat_eq_factorial k]

private lemma integral_apexLocalTimePdfAsymp_Ioc
    {α B₀ D s l : ℝ} (hα : 0 < α) (hD : 0 < D) (hs : 0 < s) (hl : 0 < l) :
    ∫ l' in (0 : ℝ)..l, apexLocalTimePdfAsymp α B₀ D s l' =
      (B₀ * l ^ wedgeExponent α / (wedgeExponent α * Real.Gamma (wedgeExponent α)) *
        D ^ (-(wedgeExponent α / 2))) * s ^ (-(wedgeExponent α / 2)) := by
  have hν_pos : 0 < wedgeExponent α := by
    rw [wedgeExponent_def]
    exact div_pos Real.pi_pos hα
  have hae : ∀ᵐ l' : ℝ ∂volume, l' ∈ Set.uIoc 0 l →
      apexLocalTimePdfAsymp α B₀ D s l' =
        ((B₀ / Real.Gamma (wedgeExponent α)) * (Real.sqrt (D * s)) ^ (-wedgeExponent α)) *
          l' ^ (wedgeExponent α - 1) := by
    refine ae_of_all _ fun l' hl' ↦ ?_
    rw [Set.uIoc_of_le (le_of_lt hl)] at hl'
    exact apexLocalTimePdfAsymp_eq_rpow hD hs hl'.1
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < wedgeExponent α - 1)),
    sub_add_cancel, Real.zero_rpow (ne_of_gt hν_pos), sub_zero, sqrt_mul_rpow_neg hD hs]
  ring

/-- Closed-form asymptotic first-crossing PDF at the wedge apex (Eq. (26)):
`U(ℓ, t | 0) = (B_0 / (2 Γ(π / α))) * (ℓ / √(D t))^{π / α} / t`. -/
theorem apexFirstCrossingPdfAsymp_eq
    {α B₀ D t l : ℝ} (hα : 0 < α) (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    apexFirstCrossingPdfAsymp α B₀ D t l =
      (B₀ / (2 * Real.Gamma (wedgeExponent α))) *
        ((l / Real.sqrt (D * t)) ^ wedgeExponent α / t) := by
  have hν_pos : 0 < wedgeExponent α := by
    rw [wedgeExponent_def]
    exact div_pos Real.pi_pos hα
  have hν_ne : wedgeExponent α ≠ 0 := ne_of_gt hν_pos
  have hgam_ne : Real.Gamma (wedgeExponent α) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hν_pos)
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hsqrt_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  set K : ℝ := B₀ * l ^ wedgeExponent α / (wedgeExponent α * Real.Gamma (wedgeExponent α)) *
    D ^ (-(wedgeExponent α / 2))
  have hev : (fun s ↦ ∫ l' in (0 : ℝ)..l, apexLocalTimePdfAsymp α B₀ D s l') =ᶠ[nhds t]
      (fun s ↦ K * s ^ (-(wedgeExponent α / 2))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact integral_apexLocalTimePdfAsymp_Ioc hα hD hs hl
  rw [apexFirstCrossingPdfAsymp_def, hev.deriv_eq,
    ((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).const_mul K).deriv]
  have ht_pow : t ^ (-(wedgeExponent α / 2) - 1) = t ^ (-(wedgeExponent α / 2)) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  have hdiv_pow : (l / Real.sqrt (D * t)) ^ wedgeExponent α =
      l ^ wedgeExponent α * (D ^ (-(wedgeExponent α / 2)) * t ^ (-(wedgeExponent α / 2))) := by
    rw [Real.div_rpow (le_of_lt hl) (le_of_lt hsqrt_pos), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hsqrt_pos), sqrt_mul_rpow_neg hD ht]
  rw [ht_pow, hdiv_pow]
  dsimp only [K]
  field_simp

/-- Asymptotic survival probability `P_{x_0}(T_ℓ > t) = P_{x_0}(ℓ_t < ℓ)` for `α = π / n`
obtained by integrating the no-contact Dirac atom and regular local time density over `[0, ℓ)`. -/
noncomputable def exactLocalTimeSurvivalCdf (n : ℕ) (D t r φ l : ℝ) : ℝ :=
  absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ +
    ∫ l' in (0 : ℝ)..l, exactLocalTimeRegularDensity n D t r φ l'

lemma exactLocalTimeSurvivalCdf_def (n : ℕ) (D t r φ l : ℝ) :
    exactLocalTimeSurvivalCdf n D t r φ l =
      absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D t r φ +
        ∫ l' in (0 : ℝ)..l, exactLocalTimeRegularDensity n D t r φ l' := by
  unfold exactLocalTimeSurvivalCdf; rfl

/-- Asymptotic first-crossing time PDF `U(ℓ, t | x_0) = -∂_t P_{x_0}(T_ℓ > t)` for `α = π / n`
(Eq. (25)). -/
noncomputable def exactFirstCrossingPdfAsymp (n : ℕ) (D t r φ l : ℝ) : ℝ :=
  -deriv (fun s ↦ exactLocalTimeSurvivalCdf n D s r φ l) t

lemma exactFirstCrossingPdfAsymp_def (n : ℕ) (D t r φ l : ℝ) :
    exactFirstCrossingPdfAsymp n D t r φ l =
      -deriv (fun s ↦ exactLocalTimeSurvivalCdf n D s r φ l) t := by
  unfold exactFirstCrossingPdfAsymp; rfl

private lemma intervalIntegrable_finset_sum_Ioc
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (l : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 l) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume 0 l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_Ioc
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (l : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 l) :
    ∫ x in (0 : ℝ)..l, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..l, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_Ioc s f l fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exactLocalTimeSurvivalCdf_eq_closed
    {n : ℕ} (hn : 1 ≤ n) {D s r φ l : ℝ} (hD : 0 < D) (hs : 0 < s) (hl : 0 < l) :
    exactLocalTimeSurvivalCdf n D s r φ l =
      (((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2) *
          D ^ (-((n : ℝ) / 2)) * l ^ n *
          ∑ m ∈ range (n + 1),
            wedgeCoeff n m * Real.cos ((m : ℝ) * φ) *
              ((r / l) ^ m / ((n - m).factorial : ℝ))) *
        s ^ (-((n : ℝ) / 2)) := by
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat (by omega)
  have hDs_pos : 0 < D * s := mul_pos hD hs
  have hl_ne : l ≠ 0 := ne_of_gt hl
  set C : ℝ := ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) *
    (Real.Gamma (1 + (n : ℝ) / 2) / (D * s) ^ ((n : ℝ) / 2))
  have hae : ∀ᵐ l' : ℝ ∂volume, l' ∈ Set.uIoc 0 l →
      exactLocalTimeRegularDensity n D s r φ l' =
        ∑ m ∈ range n,
          (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m /
              Real.Gamma ((n - m : ℕ) : ℝ)) *
            l' ^ (((n - m : ℕ) : ℝ) - 1) := by
    refine ae_of_all _ fun l' hl' ↦ ?_
    rw [Set.uIoc_of_le (le_of_lt hl)] at hl'
    exact exactLocalTimeRegularDensity_eq_sum_rpow n D s r φ hl'.1
  have hint_reg : ∫ l' in (0 : ℝ)..l, exactLocalTimeRegularDensity n D s r φ l' =
      C * l ^ n *
        ∑ m ∈ range n,
          wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((r / l) ^ m / ((n - m).factorial : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral_finset_sum_Ioc (range n)
        (fun (m : ℕ) (l' : ℝ) ↦
          (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m /
              Real.Gamma ((n - m : ℕ) : ℝ)) * l' ^ (((n - m : ℕ) : ℝ) - 1))
        l (fun m hm ↦ ?_),
      Finset.mul_sum]
    · refine Finset.sum_congr (M := ℝ) rfl fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnm_ne : ((n - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hnm_pos
      have hgam_ne : Real.Gamma ((n - m : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hnm_pos)
      have hfac_ne : (((n - m).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_l : r ^ m * l ^ ((n - m : ℕ) : ℝ) = l ^ n * (r / l) ^ m := by
        rw [Real.rpow_natCast, div_pow,
          show l ^ n = l ^ m * l ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm_lt)]]
        field_simp
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < ((n - m : ℕ) : ℝ) - 1)),
        sub_add_cancel, Real.zero_rpow hnm_ne, sub_zero]
      have hgam_fac := nat_mul_Gamma_nat (by omega : 1 ≤ n - m)
      have hmain :
          (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * r ^ m / Real.Gamma ((n - m : ℕ) : ℝ)) *
            (l ^ ((n - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) =
          (C * wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (r ^ m * l ^ ((n - m : ℕ) : ℝ))) /
            (((n - m : ℕ) : ℝ) * Real.Gamma ((n - m : ℕ) : ℝ)) := by field_simp
      rw [hmain, hpow_l, hgam_fac]
      field_simp
    · have hm_lt : m < n := Finset.mem_range.mp hm
      have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < ((n - m : ℕ) : ℝ) - 1)).const_mul _
  have hs_pow : (Real.sqrt (D * s)) ^ n = (D * s) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hDs_pos)]
    congr 1
    ring
  have habs_eq : absorbingOuterAsymptotic (Real.pi / (n : ℝ)) D s r φ =
      C * l ^ n *
        (wedgeCoeff n n * Real.cos ((n : ℝ) * φ) * ((r / l) ^ n / ((n - n).factorial : ℝ))) := by
    rw [absorbingOuterAsymptotic_def, hν, absorbingAmplitude_def, Real.rpow_natCast, div_pow,
      hs_pow, wedgeCoeff_self hn, add_comm (1 : ℝ) (n : ℝ), Real.Gamma_nat_eq_factorial n,
      Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, div_pow]
    dsimp only [C]
    have hln_ne : l ^ n ≠ 0 := pow_ne_zero n hl_ne
    field_simp
  rw [exactLocalTimeSurvivalCdf_def, hint_reg, habs_eq, ← mul_add,
    add_comm (wedgeCoeff n n * Real.cos ((n : ℝ) * φ) * ((r / l) ^ n / ((n - n).factorial : ℝ))),
    ← Finset.sum_range_succ]
  have hDs_rpow : ((D * s) ^ ((n : ℝ) / 2))⁻¹ = D ^ (-((n : ℝ) / 2)) * s ^ (-((n : ℝ) / 2)) := by
    rw [← Real.rpow_neg (le_of_lt hDs_pos), Real.mul_rpow (le_of_lt hD) (le_of_lt hs)]
  dsimp only [C]
  rw [div_eq_mul_inv _ ((D * s) ^ ((n : ℝ) / 2)), hDs_rpow]
  ring

/-- Repaired closed-form asymptotic first-crossing PDF for `α = π / n` (Eq. (27) with the
restored `1 / (n - m)!` factorial factor). -/
theorem exactFirstCrossingPdfAsymp_eq
    {n : ℕ} (hn : 1 ≤ n) {D t r φ l : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    exactFirstCrossingPdfAsymp n D t r φ l =
      ((n : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) / Real.pi) *
        (Real.Gamma (1 + (n : ℝ) / 2) / t) * (l / Real.sqrt (D * t)) ^ n *
        ∑ m ∈ range (n + 1),
          wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((r / l) ^ m / ((n - m).factorial : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  set K : ℝ := ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2) *
    D ^ (-((n : ℝ) / 2)) * l ^ n *
    ∑ m ∈ range (n + 1),
      wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * ((r / l) ^ m / ((n - m).factorial : ℝ))
  have hev : (fun s ↦ exactLocalTimeSurvivalCdf n D s r φ l) =ᶠ[nhds t]
      (fun s ↦ K * s ^ (-((n : ℝ) / 2))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact exactLocalTimeSurvivalCdf_eq_closed hn hD hs hl
  rw [exactFirstCrossingPdfAsymp_def, hev.deriv_eq,
    ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul K).deriv]
  have ht_pow : t ^ (-((n : ℝ) / 2) - 1) = t ^ (-((n : ℝ) / 2)) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  have hdiv_pow : (l / Real.sqrt (D * t)) ^ n =
      l ^ n * (D ^ (-((n : ℝ) / 2)) * t ^ (-((n : ℝ) / 2))) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (Real.sqrt (D * t)) n,
      ← Real.rpow_neg (le_of_lt hsqrt_pos), sqrt_mul_rpow_neg hD ht]
  rw [ht_pow, hdiv_pow, ← two_rpow_two_sub_mul_half n]
  dsimp only [K]
  simp only [div_eq_mul_inv]
  ring

/-- At the apex `r = 0`, the repaired `α = π / n` first-crossing PDF agrees with the general
apex formula `apexFirstCrossingPdfAsymp`. -/
theorem exactFirstCrossingPdfAsymp_apex
    {n : ℕ} (hn : 1 ≤ n) {D t φ l : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    exactFirstCrossingPdfAsymp n D t 0 φ l =
      apexFirstCrossingPdfAsymp (Real.pi / (n : ℝ)) (exactWedgePrefactor n 1 0 0) D t l := by
  have hn_ne : n ≠ 0 := by omega
  have hα : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat hn_ne
  rw [exactFirstCrossingPdfAsymp_eq hn hD ht hl,
    apexFirstCrossingPdfAsymp_eq hα hD ht hl, exactWedgePrefactor_apex, hν,
    Real.rpow_natCast, Finset.sum_range_succ']
  have hzero_sum : ∑ m ∈ range n,
      wedgeCoeff n (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) *
        ((0 / l) ^ (m + 1) / ((n - (m + 1)).factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hzero_sum, zero_add]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, wedgeCoeff_zero, pow_zero, Nat.sub_zero,
    mul_one, one_mul]
  have hn_cast_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hgam_ne : Real.Gamma (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega)))
  rw [← two_rpow_two_sub_mul_half n, ← nat_mul_Gamma_nat hn]
  field_simp

/-! ### 4. Literal Printed Eq. (27) Analysis and Counterexamples for `n ≥ 2` -/

/-- Unrepaired expression from printed Eq. (27) (, wedge_v6.tex:630),
which omits the `1 / (n - m)!` factor in the finite sum. -/
noncomputable def printedEq630Unrepaired (n : ℕ) (D t r φ l : ℝ) : ℝ :=
  ((n : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) / Real.pi) *
    (Real.Gamma (1 + (n : ℝ) / 2) / t) * (l / Real.sqrt (D * t)) ^ n *
    ∑ m ∈ range (n + 1), wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (r / l) ^ m

lemma printedEq630Unrepaired_def (n : ℕ) (D t r φ l : ℝ) :
    printedEq630Unrepaired n D t r φ l =
      ((n : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) / Real.pi) *
        (Real.Gamma (1 + (n : ℝ) / 2) / t) * (l / Real.sqrt (D * t)) ^ n *
        ∑ m ∈ range (n + 1), wedgeCoeff n m * Real.cos ((m : ℝ) * φ) * (r / l) ^ m := by
  unfold printedEq630Unrepaired; rfl

/-- For the half-plane `n = 1` (`(1 - 0)! = (1 - 1)! = 1`),
printed Eq. (27) (, wedge_v6.tex:630) coincides with the true asymptotic
first-crossing density `exactFirstCrossingPdfAsymp 1`. -/
theorem printedEq630Unrepaired_one_eq
    {D t r φ l : ℝ} (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    printedEq630Unrepaired 1 D t r φ l = exactFirstCrossingPdfAsymp 1 D t r φ l := by
  rw [printedEq630Unrepaired_def, exactFirstCrossingPdfAsymp_eq le_rfl hD ht hl,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- At the apex `r = 0`, printed Eq. (27) (, wedge_v6.tex:630)
overestimates the true asymptotic first-crossing density `exactFirstCrossingPdfAsymp n D t 0 φ l`
by an exact factor of `n!` for every `n ≥ 1`. -/
theorem printedEq630Unrepaired_apex_eq_factorial_mul
    {n : ℕ} (hn : 1 ≤ n) {D t φ l : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    printedEq630Unrepaired n D t 0 φ l =
      (n.factorial : ℝ) * exactFirstCrossingPdfAsymp n D t 0 φ l := by
  rw [printedEq630Unrepaired_def, exactFirstCrossingPdfAsymp_eq hn hD ht hl,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero1 : ∑ m ∈ range n,
      wedgeCoeff n (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) * (0 / l) ^ (m + 1) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
  have hzero2 : ∑ m ∈ range n,
      wedgeCoeff n (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) *
        ((0 / l) ^ (m + 1) / ((n - (m + 1)).factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hzero1, hzero2, zero_add, zero_add]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, wedgeCoeff_zero, pow_zero, Nat.sub_zero,
    mul_one, one_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- General counterexample for every `n ≥ 2`: at the apex `r = 0` for any `D > 0`, `t > 0`, and
`l > 0`, printed Eq. (27) (, wedge_v6.tex:630) strictly disagrees with
`-∂_t P_{x_0}(T_ℓ > t)`. -/
theorem printedEq630Unrepaired_ne_exactFirstCrossingPdfAsymp_of_two_le
    {n : ℕ} (hn : 2 ≤ n) {D t φ l : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hl : 0 < l) :
    printedEq630Unrepaired n D t 0 φ l ≠ exactFirstCrossingPdfAsymp n D t 0 φ l := by
  have hn1 : 1 ≤ n := by omega
  rw [printedEq630Unrepaired_apex_eq_factorial_mul hn1 hD ht hl]
  have hpos : 0 < exactFirstCrossingPdfAsymp n D t 0 φ l := by
    rw [exactFirstCrossingPdfAsymp_apex hn1 hD ht hl,
      apexFirstCrossingPdfAsymp_eq (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hD ht hl,
      exactWedgePrefactor_apex, wedgeExponent_pi_div_nat (by omega)]
    have h1 : 0 < (2 : ℝ) ^ (2 - (n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have h2 : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
    have h4 : 0 < (l / Real.sqrt (D * t)) ^ (n : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hl (Real.sqrt_pos.mpr (mul_pos hD ht))) _
    positivity
  have hfac_nat : 1 < n.factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : 1 ≤ (k + 1) * k.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos k)
    exact lt_of_lt_of_le (by omega : 1 < 2 * 1) (Nat.mul_le_mul (by omega) h1)
  have hfac_gt : (1 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast hfac_nat
  intro heq
  nlinarith

/-- Evaluation of the unrepaired printed Eq. (27) (, wedge_v6.tex:630) at
the quadrant apex (`n = 2`, `D = 1`, `t = 1`, `r = 0`, `φ = 0`, `l = 1`), giving `1 / π`. -/
theorem printedEq630Unrepaired_two_apex :
    printedEq630Unrepaired 2 1 1 0 0 1 = 1 / Real.pi := by
  rw [printedEq630Unrepaired_def, Finset.sum_range_succ']
  have hzero : ∑ m ∈ range 2,
      wedgeCoeff 2 (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * 0) * ((0 : ℝ) / 1) ^ (m + 1) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hzero, zero_add]
  have hpow2 : (2 : ℝ) ^ (1 - (2 : ℝ)) = (1 : ℝ) / 2 := by
    rw [show (1 : ℝ) - (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hgam2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
    rw [show (1 : ℝ) + (2 : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, Real.cos_zero, wedgeCoeff_zero, pow_zero,
    mul_one, Real.sqrt_one, div_one, one_pow]
  rw [hpow2, hgam2]
  norm_num

/-- Evaluation of the repaired first-crossing PDF at the same quadrant apex parameters
(`n = 2`, `D = 1`, `t = 1`, `r = 0`, `φ = 0`, `l = 1`), giving `1 / (2 π)`. -/
theorem exactFirstCrossingPdfAsymp_two_apex :
    exactFirstCrossingPdfAsymp 2 1 1 0 0 1 = 1 / (2 * Real.pi) := by
  rw [exactFirstCrossingPdfAsymp_apex (by omega) zero_lt_one zero_lt_one zero_lt_one,
    apexFirstCrossingPdfAsymp_eq (by positivity) zero_lt_one zero_lt_one zero_lt_one,
    exactWedgePrefactor_two_apex, wedgeExponent_pi_div_nat (by omega)]
  have hgam2 : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
    rw [show ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num
  rw [hgam2]
  simp only [mul_one, Real.sqrt_one, div_one, Real.one_rpow]
  ring

/-- Counterexample demonstrating the missing `1 / (n - m)!` factor in
printed Eq. (27) (, wedge_v6.tex:630): at `n = 2`, `D = 1`, `t = 1`, `r = 0`,
`φ = 0`, `l = 1`, the printed formula gives `1 / π` whereas the true derivative
`-∂_t P_{x_0}(T_ℓ > t)` equals `1 / (2 π)`. -/
theorem printedEq630Unrepaired_ne_exactFirstCrossingPdfAsymp_two :
    printedEq630Unrepaired 2 1 1 0 0 1 ≠ exactFirstCrossingPdfAsymp 2 1 1 0 0 1 := by
  rw [printedEq630Unrepaired_two_apex, exactFirstCrossingPdfAsymp_two_apex, one_div, one_div, ne_eq,
    inv_inj]
  intro h
  linarith [Real.pi_pos]

end Papers.arxiv_2609_02665
