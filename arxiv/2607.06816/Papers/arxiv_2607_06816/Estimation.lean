module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Probability.Distributions.LogNormal.Quantile

import TauCeti.Probability.Distributions.LogNormal.Scaling

/-!
# Demand Estimation Pipeline: Calendar Baselines, Shocks, GMM, and Log-Normal Emissions

Formalization of the mathematical identities and statistical properties of Section 4.1
(`sec:estimation_overview` and `sec:gmm`, lines 408–455) of
*Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed
Markov Decision Process* (`arXiv:2607.06816v1`, `main.tex`),
built directly over `Mathlib` (`Finset`, `Real.log`, `Real.exp`, `Real.pi`, `Real.sqrt`,
`Convexity.StdSimplex`, `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.variance`) and
`TauCeti` (`TauCeti.Probability.logNormalMeasure`, `TauCeti.Probability.logNormalPDFReal`).
All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Calendar baseline, sample-mean optimality, and BLUE properties**:
  `Papers.arxiv_2607_06816.calendarBaseline`, `Papers.arxiv_2607_06816.calendarBaseline_def`,
  `Papers.arxiv_2607_06816.calendarBaseline_singleton`,
  `Papers.arxiv_2607_06816.calendarBaseline_const`,
  `Papers.arxiv_2607_06816.calendarBaseline_add`,
  `Papers.arxiv_2607_06816.calendarBaseline_smul`,
  `Papers.arxiv_2607_06816.card_mul_calendarBaseline`,
  `Papers.arxiv_2607_06816.sum_sub_calendarBaseline`,
  `Papers.arxiv_2607_06816.sum_sq_sub_eq_calendarBaseline_add`,
  `Papers.arxiv_2607_06816.calendarBaseline_minimizes_sse`,
  `Papers.arxiv_2607_06816.calendarBaseline_sse_eq_iff`,
  `Papers.arxiv_2607_06816.calendarBaseline_sse_lt_of_ne`,
  `Papers.arxiv_2607_06816.calendarBaseline_nonneg`,
  `Papers.arxiv_2607_06816.calendarBaseline_pos`,
  `Papers.arxiv_2607_06816.calendarBaseline_mem_Icc`,
  `Papers.arxiv_2607_06816.integral_calendarBaseline_eq`,
  `Papers.arxiv_2607_06816.calendarBaseline_variance_le_linear_unbiased`,
  `Papers.arxiv_2607_06816.variance_calendarBaseline_le_linear_unbiased`.
- **Continuity-corrected multiplicative shocks and log-shocks**:
  `Papers.arxiv_2607_06816.demandShock`, `Papers.arxiv_2607_06816.demandShock_def`,
  `Papers.arxiv_2607_06816.logShock`, `Papers.arxiv_2607_06816.logShock_def`,
  `Papers.arxiv_2607_06816.demandShock_self`, `Papers.arxiv_2607_06816.demandShock_pos`,
  `Papers.arxiv_2607_06816.demandShock_pos_of_gt_neg_one`,
  `Papers.arxiv_2607_06816.demandShock_eq_one_iff`,
  `Papers.arxiv_2607_06816.demandShock_gt_one_iff`,
  `Papers.arxiv_2607_06816.demandShock_lt_one_iff`,
  `Papers.arxiv_2607_06816.logShock_eq_sub`, `Papers.arxiv_2607_06816.logShock_self`,
  `Papers.arxiv_2607_06816.exp_logShock`, `Papers.arxiv_2607_06816.logShock_eq_zero_iff`,
  `Papers.arxiv_2607_06816.logShock_pos_iff`, `Papers.arxiv_2607_06816.logShock_neg_iff`.
- **Gaussian mixture density and posterior responsibility simplex**:
  `Papers.arxiv_2607_06816.gmmDensity`, `Papers.arxiv_2607_06816.gmmDensity_pos`,
  `Papers.arxiv_2607_06816.integral_gmmDensity_eq_one`,
  `Papers.arxiv_2607_06816.gmmResponsibility`,
  `Papers.arxiv_2607_06816.gmmResponsibility_apply`,
  `Papers.arxiv_2607_06816.gmmResponsibility_pos_of_weight_pos`,
  `Papers.arxiv_2607_06816.gmmResponsibility_lt_one`.
- **Log-normal emission transformation, median, and coefficient of variation**:
  `Papers.arxiv_2607_06816.emissionDensity`,
  `Papers.arxiv_2607_06816.emissionScale_eq`,
  `Papers.arxiv_2607_06816.emissionDensity_eq_gaussianPDFReal_div`,
  `Papers.arxiv_2607_06816.emissionDensity_eq_scale`,
  `Papers.arxiv_2607_06816.gmmResponsibility_eq_emission_posterior`,
  `Papers.arxiv_2607_06816.gaussianReal_map_exp_mul_eq_logNormalMeasure`,
  `Papers.arxiv_2607_06816.integral_Ioi_emissionDensity_eq_one`,
  `Papers.arxiv_2607_06816.logNormalMeasure_median_eq`,
  `Papers.arxiv_2607_06816.emissionMeasure_median_eq`,
  `Papers.arxiv_2607_06816.tendsto_emissionMedian_div_baseline`,
  `Papers.arxiv_2607_06816.logNormalMeasure_coeffVar`.

## Source correspondence

Corresponds to Section 4.1 (`\label{sec:estimation_overview}`, lines 408–455)
of `main.tex` (`arXiv:2607.06816v1`):
- `\label{eq:lambda}` (lines 409–413): `calendarBaseline`, sample-mean least-squares optimality,
  unbiasedness (`integral_calendarBaseline_eq`), and minimum-variance linear unbiased estimation
  (`calendarBaseline_variance_le_linear_unbiased`, `variance_calendarBaseline_le_linear_unbiased`).
- `\label{eq:shock}` (lines 416–420): `demandShock`, `logShock`, continuity correction `+1`,
  threshold equivalence at `1`, and log-difference form.
- `\label{eq:gmm}` and `\label{eq:responsibility}` (lines 427–437): `gmmDensity` and
  `gmmResponsibility` over `ProbabilityTheory.gaussianPDFReal` and
  `Convexity.StdSimplex ℝ (Fin K)`, positivity, unit integral, and interior bounds `(0, 1)`.
- `\label{eq:x_given_k}` and `\label{eq:emission}` (lines 441–455): `emissionDensity` over
  `TauCeti.Probability.logNormalPDFReal`, Jacobian correspondence, scale-shape reparameterization,
  log-normal pushforward law, median scale formula and large-baseline limit, and regime-only
  coefficient of variation $\sqrt{e^{\sigma_k^2} - 1}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

open scoped NNReal

/-! ### Calendar baselines, sample-mean optimality, and BLUE properties -/

section CalendarBaseline

/-- Calendar baseline: the sample mean of realized demand `x` over a finite
set `S` of training observations. -/
noncomputable def calendarBaseline {ι : Type*} (S : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ S, x i) / (S.card : ℝ)

/-- Unfolding identity for `calendarBaseline`. -/
lemma calendarBaseline_def {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    calendarBaseline S x = (∑ i ∈ S, x i) / (S.card : ℝ) := rfl

/-- The calendar baseline of a singleton observation equals that observation. -/
@[simp, grind =]
lemma calendarBaseline_singleton {ι : Type*} (i : ι) (x : ι → ℝ) :
    calendarBaseline {i} x = x i := by
  simp [calendarBaseline_def]

/-- The calendar baseline of a constant function on a nonempty slot equals that constant. -/
@[simp]
lemma calendarBaseline_const {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (c : ℝ) :
    calendarBaseline S (fun _ ↦ c) = c := by
  have hcard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  rw [calendarBaseline_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hcard]

/-- Additivity of the calendar baseline in the demand function. -/
lemma calendarBaseline_add {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    calendarBaseline S (fun i ↦ x i + y i) = calendarBaseline S x + calendarBaseline S y := by
  simp only [calendarBaseline_def, Finset.sum_add_distrib, add_div]

/-- Homogeneity of the calendar baseline under scalar multiplication. -/
lemma calendarBaseline_smul {ι : Type*} (S : Finset ι) (a : ℝ) (x : ι → ℝ) :
    calendarBaseline S (fun i ↦ a * x i) = a * calendarBaseline S x := by
  simp only [calendarBaseline_def, ← Finset.mul_sum, mul_div_assoc]

/-- Multiplying the calendar baseline by the slot size recovers the sample sum on any nonempty
slot `S`. -/
lemma card_mul_calendarBaseline {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (x : ι → ℝ) :
    (S.card : ℝ) * calendarBaseline S x = ∑ i ∈ S, x i := by
  have hcard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  rw [calendarBaseline_def, mul_div_cancel₀ _ hcard]

/-- The sum of centered residuals around the calendar baseline vanishes on any nonempty slot. -/
lemma sum_sub_calendarBaseline {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (x : ι → ℝ) :
    ∑ i ∈ S, (x i - calendarBaseline S x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_mul_calendarBaseline hS x,
    sub_self]

/-- Exact sum-of-squares decomposition around the sample mean:
`∑ i ∈ S, (x i - c) ^ 2 = ∑ i ∈ S, (x i - μ) ^ 2 + S.card * (μ - c) ^ 2`. -/
lemma sum_sq_sub_eq_calendarBaseline_add {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, (x i - c) ^ 2 =
      ∑ i ∈ S, (x i - calendarBaseline S x) ^ 2 +
        (S.card : ℝ) * (calendarBaseline S x - c) ^ 2 := by
  set μ := calendarBaseline S x
  have hcross : ∑ i ∈ S, 2 * (μ - c) * (x i - μ) = 0 := by
    rw [← Finset.mul_sum, sum_sub_calendarBaseline hS x, mul_zero]
  calc
    ∑ i ∈ S, (x i - c) ^ 2
        = ∑ i ∈ S, ((x i - μ) ^ 2 + 2 * (μ - c) * (x i - μ) + (μ - c) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ S, (x i - μ) ^ 2 + ∑ i ∈ S, 2 * (μ - c) * (x i - μ) +
          ∑ _i ∈ S, (μ - c) ^ 2 := by simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ S, (x i - μ) ^ 2 + (S.card : ℝ) * (μ - c) ^ 2 := by
      rw [hcross, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Sample-mean least-squares optimality: for any nonempty slot `S`, the calendar baseline
minimizes the sum of squared errors `∑ i ∈ S, (x i - c) ^ 2` over all `c : ℝ`. -/
theorem calendarBaseline_minimizes_sse {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, (x i - calendarBaseline S x) ^ 2 ≤ ∑ i ∈ S, (x i - c) ^ 2 := by
  rw [sum_sq_sub_eq_calendarBaseline_add hS x c]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Uniqueness of the least-squares minimizer: equality in `calendarBaseline_minimizes_sse` holds
if and only if `c = calendarBaseline S x`. -/
theorem calendarBaseline_sse_eq_iff {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, (x i - calendarBaseline S x) ^ 2 = ∑ i ∈ S, (x i - c) ^ 2 ↔
      c = calendarBaseline S x := by
  rw [sum_sq_sub_eq_calendarBaseline_add hS x c]
  have hcard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  constructor
  · intro h
    have hsq : (S.card : ℝ) * (calendarBaseline S x - c) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hsq with hzero | hdiff
    · exact absurd hzero hcard
    · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)).symm
  · rintro rfl
    simp

/-- Any scalar distinct from the calendar baseline incurs strictly larger sum of squared errors on
a nonempty training slot `S`. -/
theorem calendarBaseline_sse_lt_of_ne {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (x : ι → ℝ) {c : ℝ} (hc : c ≠ calendarBaseline S x) :
    ∑ i ∈ S, (x i - calendarBaseline S x) ^ 2 < ∑ i ∈ S, (x i - c) ^ 2 :=
  lt_of_le_of_ne (calendarBaseline_minimizes_sse hS x c)
    (fun h ↦ hc ((calendarBaseline_sse_eq_iff hS x c).mp h))

/-- Nonnegativity of the calendar baseline: nonnegative demands over a nonempty training slot `S`
yield a nonnegative baseline. -/
theorem calendarBaseline_nonneg {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    0 ≤ calendarBaseline S x := by
  rw [calendarBaseline_def]
  exact div_nonneg (Finset.sum_nonneg hx) (Nat.cast_pos.mpr hS.card_pos).le

/-- Positivity of the calendar baseline for strictly positive demands on a nonempty slot `S`. -/
theorem calendarBaseline_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 < x i) :
    0 < calendarBaseline S x := by
  rw [calendarBaseline_def]
  exact div_pos (Finset.sum_pos (fun i hi ↦ hx i hi) hS) (Nat.cast_pos.mpr hS.card_pos)

/-- If every observation in a nonempty slot `S` lies in `[a, b]`, so does `calendarBaseline S x`. -/
lemma calendarBaseline_mem_Icc {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {x : ι → ℝ}
    {a b : ℝ} (hx : ∀ i ∈ S, x i ∈ Set.Icc a b) :
    calendarBaseline S x ∈ Set.Icc a b := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [calendarBaseline_def, Set.mem_Icc, le_div_iff₀ hcard, div_le_iff₀ hcard]
  have hlo : (S.card : ℝ) * a ≤ ∑ i ∈ S, x i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦ (hx i hi).1
  have hhi : ∑ i ∈ S, x i ≤ (S.card : ℝ) * b := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦ (hx i hi).2
  exact ⟨by linarith, by linarith⟩

/-- Unbiasedness of the calendar baseline: under any measure `P`, if every observation `X i`
(`i ∈ S`, `S` nonempty) is integrable with integral `μ`, then the sample mean
`ω ↦ calendarBaseline S (fun i ↦ X i ω)` has integral `μ`. -/
theorem integral_calendarBaseline_eq {ι Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {S : Finset ι} (hS : S.Nonempty) {X : ι → Ω → ℝ} {μ : ℝ}
    (hX : ∀ i ∈ S, MeasureTheory.Integrable (X i) P)
    (hmean : ∀ i ∈ S, ∫ ω, X i ω ∂P = μ) :
    ∫ ω, calendarBaseline S (fun i ↦ X i ω) ∂P = μ := by
  have hcard : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  simp only [calendarBaseline_def]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_finsetSum S hX,
    Finset.sum_congr rfl fun i hi ↦ hmean i hi, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ μ hcard]

/-- Algebraic minimum-variance inequality for linear unbiased weights: on any nonempty slot `S`,
weights `w : ι → ℝ` summing to `1` over `S`, and common variance `0 ≤ v`, the equal-weight sample
mean variance `v / S.card` is at most `∑ i ∈ S, (w i) ^ 2 * v`. -/
theorem calendarBaseline_variance_le_linear_unbiased {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {w : ι → ℝ} (hw : ∑ i ∈ S, w i = 1) {v : ℝ} (hv : 0 ≤ v) :
    v / (S.card : ℝ) ≤ ∑ i ∈ S, (w i) ^ 2 * v := by
  let n : ℝ := (S.card : ℝ)
  have hn : n ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  have hsq : 0 ≤ ∑ i ∈ S, (w i - 1 / n) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ S, (w i - 1 / n) ^ 2 = (∑ i ∈ S, (w i) ^ 2) - 1 / n := by
    calc
      ∑ i ∈ S, (w i - 1 / n) ^ 2
          = ∑ i ∈ S, ((w i) ^ 2 - (2 / n) * w i + (1 / n) ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i ∈ S, (w i) ^ 2) - (2 / n) * (∑ i ∈ S, w i) + n * (1 / n) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        rfl
      _ = (∑ i ∈ S, (w i) ^ 2) - 1 / n := by rw [hw]; field_simp [hn]; ring
  have hinv : 1 / n ≤ ∑ i ∈ S, (w i) ^ 2 := by linarith
  calc
    v / n = (1 / n) * v := by ring
    _ ≤ (∑ i ∈ S, (w i) ^ 2) * v := mul_le_mul_of_nonneg_right hinv hv
    _ = ∑ i ∈ S, (w i) ^ 2 * v := Finset.sum_mul S (fun i ↦ (w i) ^ 2) v

/-- Measure-theoretic minimum-variance linear unbiased (BLUE) property of `calendarBaseline`: for
any probability measure `P`, nonempty slot `S`, square-integrable pairwise uncorrelated observations
`X i` (`i ∈ S`) with common variance `v`, and linear unbiased weights `∑ i ∈ S, w i = 1`, the
variance of `calendarBaseline S` is at most that of `ω ↦ ∑ i ∈ S, w i * X i ω`. -/
theorem variance_calendarBaseline_le_linear_unbiased {ι Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {S : Finset ι} (hS : S.Nonempty) {X : ι → Ω → ℝ} {w : ι → ℝ} {v : ℝ}
    (hL2 : ∀ i ∈ S, MeasureTheory.MemLp (X i) 2 P)
    (hcov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ProbabilityTheory.covariance (X i) (X j) P = 0)
    (hvar : ∀ i ∈ S, ProbabilityTheory.variance (X i) P = v)
    (hw : ∑ i ∈ S, w i = 1) :
    ProbabilityTheory.variance (fun ω ↦ calendarBaseline S (fun i ↦ X i ω)) P ≤
      ProbabilityTheory.variance (fun ω ↦ ∑ i ∈ S, w i * X i ω) P := by
  have hlin (c : ι → ℝ) :
      ProbabilityTheory.variance (fun ω ↦ ∑ i ∈ S, c i * X i ω) P =
        ∑ i ∈ S, (c i) ^ 2 * v := by
    rw [ProbabilityTheory.variance_fun_sum' (fun i hi ↦ (hL2 i hi).const_mul (c i))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_self (hL2 i hi).aemeasurable, hvar i hi]
      ring
    · intro j hj hji
      rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
        hcov i hi j hj hji.symm, mul_zero, mul_zero]
    · exact fun hnot ↦ False.elim (hnot hi)
  have hbase : (fun ω ↦ calendarBaseline S (fun i ↦ X i ω)) =
      fun ω ↦ ∑ i ∈ S, (S.card : ℝ)⁻¹ * X i ω := by
    ext ω; simp [calendarBaseline_def, div_eq_inv_mul, Finset.mul_sum]
  have ⟨i₀, hi₀⟩ := hS
  have hv : 0 ≤ v := hvar i₀ hi₀ ▸ ProbabilityTheory.variance_nonneg (X i₀) P
  have hn : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  rw [hbase, hlin, hlin]
  have hcard : ∑ _i ∈ S, ((S.card : ℝ)⁻¹) ^ 2 * v = v / (S.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hn]
  rw [hcard]
  exact calendarBaseline_variance_le_linear_unbiased hS hw hv

end CalendarBaseline

/-! ### Multiplicative demand shocks and log-shocks -/

section DemandShock

/-- Continuity-corrected multiplicative demand shock:
`demandShock x μ = (x + 1) / (μ + 1)`. -/
noncomputable def demandShock (x μ : ℝ) : ℝ :=
  (x + 1) / (μ + 1)

/-- Unfolding identity for `demandShock`. -/
lemma demandShock_def (x μ : ℝ) : demandShock x μ = (x + 1) / (μ + 1) := rfl

/-- Continuity-corrected log-shock:
`logShock x μ = Real.log (demandShock x μ)`. -/
noncomputable def logShock (x μ : ℝ) : ℝ :=
  Real.log (demandShock x μ)

/-- Unfolding identity for `logShock`. -/
lemma logShock_def (x μ : ℝ) : logShock x μ = Real.log (demandShock x μ) := rfl

/-- Matching the baseline yields unit multiplicative shock whenever `-1 < μ`. -/
@[simp, grind =]
lemma demandShock_self {μ : ℝ} (hμ : -1 < μ) : demandShock μ μ = 1 := by
  rw [demandShock_def]
  exact div_self (by linarith)

/-- Strict positivity of the demand shock on the full shifted domain `-1 < x`, `-1 < μ`. -/
lemma demandShock_pos_of_gt_neg_one {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    0 < demandShock x μ := by
  rw [demandShock_def]
  exact div_pos (by linarith) (by linarith)

/-- Strict positivity of the demand shock for nonnegative demand `0 ≤ x` and baseline `0 ≤ μ`. -/
theorem demandShock_pos {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    0 < demandShock x μ :=
  demandShock_pos_of_gt_neg_one (by linarith) (by linarith)

/-- For `-1 < μ`, the multiplicative demand shock equals `1` if and only if `x = μ`. -/
lemma demandShock_eq_one_iff_of_gt_neg_one {x μ : ℝ} (hμ : -1 < μ) :
    demandShock x μ = 1 ↔ x = μ := by
  have hden : μ + 1 ≠ 0 := by linarith
  rw [demandShock_def, div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ μ`, the multiplicative demand shock equals `1` if and only if `x = μ`. -/
theorem demandShock_eq_one_iff {x μ : ℝ} (hμ : 0 ≤ μ) :
    demandShock x μ = 1 ↔ x = μ :=
  demandShock_eq_one_iff_of_gt_neg_one (by linarith)

/-- For `0 ≤ μ`, the multiplicative demand shock exceeds `1` if and only if `μ < x`. -/
theorem demandShock_gt_one_iff {x μ : ℝ} (hμ : 0 ≤ μ) :
    1 < demandShock x μ ↔ μ < x := by
  have hden : 0 < μ + 1 := by linarith
  rw [demandShock_def, one_lt_div hden]
  constructor <;> intro h <;> linarith

/-- For `0 ≤ μ`, the multiplicative demand shock is less than `1` if and only if `x < μ`. -/
theorem demandShock_lt_one_iff {x μ : ℝ} (hμ : 0 ≤ μ) :
    demandShock x μ < 1 ↔ x < μ := by
  have hden : 0 < μ + 1 := by linarith
  rw [demandShock_def, div_lt_one hden]
  constructor <;> intro h <;> linarith

/-- Log-difference decomposition of the log-shock for `-1 < x` and `-1 < μ`. -/
theorem logShock_eq_sub {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    logShock x μ = Real.log (x + 1) - Real.log (μ + 1) := by
  rw [logShock_def, demandShock_def, Real.log_div (by linarith) (by linarith)]

/-- Matching the baseline yields zero log-shock whenever `-1 < μ`. -/
@[simp, grind =]
lemma logShock_self {μ : ℝ} (hμ : -1 < μ) : logShock μ μ = 0 := by
  rw [logShock_def, demandShock_self hμ, Real.log_one]

/-- Exponentiating the log-shock recovers the multiplicative demand shock for `-1 < x` and
`-1 < μ`. -/
lemma exp_logShock {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    Real.exp (logShock x μ) = demandShock x μ := by
  rw [logShock_def, Real.exp_log (demandShock_pos_of_gt_neg_one hx hμ)]

/-- For `-1 < x` and `-1 < μ`, the log-shock vanishes if and only if `x = μ`. -/
theorem logShock_eq_zero_iff {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    logShock x μ = 0 ↔ x = μ := by
  rw [logShock_def, Real.log_eq_zero]
  have hpos := demandShock_pos_of_gt_neg_one hx hμ
  have hne : demandShock x μ ≠ 0 := hpos.ne'
  have hnotneg : demandShock x μ ≠ -1 := by linarith
  simp only [hne, hnotneg, false_or, or_false]
  exact demandShock_eq_one_iff_of_gt_neg_one hμ

/-- For `-1 < x` and `-1 < μ`, the log-shock is strictly positive if and only if `μ < x`. -/
theorem logShock_pos_iff {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    0 < logShock x μ ↔ μ < x := by
  rw [logShock_def, Real.log_pos_iff (demandShock_pos_of_gt_neg_one hx hμ).le, demandShock_def,
    one_lt_div (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `-1 < x` and `-1 < μ`, the log-shock is strictly negative if and only if `x < μ`. -/
theorem logShock_neg_iff {x μ : ℝ} (hx : -1 < x) (hμ : -1 < μ) :
    logShock x μ < 0 ↔ x < μ := by
  rw [logShock_def, Real.log_neg_iff (demandShock_pos_of_gt_neg_one hx hμ), demandShock_def,
    div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

end DemandShock

/-! ### Gaussian mixture model and responsibility simplex -/

section GMM

private lemma gaussianPDFReal_sq_pos {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    0 < ProbabilityTheory.gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) y := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only [NNReal.coe_mk]
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  positivity

private lemma exists_weight_pos_of_stdSimplex {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K)) :
    ∃ k : Fin K, 0 < π.weights k := by
  obtain ⟨k, hk⟩ := π.support_weights_nonempty
  exact ⟨k, lt_of_le_of_ne (π.weights_nonneg k) (Finsupp.mem_support_iff.mp hk).symm⟩

/-- One-dimensional `K`-component Gaussian mixture density with mixing weights
`π` in `Convexity.StdSimplex ℝ (Fin K)`, component means `θ`, and component standard deviations `σ`,
defined directly over `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def gmmDensity (K : ℕ) (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin K,
    π.weights k * ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y

/-- Unfolding identity for `gmmDensity`. -/
lemma gmmDensity_def (K : ℕ) (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (y : ℝ) :
    gmmDensity K π θ σ y =
      ∑ k : Fin K,
        π.weights k *
          ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y := rfl

/-- Strict positivity of the Gaussian mixture density for all `y : ℝ` whenever every component has
strictly positive standard deviation `σ k > 0`. -/
theorem gmmDensity_pos {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K)) {θ σ : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (y : ℝ) :
    0 < gmmDensity K π θ σ y := by
  obtain ⟨k₀, hk₀⟩ := exists_weight_pos_of_stdSimplex π
  rw [gmmDensity_def]
  have hterm :
      0 < π.weights k₀ *
        ProbabilityTheory.gaussianPDFReal (θ k₀) (NNReal.mk (σ k₀ ^ 2) (sq_nonneg (σ k₀))) y :=
    mul_pos hk₀ (gaussianPDFReal_sq_pos (hσ k₀) y)
  have hnonneg : ∀ k ∈ Finset.univ,
      0 ≤ π.weights k *
        ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y :=
    fun k _ ↦ mul_nonneg (π.weights_nonneg k) (gaussianPDFReal_sq_pos (hσ k) y).le
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))

/-- Normalization of the Gaussian mixture density to unit integral over `ℝ`. -/
theorem integral_gmmDensity_eq_one {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K))
    {θ σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) :
    ∫ y, gmmDensity K π θ σ y = 1 := by
  simp_rw [gmmDensity_def]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (θ k) _).const_mul (π.weights k)]
  have hint : ∀ k : Fin K,
      ∫ y, ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y = 1 :=
    fun k ↦ ProbabilityTheory.integral_gaussianPDFReal_eq_one (θ k)
      (by rw [← NNReal.coe_ne_zero, NNReal.coe_mk]; exact (sq_pos_of_pos (hσ k)).ne')
  simp_rw [MeasureTheory.integral_const_mul, hint, mul_one]
  exact π.total_of_fintype

/-- GMM posterior responsibility vector, returned directly as an
element of `Convexity.StdSimplex ℝ (Fin K)`. -/
noncomputable def gmmResponsibility (K : ℕ) (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k) (y : ℝ) :
    Convexity.StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    (π.weights k *
      ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y) /
        gmmDensity K π θ σ y
  nonneg k := by
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact div_nonneg
      (mul_nonneg (π.weights_nonneg k) (gaussianPDFReal_sq_pos (hσ k) y).le)
      (gmmDensity_pos π hσ y).le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div, ← gmmDensity_def]
    exact div_self (gmmDensity_pos π hσ y).ne'

/-- Coordinate evaluation of the GMM responsibility simplex. -/
@[simp, grind =]
lemma gmmResponsibility_apply (K : ℕ) (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k) (y : ℝ) (k : Fin K) :
    (gmmResponsibility K π θ σ hσ y).weights k =
      (π.weights k *
        ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y) /
          gmmDensity K π θ σ y := rfl

/-- Clearing the denominator in the responsibility formula. -/
lemma gmmResponsibility_mul_gmmDensity (K : ℕ) (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k) (y : ℝ) (k : Fin K) :
    (gmmResponsibility K π θ σ hσ y).weights k * gmmDensity K π θ σ y =
      π.weights k *
        ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k))) y := by
  rw [gmmResponsibility_apply, div_mul_cancel₀ _ (gmmDensity_pos π hσ y).ne']

/-- Every component with positive prior mixing weight `0 < π.weights k` receives strictly positive
posterior responsibility. -/
theorem gmmResponsibility_pos_of_weight_pos {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K))
    {θ σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (y : ℝ) {k : Fin K} (hk : 0 < π.weights k) :
    0 < (gmmResponsibility K π θ σ hσ y).weights k := by
  rw [gmmResponsibility_apply]
  exact div_pos (mul_pos hk (gaussianPDFReal_sq_pos (hσ k) y)) (gmmDensity_pos π hσ y)

/-- Whenever some other component `j ≠ k` carries positive prior weight, the posterior
responsibility of component `k` is strictly less than `1`. -/
theorem gmmResponsibility_lt_one_of_exists_ne_pos {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K))
    {θ σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (y : ℝ) {k : Fin K}
    (hne : ∃ j : Fin K, j ≠ k ∧ 0 < π.weights j) :
    (gmmResponsibility K π θ σ hσ y).weights k < 1 := by
  obtain ⟨j, hjk, hj⟩ := hne
  have hjpos : 0 < (gmmResponsibility K π θ σ hσ y).weights j :=
    gmmResponsibility_pos_of_weight_pos π hσ y hj
  have hsum :
      (gmmResponsibility K π θ σ hσ y).weights k +
        (gmmResponsibility K π θ σ hσ y).weights j ≤
      ∑ i : Fin K, (gmmResponsibility K π θ σ hσ y).weights i := by
    rw [← Finset.sum_pair hjk.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ (gmmResponsibility K π θ σ hσ y).weights_nonneg i
  rw [(gmmResponsibility K π θ σ hσ y).total_of_fintype] at hsum
  linarith

/-- For `K ≥ 2` and strictly positive mixing weights `∀ j, 0 < π.weights j`, every responsibility
lies strictly in `(0, 1)`. -/
theorem gmmResponsibility_lt_one {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K))
    {θ σ : Fin K → ℝ} (hK : 2 ≤ K) (hπ : ∀ j : Fin K, 0 < π.weights j)
    (hσ : ∀ k, 0 < σ k) (y : ℝ) (k : Fin K) :
    (gmmResponsibility K π θ σ hσ y).weights k < 1 := by
  have hposK : 0 < K := by omega
  let j : Fin K := ⟨(k.1 + 1) % K, Nat.mod_lt _ hposK⟩
  have hjk : j ≠ k := by
    intro h
    have hval : (k.1 + 1) % K = k.1 := congrArg Fin.val h
    rcases (by omega : k.1 + 1 < K ∨ k.1 + 1 = K) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · rw [h1, Nat.mod_self] at hval; omega
  exact gmmResponsibility_lt_one_of_exists_ne_pos π hσ y ⟨j, hjk, hπ j⟩

end GMM

/-! ### Log-normal emission transformation and scale-shape correspondence -/

section LogNormalEmission

/-- Time-specific emission density `f_k(x; d, h)`
evaluating `TauCeti.Probability.logNormalPDFReal` at `x + 1` with log-mean `θ + log (μ + 1)` and
log-variance `σ ^ 2`. -/
noncomputable def emissionDensity (θ σ μ x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (θ + Real.log (μ + 1)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    (x + 1)

/-- Unfolding identity for `emissionDensity`. -/
lemma emissionDensity_def (θ σ μ x : ℝ) :
    emissionDensity θ σ μ x =
      TauCeti.Probability.logNormalPDFReal (θ + Real.log (μ + 1))
        (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (x + 1) := rfl

/-- Strict positivity of `emissionDensity θ σ μ x` for `-1 < x` and `0 < σ`. -/
theorem emissionDensity_pos {θ σ μ x : ℝ} (hx : -1 < x) (hσ : 0 < σ) :
    0 < emissionDensity θ σ μ x := by
  rw [emissionDensity_def, TauCeti.Probability.logNormalPDFReal_of_pos (by linarith)]
  dsimp only [NNReal.coe_mk]
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hx1 : 0 < x + 1 := by linarith
  positivity

/-- Scale multiplier identity: for `-1 < μ`,
`Real.exp (θ + Real.log (μ + 1)) = Real.exp θ * (μ + 1)`. -/
theorem emissionScale_eq {θ μ : ℝ} (hμ : -1 < μ) :
    Real.exp (θ + Real.log (μ + 1)) = Real.exp θ * (μ + 1) := by
  rw [Real.exp_add, Real.exp_log (by linarith)]

/-- Exact Jacobian / change-of-variables correspondence:
for `-1 < μ`, `-1 < x`, and `0 < σ`, the emission density equals the Gaussian log-shock density
divided by the Jacobian `x + 1`. -/
theorem emissionDensity_eq_gaussianPDFReal_div {θ σ μ x : ℝ}
    (hμ : -1 < μ) (hx : -1 < x) (hσ : 0 < σ) :
    emissionDensity θ σ μ x =
      ProbabilityTheory.gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (logShock x μ) /
        (x + 1) := by
  have hxpos : 0 < x + 1 := by linarith
  have hx1 : x + 1 ≠ 0 := hxpos.ne'
  have hsq_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hrad : Real.sqrt (2 * Real.pi * (σ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [emissionDensity_def, TauCeti.Probability.logNormalPDFReal_of_pos hxpos,
    ProbabilityTheory.gaussianPDFReal_def, logShock_eq_sub hx hμ]
  dsimp only [NNReal.coe_mk]
  have hexp :
      Real.log (x + 1) - (θ + Real.log (μ + 1)) =
        Real.log (x + 1) - Real.log (μ + 1) - θ := by ring
  rw [hexp]
  field_simp [hx1, hrad]

/-- Exact scale-shape reparameterization: for `-1 < μ`, `-1 < x`, and
`0 < σ`, `emissionDensity θ σ μ x` coincides with the unit-scale log-normal density of shape `σ`
and scale `Real.exp θ * (μ + 1)`. -/
theorem emissionDensity_eq_scale {θ σ μ x : ℝ}
    (hμ : -1 < μ) (hx : -1 < x) (hσ : 0 < σ) :
    emissionDensity θ σ μ x =
      TauCeti.Probability.logNormalPDFReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
        ((x + 1) / (Real.exp θ * (μ + 1))) / (Real.exp θ * (μ + 1)) := by
  have hxpos : 0 < x + 1 := by linarith
  have hsc_pos : 0 < Real.exp θ * (μ + 1) := mul_pos (Real.exp_pos θ) (by linarith)
  have hquot_pos : 0 < (x + 1) / (Real.exp θ * (μ + 1)) := div_pos hxpos hsc_pos
  have hsq_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hrad : Real.sqrt (2 * Real.pi * (σ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [emissionDensity_def, TauCeti.Probability.logNormalPDFReal_of_pos hxpos,
    TauCeti.Probability.logNormalPDFReal_of_pos hquot_pos, ← emissionScale_eq hμ]
  have hexp_ne : Real.exp (θ + Real.log (μ + 1)) ≠ 0 := Real.exp_ne_zero _
  have hlog :
      Real.log ((x + 1) / Real.exp (θ + Real.log (μ + 1))) - 0 =
        Real.log (x + 1) - (θ + Real.log (μ + 1)) := by
    rw [Real.log_div hxpos.ne' hexp_ne, Real.log_exp, sub_zero]
  dsimp only [NNReal.coe_mk]
  rw [hlog]
  field_simp [hxpos.ne', hexp_ne, hrad]

/-- Jacobian cancellation in Bayes' rule: computing posterior responsibilities on log-shocks
`logShock x μ` using Gaussian components produces the exact same weights as computing posterior
responsibilities on raw demand `x` using log-normal emission densities `emissionDensity`. -/
theorem gmmResponsibility_eq_emission_posterior {K : ℕ} (π : Convexity.StdSimplex ℝ (Fin K))
    (θ σ : Fin K → ℝ) (hσ : ∀ k, 0 < σ k) {μ x : ℝ} (hμ : -1 < μ) (hx : -1 < x)
    (k : Fin K) :
    (gmmResponsibility K π θ σ hσ (logShock x μ)).weights k =
      (π.weights k * emissionDensity (θ k) (σ k) μ x) /
        ∑ j : Fin K, π.weights j * emissionDensity (θ j) (σ j) μ x := by
  have hxne : x + 1 ≠ 0 := by linarith
  have hnum :
      π.weights k * emissionDensity (θ k) (σ k) μ x =
        (π.weights k *
          ProbabilityTheory.gaussianPDFReal (θ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k)))
            (logShock x μ)) / (x + 1) := by
    rw [emissionDensity_eq_gaussianPDFReal_div hμ hx (hσ k), mul_div_assoc]
  have hden :
      (∑ j : Fin K, π.weights j * emissionDensity (θ j) (σ j) μ x) =
        gmmDensity K π θ σ (logShock x μ) / (x + 1) := by
    rw [gmmDensity_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [emissionDensity_eq_gaussianPDFReal_div hμ hx (hσ j), mul_div_assoc]
  rw [hnum, hden, div_div_div_cancel_right₀ hxne, gmmResponsibility_apply]

/-- Distributional derivation of `\label{eq:x_given_k}`: if log-shock `Y` has Gaussian law
`𝒩(θ, σ ^ 2)`, then `(μ + 1) * exp Y` has `TauCeti.Probability.logNormalMeasure` with log-mean
`θ + log (μ + 1)` and log-variance `σ ^ 2`. -/
theorem gaussianReal_map_exp_mul_eq_logNormalMeasure (θ σ : ℝ) {μ : ℝ} (hμ : -1 < μ) :
    (ProbabilityTheory.gaussianReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun y ↦ (μ + 1) * Real.exp y) =
      TauCeti.Probability.logNormalMeasure (θ + Real.log (μ + 1))
        (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  have hmul : (fun y ↦ (μ + 1) * Real.exp y) = (fun z ↦ (μ + 1) * z) ∘ Real.exp := rfl
  rw [hmul, ← MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop),
    ← TauCeti.Probability.logNormalMeasure_map_exp]
  exact TauCeti.Probability.logNormalMeasure_map_const_mul (by linarith) θ _

/-- The time-specific emission `emissionDensity θ σ μ` integrates to `1` over `(-1, ∞)` whenever
`0 < σ`. -/
theorem integral_Ioi_emissionDensity_eq_one (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x in Set.Ioi (-1 : ℝ), emissionDensity θ σ μ x = 1 := by
  let m : ℝ := θ + Real.log (μ + 1)
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by rw [← NNReal.coe_ne_zero]; exact (sq_pos_of_pos hσ).ne'
  have hwith : TauCeti.Probability.logNormalMeasure m v =
      MeasureTheory.volume.withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v x)) := by
    have h := TauCeti.Probability.logNormalMeasure_eq_withDensity m hv
    rwa [show TauCeti.Probability.logNormalPDF m v =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v x) from
      funext fun x ↦ TauCeti.Probability.logNormalPDF_eq_ofReal m v x] at h
  have hint_pdf : MeasureTheory.Integrable (TauCeti.Probability.logNormalPDFReal m v)
      MeasureTheory.volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hwith
      (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
      (MeasureTheory.ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m v))
  have hlin :
      ∫⁻ z, ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v z) = 1 := by
    have h1 : (TauCeti.Probability.logNormalMeasure m v) Set.univ = 1 :=
      MeasureTheory.measure_univ
    rwa [hwith, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.restrict_univ] at h1
  have hint_one : ∫ z, TauCeti.Probability.logNormalPDFReal m v z = 1 := by
    have hnn : 0 ≤ᵐ[MeasureTheory.volume] TauCeti.Probability.logNormalPDFReal m v :=
      MeasureTheory.ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m v)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pdf hnn,
      ← ENNReal.ofReal_one] at hlin
    exact (ENNReal.ofReal_eq_ofReal_iff
      (MeasureTheory.integral_nonneg (TauCeti.Probability.logNormalPDFReal_nonneg m v))
      zero_le_one).mp hlin
  have hcompl : ∀ x ∉ Set.Ioi (-1 : ℝ),
      TauCeti.Probability.logNormalPDFReal m v (x + 1) = 0 := fun x hx ↦
    TauCeti.Probability.logNormalPDFReal_of_nonpos (by linarith [not_lt.mp hx]) m v
  calc
    ∫ x in Set.Ioi (-1 : ℝ), emissionDensity θ σ μ x
        = ∫ x in Set.Ioi (-1 : ℝ), TauCeti.Probability.logNormalPDFReal m v (x + 1) := rfl
    _ = ∫ x, TauCeti.Probability.logNormalPDFReal m v (x + 1) :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
    _ = ∫ z, TauCeti.Probability.logNormalPDFReal m v z :=
      MeasureTheory.integral_add_right_eq_self (TauCeti.Probability.logNormalPDFReal m v) 1
    _ = 1 := hint_one

/-- The median (quantile at `1 / 2`) of
`TauCeti.Probability.logNormalMeasure m (NNReal.mk (σ ^ 2) _)` is `Real.exp m`. -/
theorem logNormalMeasure_median_eq (m σ : ℝ) :
    MeasureTheory.Measure.quantile
        (TauCeti.Probability.logNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (1 / 2) = Real.exp m := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [TauCeti.Probability.quantile_logNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) hhalf]
  norm_num [Real.erfInv_zero]

/-- Median scale formula: for `-1 < μ`, the median of the shifted emission law
`x_t + 1 | regime k, d, h` equals `Real.exp θ * (μ + 1)`. -/
theorem emissionMeasure_median_eq (θ σ : ℝ) {μ : ℝ} (hμ : -1 < μ) :
    MeasureTheory.Measure.quantile
      (TauCeti.Probability.logNormalMeasure (θ + Real.log (μ + 1))
        (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (1 / 2) = Real.exp θ * (μ + 1) := by
  rw [logNormalMeasure_median_eq, emissionScale_eq hμ]

/-- Large-baseline median scaling (`main.tex`, Section 4.1, line
455): as the calendar baseline `μ → ∞`, the ratio of the implied raw-demand median
`Real.exp θ * (μ + 1) - 1` to `μ` converges to `Real.exp θ`. -/
theorem tendsto_emissionMedian_div_baseline (θ : ℝ) :
    Filter.Tendsto (fun μ : ℝ ↦ (Real.exp θ * (μ + 1) - 1) / μ) Filter.atTop
      (nhds (Real.exp θ)) := by
  have heq : (fun μ : ℝ ↦ (Real.exp θ * (μ + 1) - 1) / μ) =ᶠ[Filter.atTop]
      fun μ : ℝ ↦ Real.exp θ + (Real.exp θ - 1) * μ⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hne : μ ≠ 0 := hμ.ne'
    field_simp [hne]
    ring
  rw [Filter.tendsto_congr' heq]
  simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (Real.exp θ - 1))

/-- Coefficient of variation: for any log-mean `m` and log-standard-deviation `σ`, the coefficient
of variation `√Var(Z) / E[Z]` of `Z ~ LogNormal(m, σ ^ 2)` equals `√(Real.exp (σ ^ 2) - 1)`, which
depends solely on `σ` and not on `m` or the calendar baseline. -/
theorem logNormalMeasure_coeffVar (m σ : ℝ) :
    Real.sqrt (ProbabilityTheory.variance id
      (TauCeti.Probability.logNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) /
        (∫ z, z ∂TauCeti.Probability.logNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
      Real.sqrt (Real.exp (σ ^ 2) - 1) := by
  rw [TauCeti.Probability.variance_id_logNormalMeasure,
    TauCeti.Probability.integral_id_logNormalMeasure]
  simp only [NNReal.coe_mk]
  have hexp_nonneg : 0 ≤ Real.exp (σ ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (sq_nonneg σ))
  have hexp_sq : Real.exp (2 * m + σ ^ 2) = (Real.exp (m + σ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp_sq, Real.sqrt_mul hexp_nonneg, Real.sqrt_sq (Real.exp_pos _).le]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

end LogNormalEmission

end Papers.arxiv_2607_06816
