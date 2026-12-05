module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Core Definitions for Calibration and Auto-Calibration Assessment

Core definitions and definitional API lemmas for calibration, auto-calibration, true conditional
mean, Studentized test statistics, dataset partitions, additive boosting iterates, exposure-weighted
calibration, and empirical auto-calibration from Selim Gatti, *Assessing model calibration with
boosting trees* (`arXiv:2606.08084v2`, 2026).

## Main declarations

* `Papers.arxiv_2606_08084.trueCondMean`: the true conditional mean `μ*(x) = 𝔼[Y | X = x]`.
* `Papers.arxiv_2606_08084.IsCalibrated`: calibration of `μhat` for `(Y, X)` under `P`.
* `Papers.arxiv_2606_08084.IsAutoCalibrated`: auto-calibration of `μhat` for `(Y, X)` under `P`.
* `Papers.arxiv_2606_08084.sampleMean`, `Papers.arxiv_2606_08084.besselSampleVar`,
  `Papers.arxiv_2606_08084.testStat`: sample mean, Bessel-corrected variance, and Studentized
  test statistic.
* `Papers.arxiv_2606_08084.DatasetSplit`, `Papers.arxiv_2606_08084.DatasetSplit.ofFinCounts`,
  `Papers.arxiv_2606_08084.exists_nontrivial_datasetSplit`,
  `Papers.arxiv_2606_08084.boostingIterate`: learning/boosting/test split, canonical
  count-based partition, nontriviality witness, and additive boosting sequence.
* `Papers.arxiv_2606_08084.IsExposureCalibrated`,
  `Papers.arxiv_2606_08084.IsExposureAutoCalibrated`,
  `Papers.arxiv_2606_08084.IsEmpiricallyAutoCalibrated`: exposure-weighted and empirical
  auto-calibration notions.

## Source correspondence

* Section 2.1 (`Manuscript.tex:205-213`): `trueCondMean`.
* Definition 2.1 (`\label{def calibration}`, `Manuscript.tex:221-227`): `IsCalibrated`.
* Definition 2.3 (`\label{def auto calibration}`, `Manuscript.tex:249-255`): `IsAutoCalibrated`.
* Section 3.1 (`Manuscript.tex:416-442`): `DatasetSplit`.
* Figure 1 (`\label{Rectangles sets}`, `Manuscript.tex:445-517`): `DatasetSplit.ofFinCounts`,
  `exists_nontrivial_datasetSplit`.
* Section 3.2 (`Manuscript.tex:521-527`): `boostingIterate`.
* Proposition 3.1 (`\label{prop theory cal}`, `Manuscript.tex:594-611`): `sampleMean`,
  `besselSampleVar`, `testStat`.
* Section 4.2 (`\label{calibration v}`, `Manuscript.tex:865-874`):
  `IsExposureCalibrated`, `IsExposureAutoCalibrated`.
* Section 3.3 & Section 4.3–4.4 (`Manuscript.tex:633-637, 974-975, 1041-1044`):
  `signTestWeight`, `IsEmpiricallyAutoCalibrated`.

## Formalization notes

None in this definitions module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2606_08084

/-! ### Conditional mean, calibration, and auto-calibration -/

section RegressionCalibration

variable {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]

/-- The true conditional mean `μ*(x) = 𝔼[Y | X = x]` represented via `ProbabilityTheory.condDistrib`
of `Y` given `X` under `P`. -/
noncomputable def trueCondMean (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧)
    (Y : Ω → ℝ) (x : 𝓧) : ℝ :=
  ∫ y, y ∂(condDistrib Y X P x)

/-- Function-level unfolding of `trueCondMean`. -/
theorem trueCondMean_def (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) :
    trueCondMean P X Y = fun x ↦ ∫ y, y ∂(condDistrib Y X P x) := by
  rfl

/-- Pointwise evaluation of `trueCondMean`. -/
@[simp, grind =]
theorem trueCondMean_apply (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ)
    (x : 𝓧) :
    trueCondMean P X Y x = ∫ y, y ∂(condDistrib Y X P x) := by
  rfl

/-- Measurability of `trueCondMean P X Y` on `(𝓧, m𝓧)`. -/
@[fun_prop]
theorem measurable_trueCondMean (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝓧) (Y : Ω → ℝ) :
    Measurable (trueCondMean P X Y) := by
  rw [trueCondMean_def]
  exact ((stronglyMeasurable_id (α := ℝ)).comp_measurable
    (measurable_snd (α := 𝓧) (β := ℝ))).integral_condDistrib.measurable

/-- A measurable regression function `μhat : 𝓧 → ℝ` is *calibrated* for `(Y, X)` under a finite
measure `P` when `X` is measurable, `Y` is `P`-integrable, and `μhat(X) = 𝔼[Y | X]`
`P`-almost surely. -/
def IsCalibrated (P : Measure Ω) (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
    (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | m𝓧.comap X]

/-- Definitional unfolding of `IsCalibrated`. -/
theorem isCalibrated_def (P : Measure Ω) (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) :
    IsCalibrated P X Y μhat =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
        (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | m𝓧.comap X]) := by
  rfl

/-- Simp normal form for `IsCalibrated`. -/
@[simp, grind =]
theorem isCalibrated_iff {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ} :
    IsCalibrated P X Y μhat ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
        (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | m𝓧.comap X] := by
  exact Iff.rfl

/-- A calibrated tuple `(Y, X)` has a finite ambient measure `P`. -/
theorem IsCalibrated.isFiniteMeasure {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsCalibrated P X Y μhat) : IsFiniteMeasure P := by
  exact (isCalibrated_iff.mp h).1

/-- A calibrated tuple `(Y, X)` has measurable covariates `X`. -/
theorem IsCalibrated.measurable_X {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsCalibrated P X Y μhat) : Measurable X := by
  exact (isCalibrated_iff.mp h).2.1

/-- A calibrated tuple `(Y, X)` has a `P`-integrable response `Y`. -/
theorem IsCalibrated.integrable_Y {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsCalibrated P X Y μhat) : Integrable Y P := by
  exact (isCalibrated_iff.mp h).2.2.1

/-- A calibrated regression function is measurable. -/
theorem IsCalibrated.measurable {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsCalibrated P X Y μhat) : Measurable μhat := by
  exact (isCalibrated_iff.mp h).2.2.2.1

/-- A calibrated regression function satisfies `μhat ∘ X =ᵐ[P] P[Y | m𝓧.comap X]`. -/
theorem IsCalibrated.ae_eq_condExp {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsCalibrated P X Y μhat) :
    (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | m𝓧.comap X] := by
  exact (isCalibrated_iff.mp h).2.2.2.2

/-- Calibration is preserved under `P`-almost everywhere equality of `μhat ∘ X`. -/
theorem isCalibrated_congr {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μ₁ μ₂ : 𝓧 → ℝ}
    (h₁ : IsCalibrated P X Y μ₁) (h₂ : Measurable μ₂)
    (hae : (fun ω ↦ μ₁ (X ω)) =ᵐ[P] fun ω ↦ μ₂ (X ω)) :
    IsCalibrated P X Y μ₂ := by
  exact isCalibrated_iff.mpr
    ⟨h₁.isFiniteMeasure, h₁.measurable_X, h₁.integrable_Y, h₂, hae.symm.trans h₁.ae_eq_condExp⟩

/-- A measurable regression function `μhat : 𝓧 → ℝ` is *auto-calibrated* for `(Y, X)` under a
finite measure `P` when `X` is measurable, `Y` is `P`-integrable, and `μhat(X) = 𝔼[Y | μhat(X)]`
`P`-almost surely. -/
def IsAutoCalibrated (P : Measure Ω) (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
    (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance]

/-- Definitional unfolding of `IsAutoCalibrated`. -/
theorem isAutoCalibrated_def (P : Measure Ω) (X : Ω → 𝓧) (Y : Ω → ℝ) (μhat : 𝓧 → ℝ) :
    IsAutoCalibrated P X Y μhat =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
        (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance]) := by
  rfl

/-- Simp normal form for `IsAutoCalibrated`. -/
@[simp, grind =]
theorem isAutoCalibrated_iff {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ} :
    IsAutoCalibrated P X Y μhat ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable Y P ∧ Measurable μhat ∧
        (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  exact Iff.rfl

/-- An auto-calibrated tuple `(Y, X)` has a finite ambient measure `P`. -/
theorem IsAutoCalibrated.isFiniteMeasure {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsAutoCalibrated P X Y μhat) : IsFiniteMeasure P := by
  exact (isAutoCalibrated_iff.mp h).1

/-- An auto-calibrated tuple `(Y, X)` has measurable covariates `X`. -/
theorem IsAutoCalibrated.measurable_X {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsAutoCalibrated P X Y μhat) : Measurable X := by
  exact (isAutoCalibrated_iff.mp h).2.1

/-- An auto-calibrated tuple `(Y, X)` has a `P`-integrable response `Y`. -/
theorem IsAutoCalibrated.integrable_Y {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsAutoCalibrated P X Y μhat) : Integrable Y P := by
  exact (isAutoCalibrated_iff.mp h).2.2.1

/-- An auto-calibrated regression function is measurable. -/
theorem IsAutoCalibrated.measurable {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsAutoCalibrated P X Y μhat) : Measurable μhat := by
  exact (isAutoCalibrated_iff.mp h).2.2.2.1

/-- An auto-calibrated regression function satisfies `μhat ∘ X =ᵐ[P] P[Y | comap (μhat ∘ X)]`. -/
theorem IsAutoCalibrated.ae_eq_condExp {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}
    (h : IsAutoCalibrated P X Y μhat) :
    (fun ω ↦ μhat (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  exact (isAutoCalibrated_iff.mp h).2.2.2.2

end RegressionCalibration

/-! ### Test statistics: sample mean, Bessel sample variance, and Studentized statistic -/

section SampleStatistics

/-- Sample mean `(1 / n) * ∑ i < n, Z i` of the first `n` observations (`0` at `n = 0`). -/
noncomputable def sampleMean (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, Z i) / (n : ℝ)

/-- Function-level unfolding of `sampleMean`. -/
theorem sampleMean_def (Z : ℕ → ℝ) :
    sampleMean Z = fun n ↦ (∑ i ∈ Finset.range n, Z i) / (n : ℝ) := by
  rfl

/-- Pointwise evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply (Z : ℕ → ℝ) (n : ℕ) :
    sampleMean Z n = (∑ i ∈ Finset.range n, Z i) / (n : ℝ) := by
  rfl

/-- `sampleMean Z 0 = 0` by totalization of division by zero. -/
theorem sampleMean_zero (Z : ℕ → ℝ) : sampleMean Z 0 = 0 := by
  simp

/-- Scaling `Z` by a constant scales `sampleMean`. -/
theorem sampleMean_const_mul (c : ℝ) (Z : ℕ → ℝ) (n : ℕ) :
    sampleMean (fun i ↦ c * Z i) n = c * sampleMean Z n := by
  simp only [sampleMean_apply, ← Finset.mul_sum, mul_div_assoc]

/-- Bessel-corrected sample variance `(1 / (n - 1)) * ∑ i < n, (Z i - sampleMean Z n)^2`,
totalized to `0` at `n = 0, 1`. -/
noncomputable def besselSampleVar (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2) / ((n - 1 : ℕ) : ℝ)

/-- Function-level unfolding of `besselSampleVar`. -/
theorem besselSampleVar_def (Z : ℕ → ℝ) :
    besselSampleVar Z =
      fun n ↦ (∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  rfl

/-- Pointwise evaluation of `besselSampleVar`. -/
@[simp, grind =]
theorem besselSampleVar_apply (Z : ℕ → ℝ) (n : ℕ) :
    besselSampleVar Z n =
      (∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  rfl

/-- `besselSampleVar Z n` is always nonnegative. -/
theorem besselSampleVar_nonneg (Z : ℕ → ℝ) (n : ℕ) : 0 ≤ besselSampleVar Z n := by
  rw [besselSampleVar_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `besselSampleVar Z n = 0` when `n ≤ 1`. -/
theorem besselSampleVar_of_le_one (Z : ℕ → ℝ) {n : ℕ} (hn : n ≤ 1) :
    besselSampleVar Z n = 0 := by
  have hsub : n - 1 = 0 := Nat.sub_eq_zero_of_le hn
  simp [besselSampleVar_apply, hsub]

/-- Scaling `Z` by `c` scales `besselSampleVar` by `c^2`. -/
theorem besselSampleVar_const_mul (c : ℝ) (Z : ℕ → ℝ) (n : ℕ) :
    besselSampleVar (fun i ↦ c * Z i) n = c ^ 2 * besselSampleVar Z n := by
  simp only [besselSampleVar_apply, sampleMean_const_mul]
  have hsum : ∑ i ∈ Finset.range n, (c * Z i - c * sampleMean Z n) ^ 2 =
      c ^ 2 * ∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, mul_div_assoc]

/-- Alternative expansion of the sum of squared deviations for `1 ≤ n`:
`∑ i < n, (Z i - bar Z)^2 = (∑ i < n, (Z i)^2) - n * (bar Z)^2`. -/
theorem sum_sq_sub_sampleMean (Z : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2 =
      (∑ i ∈ Finset.range n, Z i ^ 2) - (n : ℝ) * sampleMean Z n ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range n, Z i = (n : ℝ) * sampleMean Z n := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn0]
  have hexp : ∑ i ∈ Finset.range n, (Z i - sampleMean Z n) ^ 2 =
      (∑ i ∈ Finset.range n, Z i ^ 2) - 2 * sampleMean Z n * (∑ i ∈ Finset.range n, Z i) +
        (n : ℝ) * sampleMean Z n ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hexp, hsum]
  ring

/-- The Studentized calibration/auto-calibration test statistic `T_n = bar Z / √(S_Z^2 / n)`. -/
noncomputable def testStat (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  sampleMean Z n / √(besselSampleVar Z n / (n : ℝ))

/-- Function-level unfolding of `testStat`. -/
theorem testStat_def (Z : ℕ → ℝ) :
    testStat Z = fun n ↦ sampleMean Z n / √(besselSampleVar Z n / (n : ℝ)) := by
  rfl

/-- Pointwise evaluation of `testStat`. -/
@[simp, grind =]
theorem testStat_apply (Z : ℕ → ℝ) (n : ℕ) :
    testStat Z n = sampleMean Z n / √(besselSampleVar Z n / (n : ℝ)) := by
  rfl

/-- For `1 ≤ n`, `testStat Z n = (√n * sampleMean Z n) / √(besselSampleVar Z n)`, matching the
Studentized numerator/denominator splitting in asymptotic normality proofs. -/
theorem testStat_eq_sqrt_mul_div {Z : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    testStat Z n = (√(n : ℝ) * sampleMean Z n) / √(besselSampleVar Z n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [testStat_apply, Real.sqrt_div (besselSampleVar_nonneg Z n)]
  rw [div_div_eq_mul_div, mul_comm (sampleMean Z n) (√(n : ℝ))]

/-- On the positive sample-mean formula, `√n * sampleMean Z n = (√n)⁻¹ * ∑ i < n, Z i` for
`1 ≤ n`, matching Mathlib's CLT normalization. -/
theorem sqrt_mul_sampleMean_eq {Z : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    √(n : ℝ) * sampleMean Z n = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [sampleMean_apply, mul_div_assoc', mul_comm (√(n : ℝ))]
  calc
    (∑ i ∈ Finset.range n, Z i) * √(n : ℝ) / (n : ℝ)
        = (∑ i ∈ Finset.range n, Z i) * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
    _ = (∑ i ∈ Finset.range n, Z i) / √(n : ℝ) := by
          rw [mul_div_mul_right _ _ hsq]
    _ = (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Z i := by
          rw [inv_mul_eq_div]

end SampleStatistics

/-! ### Dataset partition, boosting trees, and exposure-weighted calibration -/

section PartitionBoostingAndExposure

/-- Three-way finite index partition `D = L ⊔ B ⊔ T` into learning, boosting, and test sets
(`Section 3.1`, Figure 1). -/
@[ext]
structure DatasetSplit (ι : Type*) where
  /-- Indices in the learning set `L`. -/
  learning : Finset ι
  /-- Indices in the boosting set `B`. -/
  boosting : Finset ι
  /-- Indices in the test set `T`. -/
  test : Finset ι
  /-- Learning and boosting sets are disjoint. -/
  disjoint_LB : Disjoint learning boosting
  /-- Learning and test sets are disjoint. -/
  disjoint_LT : Disjoint learning test
  /-- Boosting and test sets are disjoint. -/
  disjoint_BT : Disjoint boosting test

/-- Total index set `D = L ⊔ B ⊔ T` of a `DatasetSplit`. -/
def DatasetSplit.total {ι : Type*} [DecidableEq ι] (S : DatasetSplit ι) : Finset ι :=
  S.learning ∪ S.boosting ∪ S.test

/-- Definitional unfolding of `DatasetSplit.total`. -/
theorem DatasetSplit.total_def {ι : Type*} [DecidableEq ι] (S : DatasetSplit ι) :
    S.total = S.learning ∪ S.boosting ∪ S.test := by
  rfl

/-- Cardinality additivity `#D = #L + #B + #T` for a disjoint dataset partition. -/
theorem DatasetSplit.card_total {ι : Type*} [DecidableEq ι] (S : DatasetSplit ι) :
    S.total.card = S.learning.card + S.boosting.card + S.test.card := by
  rw [DatasetSplit.total_def]
  have h12 : Disjoint (S.learning ∪ S.boosting) S.test :=
    Finset.disjoint_union_left.mpr ⟨S.disjoint_LT, S.disjoint_BT⟩
  rw [Finset.card_union_of_disjoint h12, Finset.card_union_of_disjoint S.disjoint_LB]

/-- Canonical three-way partition of `Fin (nL + nB + nT)` into contiguous learning (`i < nL`),
boosting (`nL ≤ i < nL + nB`), and test (`nL + nB ≤ i`) blocks (`Figure 1`). -/
def DatasetSplit.ofFinCounts (nL nB nT : ℕ) : DatasetSplit (Fin (nL + nB + nT)) where
  learning := (Finset.univ : Finset (Fin nL)).image (fun i ↦ Fin.castAdd nT (Fin.castAdd nB i))
  boosting := (Finset.univ : Finset (Fin nB)).image (fun i ↦ Fin.castAdd nT (Fin.natAdd nL i))
  test := (Finset.univ : Finset (Fin nT)).image (Fin.natAdd (nL + nB))
  disjoint_LB := by
    rw [Finset.disjoint_left]
    rintro x hxL hxB
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  disjoint_LT := by
    rw [Finset.disjoint_left]
    rintro x hxL hxT
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  disjoint_BT := by
    rw [Finset.disjoint_left]
    rintro x hxB hxT
    rcases Finset.mem_image.mp hxB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega

/-- Membership characterization for the learning block of `DatasetSplit.ofFinCounts`. -/
@[simp]
theorem DatasetSplit.mem_ofFinCounts_learning (nL nB nT : ℕ) (i : Fin (nL + nB + nT)) :
    i ∈ (DatasetSplit.ofFinCounts nL nB nT).learning ↔ i.val < nL := by
  change i ∈ (Finset.univ : Finset (Fin nL)).image
    (fun k ↦ Fin.castAdd nT (Fin.castAdd nB k)) ↔ i.val < nL
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    simp
  · intro hi
    refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
    ext
    simp

/-- Membership characterization for the boosting block of `DatasetSplit.ofFinCounts`. -/
@[simp]
theorem DatasetSplit.mem_ofFinCounts_boosting (nL nB nT : ℕ) (i : Fin (nL + nB + nT)) :
    i ∈ (DatasetSplit.ofFinCounts nL nB nT).boosting ↔ nL ≤ i.val ∧ i.val < nL + nB := by
  change i ∈ (Finset.univ : Finset (Fin nB)).image
    (fun k ↦ Fin.castAdd nT (Fin.natAdd nL k)) ↔ nL ≤ i.val ∧ i.val < nL + nB
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rintro ⟨hi1, hi2⟩
    refine ⟨⟨i.val - nL, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    omega

/-- Membership characterization for the test block of `DatasetSplit.ofFinCounts`. -/
@[simp]
theorem DatasetSplit.mem_ofFinCounts_test (nL nB nT : ℕ) (i : Fin (nL + nB + nT)) :
    i ∈ (DatasetSplit.ofFinCounts nL nB nT).test ↔ nL + nB ≤ i.val := by
  change i ∈ (Finset.univ : Finset (Fin nT)).image (Fin.natAdd (nL + nB)) ↔ nL + nB ≤ i.val
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    simp only [Fin.val_natAdd]
    omega
  · intro hi
    have hlt := i.isLt
    refine ⟨⟨i.val - (nL + nB), by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    simp only [Fin.val_natAdd]
    omega

/-- The learning block of `DatasetSplit.ofFinCounts nL nB nT` has cardinality `nL`. -/
@[simp]
theorem DatasetSplit.ofFinCounts_learning_card (nL nB nT : ℕ) :
    (DatasetSplit.ofFinCounts nL nB nT).learning.card = nL := by
  change ((Finset.univ : Finset (Fin nL)).image
    (Fin.castAdd nT ∘ Fin.castAdd nB)).card = nL
  rw [Finset.card_image_of_injective _
    ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)), Finset.card_fin]

/-- The boosting block of `DatasetSplit.ofFinCounts nL nB nT` has cardinality `nB`. -/
@[simp]
theorem DatasetSplit.ofFinCounts_boosting_card (nL nB nT : ℕ) :
    (DatasetSplit.ofFinCounts nL nB nT).boosting.card = nB := by
  change ((Finset.univ : Finset (Fin nB)).image
    (Fin.castAdd nT ∘ Fin.natAdd nL)).card = nB
  rw [Finset.card_image_of_injective _
    ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)), Finset.card_fin]

/-- The test block of `DatasetSplit.ofFinCounts nL nB nT` has cardinality `nT`. -/
@[simp]
theorem DatasetSplit.ofFinCounts_test_card (nL nB nT : ℕ) :
    (DatasetSplit.ofFinCounts nL nB nT).test.card = nT := by
  change ((Finset.univ : Finset (Fin nT)).image (Fin.natAdd (nL + nB))).card = nT
  rw [Finset.card_image_of_injective _ (Fin.natAdd_injective _ _), Finset.card_fin]

/-- The three blocks of `DatasetSplit.ofFinCounts nL nB nT` cover `Finset.univ`. -/
@[simp]
theorem DatasetSplit.ofFinCounts_total (nL nB nT : ℕ) :
    (DatasetSplit.ofFinCounts nL nB nT).total = Finset.univ := by
  rw [DatasetSplit.total_def]
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rw [DatasetSplit.mem_ofFinCounts_learning, DatasetSplit.mem_ofFinCounts_boosting,
    DatasetSplit.mem_ofFinCounts_test]
  omega

/-- Non-vacuity witness for `DatasetSplit`: a concrete three-element partition with nonempty
learning, boosting, and test blocks covering `Fin 3`. -/
theorem exists_nontrivial_datasetSplit :
    ∃ S : DatasetSplit (Fin 3),
      S.learning.Nonempty ∧ S.boosting.Nonempty ∧ S.test.Nonempty ∧
        S.total = Finset.univ ∧ S.total.card = 3 := by
  refine ⟨DatasetSplit.ofFinCounts 1 1 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_pos, DatasetSplit.ofFinCounts_learning_card]
    decide
  · rw [← Finset.card_pos, DatasetSplit.ofFinCounts_boosting_card]
    decide
  · rw [← Finset.card_pos, DatasetSplit.ofFinCounts_test_card]
    decide
  · exact DatasetSplit.ofFinCounts_total 1 1 1
  · rw [DatasetSplit.card_total, DatasetSplit.ofFinCounts_learning_card,
      DatasetSplit.ofFinCounts_boosting_card, DatasetSplit.ofFinCounts_test_card]

/-- Additive gradient boosting sequence `μ_boost (m) = μ_boost (m - 1) + β m * t m` starting
from initial estimator `μ₀` with learning rates `β` and weak learners `t` (`Section 3.2`). -/
def boostingIterate {𝓧 : Type*} (μ₀ : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) :
    ℕ → 𝓧 → ℝ
  | 0, x => μ₀ x
  | m + 1, x => boostingIterate μ₀ β t m x + β (m + 1) * t (m + 1) x

/-- Base step of `boostingIterate`. -/
@[simp, grind =]
theorem boostingIterate_zero {𝓧 : Type*} (μ₀ : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ) (x : 𝓧) :
    boostingIterate μ₀ β t 0 x = μ₀ x := by
  rfl

/-- Inductive step of `boostingIterate`. -/
@[simp, grind =]
theorem boostingIterate_succ {𝓧 : Type*} (μ₀ : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ)
    (m : ℕ) (x : 𝓧) :
    boostingIterate μ₀ β t (m + 1) x =
      boostingIterate μ₀ β t m x + β (m + 1) * t (m + 1) x := by
  rfl

/-- Closed-form finite-sum expansion of `boostingIterate`. -/
theorem boostingIterate_eq_sum {𝓧 : Type*} (μ₀ : 𝓧 → ℝ) (β : ℕ → ℝ) (t : ℕ → 𝓧 → ℝ)
    (M : ℕ) (x : 𝓧) :
    boostingIterate μ₀ β t M x =
      μ₀ x + ∑ m ∈ Finset.range M, β (m + 1) * t (m + 1) x := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [boostingIterate_succ, ih, Finset.sum_range_succ]
    ring

/-- The `{ -1, c, 1 }` sign test weight comparing a benchmark model `μboost` against `μhat` with
tie value `c` (`Section 4.3` uses `c = 0.01`). -/
noncomputable def signTestWeight {𝓧 : Type*} (c : ℝ) (μboost μhat : 𝓧 → ℝ) (x : 𝓧) : ℝ :=
  if μhat x < μboost x then 1 else if μboost x = μhat x then c else -1

/-- Function-level unfolding of `signTestWeight`. -/
theorem signTestWeight_def {𝓧 : Type*} (c : ℝ) (μboost μhat : 𝓧 → ℝ) :
    signTestWeight c μboost μhat =
      fun x ↦ if μhat x < μboost x then 1 else if μboost x = μhat x then c else -1 := by
  rfl

/-- Pointwise evaluation of `signTestWeight`. -/
@[simp, grind =]
theorem signTestWeight_apply {𝓧 : Type*} (c : ℝ) (μboost μhat : 𝓧 → ℝ) (x : 𝓧) :
    signTestWeight c μboost μhat x =
      if μhat x < μboost x then 1 else if μboost x = μhat x then c else -1 := by
  rfl

/-- Measurability of `signTestWeight c μboost μhat` when `μboost` and `μhat` are measurable. -/
@[fun_prop]
theorem measurable_signTestWeight {𝓧 : Type*} [MeasurableSpace 𝓧] (c : ℝ)
    {μboost μhat : 𝓧 → ℝ} (hb : Measurable μboost) (hh : Measurable μhat) :
    Measurable (signTestWeight c μboost μhat) := by
  classical
  simp only [signTestWeight_def]
  refine Measurable.ite (measurableSet_lt hh hb) measurable_const ?_
  have heq : {x | μboost x = μhat x} = (fun x ↦ μboost x - μhat x) ⁻¹' {0} := by
    ext x; simp [sub_eq_zero]
  exact Measurable.ite (heq ▸ (hb.sub hh) (measurableSet_singleton 0))
    measurable_const measurable_const

variable {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]

/-- Exposure-weighted calibration of `μhat` for `(Y, X, v)` under a finite measure `P`: `X` is
measurable, `v * Y` and `v * μhat(X)` are `P`-integrable, and
`𝔼[v * μhat(X) | X] = 𝔼[v * Y | X]` `P`-almost surely (`Section 4.2`). -/
def IsExposureCalibrated (P : Measure Ω) (X : Ω → 𝓧) (Y v : Ω → ℝ) (μhat : 𝓧 → ℝ) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
    Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
    P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] =ᵐ[P] P[fun ω ↦ v ω * Y ω | m𝓧.comap X]

/-- Definitional unfolding of `IsExposureCalibrated`. -/
theorem isExposureCalibrated_def (P : Measure Ω) (X : Ω → 𝓧) (Y v : Ω → ℝ) (μhat : 𝓧 → ℝ) :
    IsExposureCalibrated P X Y v μhat =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
        Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
        P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] =ᵐ[P]
          P[fun ω ↦ v ω * Y ω | m𝓧.comap X]) := by
  rfl

/-- Simp normal form for `IsExposureCalibrated`. -/
@[simp, grind =]
theorem isExposureCalibrated_iff {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ} {μhat : 𝓧 → ℝ} :
    IsExposureCalibrated P X Y v μhat ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
        Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
        P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] =ᵐ[P]
          P[fun ω ↦ v ω * Y ω | m𝓧.comap X] := by
  exact Iff.rfl

/-- An exposure-calibrated tuple `(Y, X, v)` has a finite ambient measure `P`. -/
theorem IsExposureCalibrated.isFiniteMeasure {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) : IsFiniteMeasure P := by
  exact (isExposureCalibrated_iff.mp h).1

/-- An exposure-calibrated tuple `(Y, X, v)` has measurable covariates `X`. -/
theorem IsExposureCalibrated.measurable_X {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) : Measurable X := by
  exact (isExposureCalibrated_iff.mp h).2.1

/-- An exposure-calibrated tuple `(Y, X, v)` has `P`-integrable `v * Y`. -/
theorem IsExposureCalibrated.integrable_mul_Y {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) :
    Integrable (fun ω ↦ v ω * Y ω) P := by
  exact (isExposureCalibrated_iff.mp h).2.2.1

/-- An exposure-calibrated tuple `(Y, X, v)` has `P`-integrable `v * (μhat ∘ X)`. -/
theorem IsExposureCalibrated.integrable_mul_comp {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) :
    Integrable (fun ω ↦ v ω * μhat (X ω)) P := by
  exact (isExposureCalibrated_iff.mp h).2.2.2.1

/-- An exposure-calibrated regression function is measurable. -/
theorem IsExposureCalibrated.measurable {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) : Measurable μhat := by
  exact (isExposureCalibrated_iff.mp h).2.2.2.2.1

/-- An exposure-calibrated regression function satisfies
`P[v * (μhat ∘ X) | comap X] =ᵐ[P] P[v * Y | comap X]`. -/
theorem IsExposureCalibrated.ae_eq_condExp {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureCalibrated P X Y v μhat) :
    P[fun ω ↦ v ω * μhat (X ω) | m𝓧.comap X] =ᵐ[P] P[fun ω ↦ v ω * Y ω | m𝓧.comap X] := by
  exact (isExposureCalibrated_iff.mp h).2.2.2.2.2

/-- Exposure-weighted auto-calibration of `μhat` for `(Y, X, v)` under a finite measure `P`:
`X` is measurable, `v * Y` and `v * μhat(X)` are `P`-integrable, and
`𝔼[v * μhat(X) | μhat(X)] = 𝔼[v * Y | μhat(X)]` `P`-almost surely (`Section 4.2`). -/
def IsExposureAutoCalibrated (P : Measure Ω) (X : Ω → 𝓧) (Y v : Ω → ℝ)
    (μhat : 𝓧 → ℝ) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
    Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
    P[fun ω ↦ v ω * μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
      P[fun ω ↦ v ω * Y ω | MeasurableSpace.comap (μhat ∘ X) inferInstance]

/-- Definitional unfolding of `IsExposureAutoCalibrated`. -/
theorem isExposureAutoCalibrated_def (P : Measure Ω) (X : Ω → 𝓧) (Y v : Ω → ℝ)
    (μhat : 𝓧 → ℝ) :
    IsExposureAutoCalibrated P X Y v μhat =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
        Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
        P[fun ω ↦ v ω * μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
          P[fun ω ↦ v ω * Y ω | MeasurableSpace.comap (μhat ∘ X) inferInstance]) := by
  rfl

/-- Simp normal form for `IsExposureAutoCalibrated`. -/
@[simp, grind =]
theorem isExposureAutoCalibrated_iff {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} :
    IsExposureAutoCalibrated P X Y v μhat ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable (fun ω ↦ v ω * Y ω) P ∧
        Integrable (fun ω ↦ v ω * μhat (X ω)) P ∧ Measurable μhat ∧
        P[fun ω ↦ v ω * μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
          P[fun ω ↦ v ω * Y ω | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  exact Iff.rfl

/-- An exposure-auto-calibrated tuple `(Y, X, v)` has a finite ambient measure `P`. -/
theorem IsExposureAutoCalibrated.isFiniteMeasure {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) : IsFiniteMeasure P := by
  exact (isExposureAutoCalibrated_iff.mp h).1

/-- An exposure-auto-calibrated tuple `(Y, X, v)` has measurable covariates `X`. -/
theorem IsExposureAutoCalibrated.measurable_X {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) : Measurable X := by
  exact (isExposureAutoCalibrated_iff.mp h).2.1

/-- An exposure-auto-calibrated tuple `(Y, X, v)` has `P`-integrable `v * Y`. -/
theorem IsExposureAutoCalibrated.integrable_mul_Y {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) :
    Integrable (fun ω ↦ v ω * Y ω) P := by
  exact (isExposureAutoCalibrated_iff.mp h).2.2.1

/-- An exposure-auto-calibrated tuple `(Y, X, v)` has `P`-integrable `v * (μhat ∘ X)`. -/
theorem IsExposureAutoCalibrated.integrable_mul_comp {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) :
    Integrable (fun ω ↦ v ω * μhat (X ω)) P := by
  exact (isExposureAutoCalibrated_iff.mp h).2.2.2.1

/-- An exposure-auto-calibrated regression function is measurable. -/
theorem IsExposureAutoCalibrated.measurable {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) : Measurable μhat := by
  exact (isExposureAutoCalibrated_iff.mp h).2.2.2.2.1

/-- An exposure-auto-calibrated regression function satisfies
`P[v * (μhat ∘ X) | comap (μhat ∘ X)] =ᵐ[P] P[v * Y | comap (μhat ∘ X)]`. -/
theorem IsExposureAutoCalibrated.ae_eq_condExp {P : Measure Ω} {X : Ω → 𝓧} {Y v : Ω → ℝ}
    {μhat : 𝓧 → ℝ} (h : IsExposureAutoCalibrated P X Y v μhat) :
    P[fun ω ↦ v ω * μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
      P[fun ω ↦ v ω * Y ω | MeasurableSpace.comap (μhat ∘ X) inferInstance] := by
  exact (isExposureAutoCalibrated_iff.mp h).2.2.2.2.2

/-- Empirical exposure-weighted auto-calibration of predictor values `f : ι → ℝ` with respect to
responses `y` and exposures `v` on finite index set `S`: for every price/mean level `ξ`, the
exposure-weighted sum of responses equals the exposure-weighted sum of predictions (`Section 4.3`).
-/
def IsEmpiricallyAutoCalibrated {ι : Type*} (y v f : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ ξ : ℝ,
    ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * y i =
      ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * f i

/-- Definitional unfolding of `IsEmpiricallyAutoCalibrated`. -/
theorem isEmpiricallyAutoCalibrated_def {ι : Type*} (y v f : ι → ℝ) (S : Finset ι) :
    IsEmpiricallyAutoCalibrated y v f S =
      (∀ ξ : ℝ,
        ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * y i =
          ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * f i) := by
  rfl

/-- Simp normal form for `IsEmpiricallyAutoCalibrated`. -/
@[simp, grind =]
theorem isEmpiricallyAutoCalibrated_iff {ι : Type*} {y v f : ι → ℝ} {S : Finset ι} :
    IsEmpiricallyAutoCalibrated y v f S ↔
      ∀ ξ : ℝ,
        ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * y i =
          ∑ i ∈ (@Finset.filter ι (fun i ↦ f i = ξ) (Classical.decPred _) S), v i * f i := by
  exact Iff.rfl

end PartitionBoostingAndExposure

end Papers.arxiv_2606_08084
