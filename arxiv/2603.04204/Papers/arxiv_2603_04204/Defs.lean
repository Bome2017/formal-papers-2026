module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Razafindralambo, Rémy Sun, Frédéric
   Precioso, Damien Garreau, Pierre-Alexandre Mattei, "Beyond Mixtures and Products for Ensemble
   Aggregation: A Likelihood Perspective on Generalized Means", arXiv:2603.04204 (v1),
   https://arxiv.org/abs/2603.04204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeanInequalities.PowerMean.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Generalized Power Mean Aggregation of Probability Densities: Definitions

This module defines probability densities with respect to a reference measure `μ`, the canonical
linear (`r = 1`) and multiplicative / Product-of-Experts (`r = 0`) pooling rules, recalls for the
singular limits (`r → 0, ±∞`) and Hardy–Littlewood–Pólya power mean inequality, and the normalized
generalized power mean `normDensityPowerMean μ r hk p` of order `r : EReal` (`r ∈ [-∞, +∞]`) for
`k ≥ 1` densities.

## Main declarations

- `IsProbDensity`, `IsPosProbDensity`: probability density and strictly positive probability
  density predicates on `(X, μ)`.
- `linearPool`, `multiplicativePool`: canonical mixture and Product-of-Experts (PoE) rules for
  two densities, together with density closure for `linearPool`.
- `tendsto_powerMean_zero`, `tendsto_powerMean_top`, `tendsto_powerMean_bot`,
  `powerMean_le_powerMean`, `powerMean_eq_iff`, `am_ge_gm_ge_hm`: singular limit recalls
  (`r → 0, ±∞`), power mean inequality and equality characterization (Lemma 2.1), and the
  two-variable HM–GM–AM chain.
- `densityPowerMean`, `densityPowerMeanNorm`, `normDensityPowerMean`: unnormalized power mean
  `M_{k,r}`, normalizing constant `Z_{k,r}`, and normalized aggregated density `p̊_{k,r}`,
  with evaluation, measurability, positivity, and log-domain `logsumexp` identities.

## Source correspondence

From `uai2026-template.tex` (`arXiv:2603.04204v1`):

- Section 2: `IsProbDensity`, `IsPosProbDensity`.
- Section 2.1 (`\label{section: canonical examples}`, eqs. (1), (3)): `linearPool`,
  `isProbDensity_linearPool`, `isPosProbDensity_linearPool`, `multiplicativePool`.
- Section 2.2 (`\label{section: generalized power mean}`, eqs. (5)–(6)):
  `tendsto_powerMean_zero`, `tendsto_powerMean_top`, `tendsto_powerMean_bot`.
- Section 2.2, Lemma 2.1 (`\label{lemma: p-mean inequality}`, eq. (7)):
  `powerMean_le_powerMean`, `powerMean_eq_iff`, `am_ge_gm_ge_hm`.
- Section 2.2, Definition 2.1 (`\label{definition: generalized power mean of densities}`,
  eqs. (8)–(10)): `densityPowerMean`, `densityPowerMeanNorm`, `normDensityPowerMean`.
- Appendix A.3 (eqs. (28)–(30)): `log_densityPowerMean_coe_eq_logsumexp`,
  `log_densityPowerMean_zero`, `normDensityPowerMean_eq_exp_sub_log`,
  `log_normDensityPowerMean_eq_sub_log`.
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped Topology ENNReal

namespace Papers.arxiv_2603_04204

section Densities

variable {X : Type*} [MeasurableSpace X]

/-- A real-valued function `p : X → ℝ` is a probability density with respect to `μ` if it is
measurable, pointwise nonnegative, and integrates to `1` against `μ`. -/
@[expose]
def IsProbDensity (μ : Measure X) (p : X → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1

/-- Unfolding lemma for `IsProbDensity`. -/
theorem isProbDensity_iff {μ : Measure X} {p : X → ℝ} :
    IsProbDensity μ p ↔ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1 :=
  Iff.rfl

/-- A probability density `p` with respect to `μ` is positive if `0 < p x` for every `x : X`. -/
@[expose]
def IsPosProbDensity (μ : Measure X) (p : X → ℝ) : Prop :=
  IsProbDensity μ p ∧ ∀ x, 0 < p x

/-- Unfolding lemma for `IsPosProbDensity`. -/
theorem isPosProbDensity_iff {μ : Measure X} {p : X → ℝ} :
    IsPosProbDensity μ p ↔ IsProbDensity μ p ∧ ∀ x, 0 < p x :=
  Iff.rfl

/-- Every positive probability density is a probability density. -/
theorem IsPosProbDensity.isProbDensity {μ : Measure X} {p : X → ℝ} (hp : IsPosProbDensity μ p) :
    IsProbDensity μ p :=
  hp.1

/-- Measurability of a probability density. -/
theorem IsProbDensity.measurable {μ : Measure X} {p : X → ℝ} (hp : IsProbDensity μ p) :
    Measurable p :=
  hp.1

/-- Pointwise nonnegativity of a probability density. -/
theorem IsProbDensity.nonneg {μ : Measure X} {p : X → ℝ} (hp : IsProbDensity μ p) (x : X) :
    0 ≤ p x :=
  hp.2.1 x

/-- Unit integral of a probability density. -/
theorem IsProbDensity.integral_eq_one {μ : Measure X} {p : X → ℝ} (hp : IsProbDensity μ p) :
    ∫ x, p x ∂μ = 1 :=
  hp.2.2

/-- Integrability of a probability density, deduced from `∫ x, p x ∂μ = 1 ≠ 0`. -/
theorem IsProbDensity.integrable {μ : Measure X} {p : X → ℝ} (hp : IsProbDensity μ p) :
    Integrable p μ :=
  integrable_of_integral_eq_one hp.integral_eq_one

/-- Pointwise strict positivity of a positive probability density. -/
theorem IsPosProbDensity.pos {μ : Measure X} {p : X → ℝ} (hp : IsPosProbDensity μ p) (x : X) :
    0 < p x :=
  hp.2 x

/-- The reference measure admits a probability density only when `μ ≠ 0`. -/
theorem IsProbDensity.measure_ne_zero {μ : Measure X} {p : X → ℝ} (hp : IsProbDensity μ p) :
    μ ≠ 0 := by
  intro h0
  have h := hp.integral_eq_one
  simp [h0] at h

end Densities

section LinearPoolPointwise

variable {X : Type*}

/-- Linear pooling (mixture aggregation) of two densities `p₁, p₂` (Section 2.1, eq. (1)). -/
noncomputable def linearPool (p₁ p₂ : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * (p₁ x + p₂ x)

/-- Evaluation lemma for `linearPool`. -/
@[simp]
theorem linearPool_apply (p₁ p₂ : X → ℝ) (x : X) :
    linearPool p₁ p₂ x = (1 / 2 : ℝ) * (p₁ x + p₂ x) := by
  unfold linearPool; rfl

/-- Unapplied unfolding lemma for `linearPool`. -/
theorem linearPool_def (p₁ p₂ : X → ℝ) :
    linearPool p₁ p₂ = fun x ↦ (1 / 2 : ℝ) * (p₁ x + p₂ x) := by
  unfold linearPool; rfl

end LinearPoolPointwise

section CanonicalPoolingMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The linear pool of two probability densities is a probability density. -/
theorem isProbDensity_linearPool {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsProbDensity μ p₁) (hp₂ : IsProbDensity μ p₂) :
    IsProbDensity μ (linearPool p₁ p₂) := by
  refine ⟨(hp₁.measurable.add hp₂.measurable).const_mul _, fun x ↦ ?_, ?_⟩
  · simp only [linearPool_apply]
    have h1 := hp₁.nonneg x
    have h2 := hp₂.nonneg x
    linarith
  · simp_rw [linearPool_apply]
    rw [integral_const_mul, integral_add hp₁.integrable hp₂.integrable,
      hp₁.integral_eq_one, hp₂.integral_eq_one]
    norm_num

/-- The linear pool of two positive probability densities is a positive probability density. -/
theorem isPosProbDensity_linearPool {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) :
    IsPosProbDensity μ (linearPool p₁ p₂) := by
  refine ⟨isProbDensity_linearPool hp₁.isProbDensity hp₂.isProbDensity, fun x ↦ ?_⟩
  simp only [linearPool_apply]
  have h1 := hp₁.pos x
  have h2 := hp₂.pos x
  linarith

/-- Multiplicative pooling (Product-of-Experts / logarithmic pooling) of two densities `p₁, p₂`
with respect to `μ` (Section 2.1, eq. (3)). -/
noncomputable def multiplicativePool (μ : Measure X) (p₁ p₂ : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (p₁ x * p₂ x) / ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ

/-- Evaluation lemma for `multiplicativePool`. -/
@[simp]
theorem multiplicativePool_apply (μ : Measure X) (p₁ p₂ : X → ℝ) (x : X) :
    multiplicativePool μ p₁ p₂ x =
      Real.sqrt (p₁ x * p₂ x) / ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ := by
  unfold multiplicativePool; rfl

/-- Unapplied unfolding lemma for `multiplicativePool`. -/
theorem multiplicativePool_def (μ : Measure X) (p₁ p₂ : X → ℝ) :
    multiplicativePool μ p₁ p₂ =
      fun x ↦ Real.sqrt (p₁ x * p₂ x) / ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ := by
  unfold multiplicativePool; rfl

end CanonicalPoolingMeasure

section PowerMeanRecalls

/-- Limit of the generalized power mean as `r → 0` recovers the geometric mean
(Section 2.2, eq. (6)). -/
theorem tendsto_powerMean_zero {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ Real.powerMean (p : EReal) hk a) (𝓝 0)
      (𝓝 (Real.powerMean 0 hk a)) :=
  Real.tendsto_powerMean_zero hk ha

/-- Limit of the generalized power mean as `r → +∞` recovers the maximum value
(Section 2.2). -/
theorem tendsto_powerMean_top {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ Real.powerMean (p : EReal) hk a) atTop
      (𝓝 (Real.powerMean ⊤ hk a)) :=
  Real.tendsto_powerMean_top hk ha

/-- Limit of the generalized power mean as `r → -∞` recovers the minimum value
(Section 2.2). -/
theorem tendsto_powerMean_bot {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun p : ℝ ↦ Real.powerMean (p : EReal) hk a) atBot
      (𝓝 (Real.powerMean ⊥ hk a)) :=
  Real.tendsto_powerMean_bot hk ha

/-- **Power mean inequality** (Section 2.2, Lemma 2.1,
eq. (7)): for positive values `a₁, ..., a_k` and `r ≤ s` in `EReal`, `M_r(a) ≤ M_s(a)`. -/
theorem powerMean_le_powerMean {r s : EReal} (hrs : r ≤ s) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    Real.powerMean r hk a ≤ Real.powerMean s hk a :=
  Real.powerMean_le_powerMean hrs hk ha

/-- **Power mean equality characterization** (Section 2.2, Lemma 2.1): for positive values `a₁,
..., a_k` and `r < s` in `EReal`,
`M_r(a) = M_s(a)` if and only if all `a_i` are equal. -/
theorem powerMean_eq_iff {r s : EReal} (hrs : r < s) {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) :
    Real.powerMean r hk a = Real.powerMean s hk a ↔ ∀ i j, a i = a j :=
  Real.powerMean_eq_iff hrs hk ha

/-- Classical HM–GM–AM inequality chain for two positive reals
`2 / (a₁⁻¹ + a₂⁻¹) ≤ √(a₁ * a₂) ≤ (a₁ + a₂) / 2`, deduced from Lemma 2.1
(`Real.powerMean_le_powerMean`) at `-1 ≤ 0 ≤ 1` (Section 2.2, Lemma 2.1). -/
theorem am_ge_gm_ge_hm {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    2 / (a₁⁻¹ + a₂⁻¹) ≤ Real.sqrt (a₁ * a₂) ∧ Real.sqrt (a₁ * a₂) ≤ (a₁ + a₂) / 2 := by
  let a : Fin 2 → ℝ := ![a₁, a₂]
  have ha : ∀ i, 0 < a i := fun i ↦ by
    fin_cases i
    · exact ha₁
    · exact ha₂
  have hm1_le_0 : (-1 : EReal) ≤ 0 := EReal.coe_le_coe (by norm_num)
  have h0_le_1 : (0 : EReal) ≤ 1 := EReal.coe_le_coe zero_le_one
  have h_hm_gm := Real.powerMean_le_powerMean hm1_le_0 (by decide) ha
  have h_gm_am := Real.powerMean_le_powerMean h0_le_1 (by decide) ha
  have h_hm : Real.powerMean (-1 : EReal) (by decide) a = 2 / (a₁⁻¹ + a₂⁻¹) := by
    rw [Real.powerMean_neg_one (by decide) ha, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [one_div_mul_eq_div, inv_div]
    norm_num
  have h_gm : Real.powerMean 0 (by decide) a = Real.sqrt (a₁ * a₂) := by
    rw [Real.powerMean_zero, Fin.prod_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [← Real.sqrt_eq_rpow]
  have h_am : Real.powerMean 1 (by decide) a = (a₁ + a₂) / 2 := by
    rw [Real.powerMean_one, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h_hm, h_gm] at h_hm_gm
  rw [h_gm, h_am] at h_gm_am
  exact ⟨h_hm_gm, h_gm_am⟩

end PowerMeanRecalls

section GeneralizedPowerMeanPointwise

variable {X : Type*}

/-- Unnormalized generalized power mean `M_{k,r}(x) = M_r(p^(1)(x), ..., p^(k)(x))` of order
`r : EReal` for `k ≥ 1` densities `p : Fin k → X → ℝ` (Section 2.2, eq. (8)). -/
noncomputable def densityPowerMean (r : EReal) {k : ℕ} (hk : 0 < k) (p : Fin k → X → ℝ) (x : X) :
    ℝ :=
  Real.powerMean r hk (fun i ↦ p i x)

/-- Evaluation lemma for `densityPowerMean`. -/
@[simp]
theorem densityPowerMean_apply (r : EReal) {k : ℕ} (hk : 0 < k) (p : Fin k → X → ℝ) (x : X) :
    densityPowerMean r hk p x = Real.powerMean r hk (fun i ↦ p i x) := by
  unfold densityPowerMean; rfl

/-- Unapplied unfolding lemma for `densityPowerMean`. -/
theorem densityPowerMean_def (r : EReal) {k : ℕ} (hk : 0 < k) (p : Fin k → X → ℝ) :
    densityPowerMean r hk p = fun x ↦ Real.powerMean r hk (fun i ↦ p i x) := by
  unfold densityPowerMean; rfl

/-- At `k = 2` and `r = 1`, `densityPowerMean` recovers `linearPool`. -/
theorem densityPowerMean_two_one (p₁ p₂ : X → ℝ) (x : X) :
    densityPowerMean 1 (by decide) ![p₁, p₂] x = linearPool p₁ p₂ x := by
  simp [densityPowerMean_apply, Real.powerMean_one, Fin.sum_univ_two, linearPool_apply]

/-- Pointwise nonnegativity of `densityPowerMean` for nonnegative densities. -/
theorem densityPowerMean_nonneg (r : EReal) {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (x : X) :
    0 ≤ densityPowerMean r hk p x := by
  rw [densityPowerMean_apply]
  exact Real.powerMean_nonneg r hk fun i ↦ hp i x

/-- Pointwise strict positivity of `densityPowerMean` for positive densities. -/
theorem densityPowerMean_pos (r : EReal) {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ}
    (hp : ∀ i x, 0 < p i x) (x : X) :
    0 < densityPowerMean r hk p x := by
  rw [densityPowerMean_apply]
  exact Real.powerMean_pos r hk fun i ↦ hp i x

/-- Log-sum-exp representation of `log M_{k,r}(x)` at nonzero real order `r`
(Appendix A.3, eq. (28)). -/
theorem log_densityPowerMean_coe_eq_logsumexp {r : ℝ} (hr : r ≠ 0) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i x, 0 < p i x) (x : X) :
    Real.log (densityPowerMean (r : EReal) hk p x) =
      (1 / r) * (Real.log (∑ i : Fin k, Real.exp (r * Real.log (p i x))) - Real.log k) := by
  rw [densityPowerMean_apply]
  exact Real.log_powerMean_coe_eq_logsumexp hr hk fun i ↦ hp i x

/-- Log-domain representation `log M_{k,0}(x) = (1 / k) ∑ i, log p^(i)(x)` at order `r = 0`
(Appendix A.3, eq. (29)). -/
theorem log_densityPowerMean_zero {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ}
    (hp : ∀ i x, 0 < p i x) (x : X) :
    Real.log (densityPowerMean 0 hk p x) = (1 / (k : ℝ)) * ∑ i : Fin k, Real.log (p i x) := by
  rw [densityPowerMean_apply, Real.log_powerMean_zero hk fun i ↦ hp i x]

end GeneralizedPowerMeanPointwise

section GeneralizedPowerMeanMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Normalizing constant `Z_{k,r} = ∫ x, M_{k,r}(x) ∂μ` of the generalized power mean of order
`r : EReal` (Definition 2.1, eq. (10)). -/
noncomputable def densityPowerMeanNorm (μ : Measure X) (r : EReal) {k : ℕ} (hk : 0 < k)
    (p : Fin k → X → ℝ) : ℝ :=
  ∫ x, densityPowerMean r hk p x ∂μ

/-- Unfolding lemma for `densityPowerMeanNorm`. -/
theorem densityPowerMeanNorm_def (μ : Measure X) (r : EReal) {k : ℕ} (hk : 0 < k)
    (p : Fin k → X → ℝ) :
    densityPowerMeanNorm μ r hk p = ∫ x, densityPowerMean r hk p x ∂μ := by
  unfold densityPowerMeanNorm; rfl

/-- Normalized generalized power mean density `p̊_{k,r}(x) = M_{k,r}(x) / Z_{k,r}` of order
`r : EReal` (Definition 2.1, eq. (9)). -/
noncomputable def normDensityPowerMean (μ : Measure X) (r : EReal) {k : ℕ} (hk : 0 < k)
    (p : Fin k → X → ℝ) (x : X) : ℝ :=
  densityPowerMean r hk p x / densityPowerMeanNorm μ r hk p

/-- Evaluation lemma for `normDensityPowerMean`. -/
@[simp]
theorem normDensityPowerMean_apply (μ : Measure X) (r : EReal) {k : ℕ} (hk : 0 < k)
    (p : Fin k → X → ℝ) (x : X) :
    normDensityPowerMean μ r hk p x =
      densityPowerMean r hk p x / densityPowerMeanNorm μ r hk p := by
  unfold normDensityPowerMean; rfl

/-- Unapplied unfolding lemma for `normDensityPowerMean`. -/
theorem normDensityPowerMean_def (μ : Measure X) (r : EReal) {k : ℕ} (hk : 0 < k)
    (p : Fin k → X → ℝ) :
    normDensityPowerMean μ r hk p =
      fun x ↦ densityPowerMean r hk p x / densityPowerMeanNorm μ r hk p := by
  unfold normDensityPowerMean; rfl

/-- At `k = 2` and `r = 1`, `normDensityPowerMean` of two probability densities equals
`linearPool`. -/
theorem normDensityPowerMean_two_one {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsProbDensity μ p₁) (hp₂ : IsProbDensity μ p₂) :
    normDensityPowerMean μ 1 (by decide) ![p₁, p₂] = linearPool p₁ p₂ := by
  ext x
  have hlin : IsProbDensity μ (linearPool p₁ p₂) := isProbDensity_linearPool hp₁ hp₂
  have hZ : densityPowerMeanNorm μ 1 (by decide) ![p₁, p₂] = 1 := by
    rw [densityPowerMeanNorm_def]
    simp_rw [densityPowerMean_two_one]
    exact hlin.integral_eq_one
  rw [normDensityPowerMean_apply, hZ, div_one, densityPowerMean_two_one]

/-- At `k = 2` and `r = 0`, `normDensityPowerMean` recovers `multiplicativePool`. -/
theorem normDensityPowerMean_two_zero (μ : Measure X) (p₁ p₂ : X → ℝ) :
    normDensityPowerMean μ 0 (by decide) ![p₁, p₂] = multiplicativePool μ p₁ p₂ := by
  have h0 : ∀ x, densityPowerMean 0 (by decide) ![p₁, p₂] x = Real.sqrt (p₁ x * p₂ x) := by
    intro x
    simp only [densityPowerMean_apply, Real.powerMean_zero, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [← Real.sqrt_eq_rpow]
  ext x
  rw [normDensityPowerMean_apply, densityPowerMeanNorm_def, multiplicativePool_apply]
  simp_rw [h0]

/-- Measurability of `densityPowerMean` for measurable densities. -/
theorem measurable_densityPowerMean (r : EReal) {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ}
    (hp : ∀ i, Measurable (p i)) :
    Measurable (densityPowerMean r hk p) := by
  cases r with
  | bot =>
    simp only [densityPowerMean_def, Real.powerMean_bot]
    have h_ind : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
        Measurable (fun x ↦ s.inf' hs fun i ↦ p i x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      | insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using hp a
        · have heq : (fun x ↦ (insert a s).inf' (Finset.insert_nonempty a s) fun i ↦ p i x) =
              fun x ↦ p a x ⊓ s.inf' hs fun i ↦ p i x := by
            ext x; exact Finset.inf'_insert (f := fun i ↦ p i x) hs
          rw [heq]
          exact (hp a).inf (ih hs)
    exact h_ind Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  | top =>
    simp only [densityPowerMean_def, Real.powerMean_top]
    have h_ind : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
        Measurable (fun x ↦ s.sup' hs fun i ↦ p i x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
      | insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using hp a
        · have heq : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun i ↦ p i x) =
              fun x ↦ p a x ⊔ s.sup' hs fun i ↦ p i x := by
            ext x; exact Finset.sup'_insert (f := fun i ↦ p i x) hs
          rw [heq]
          exact (hp a).sup (ih hs)
    exact h_ind Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  | coe q =>
    by_cases hq : q = 0
    · subst hq
      simp only [EReal.coe_zero, densityPowerMean_def, Real.powerMean_zero]
      exact (Finset.measurable_prod Finset.univ fun i _ ↦ hp i).pow_const _
    · have hfn : densityPowerMean (q : EReal) hk p =
          fun x ↦ if q < 0 ∧ ∃ i, p i x ≤ 0 then 0
            else ((1 / (k : ℝ)) * ∑ i : Fin k, (p i x) ^ q) ^ (1 / q) := by
        ext x
        exact Real.powerMean_coe_ne_zero hq hk (fun i ↦ p i x)
      rw [hfn]
      have hset : MeasurableSet {x : X | q < 0 ∧ ∃ i : Fin k, p i x ≤ 0} := by
        by_cases hq_neg : q < 0
        · have heq : {x : X | q < 0 ∧ ∃ i : Fin k, p i x ≤ 0} =
              ⋃ i : Fin k, {x : X | p i x ≤ 0} := by
            ext x
            simp [hq_neg]
          rw [heq]
          exact MeasurableSet.iUnion fun i ↦ measurableSet_le (hp i) measurable_const
        · have heq : {x : X | q < 0 ∧ ∃ i : Fin k, p i x ≤ 0} = ∅ := by
            ext x
            simp [hq_neg]
          rw [heq]
          exact MeasurableSet.empty
      refine Measurable.ite hset measurable_const ?_
      have hsum : Measurable (fun x ↦ ∑ i : Fin k, (p i x) ^ q) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (hp i).pow_const q
      exact (measurable_const.mul hsum).pow_const (1 / q)

/-- Log-likelihood decomposition `log p̊_{k,r}(x) = log M_{k,r}(x) - log Z_{k,r}`
(Section 3.1 & Appendix A.3, eq. (30)). -/
theorem log_normDensityPowerMean_eq_sub_log {μ : Measure X} {r : EReal} {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i x, 0 < p i x)
    (hZ : 0 < densityPowerMeanNorm μ r hk p) (x : X) :
    Real.log (normDensityPowerMean μ r hk p x) =
      Real.log (densityPowerMean r hk p x) - Real.log (densityPowerMeanNorm μ r hk p) := by
  rw [normDensityPowerMean_apply,
    Real.log_div (densityPowerMean_pos r hk hp x).ne' hZ.ne']

/-- Log-domain exponential normalization identity
`p̊_{k,r}(x) = exp (log M_{k,r}(x) - log Z_{k,r})` (Appendix A.3, eq. (30)). -/
theorem normDensityPowerMean_eq_exp_sub_log {μ : Measure X} {r : EReal} {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i x, 0 < p i x)
    (hZ : 0 < densityPowerMeanNorm μ r hk p) (x : X) :
    normDensityPowerMean μ r hk p x =
      Real.exp (Real.log (densityPowerMean r hk p x) -
        Real.log (densityPowerMeanNorm μ r hk p)) := by
  rw [← log_normDensityPowerMean_eq_sub_log hk hp hZ x, normDensityPowerMean_apply,
    Real.exp_log (div_pos (densityPowerMean_pos r hk hp x) hZ)]

end GeneralizedPowerMeanMeasure

end Papers.arxiv_2603_04204
