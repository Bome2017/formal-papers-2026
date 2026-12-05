module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Shannon Differential Entropy, Gibbs MaxEnt Principle, and Busemann Free Energy

This module formalizes the general measure-theoretic maximum-entropy and variational free-energy
principles underlying Sections 2 and 3.1 of Vladimir Jacimovic's preprint *Maximum Entropy
Probability Distributions on Spheres with Fixed Mean Busemann Function and
Holomorphic-Information-Geometric Model of Cognition* (`arXiv:2609.20410v1`).

Given a measurable space `(α, μ)` and a measurable potential `beta : α → ℝ` (in the paper, the
Busemann function on the boundary sphere of a hyperbolic or Bergman ball), the Boltzmann–Gibbs
exponential-family density at inverse temperature `lam : ℝ` is
`gibbsExpDensity μ beta lam x = Real.exp (lam * beta x) / ∫ y, Real.exp (lam * beta y) ∂μ`.
Via pointwise Gibbs' inequality `a - b ≤ a * Real.log (a / b)` (with strict inequality for `a ≠ b`),
we prove that:
1. Among all normalized densities `p` with fixed expected potential `∫ x, beta x * p x ∂μ`,
   `gibbsExpDensity μ beta lam` uniquely maximizes Shannon differential entropy
   `shannonEntropy μ p = - ∫ x, p x * Real.log (p x) ∂μ` up to `μ`-almost everywhere equality.
2. For `0 < lam`, `gibbsExpDensity μ beta lam` uniquely minimizes the Busemann variational free
   energy `busemannFreeEnergy μ beta lam p = - ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`
   with global minimum `- lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ)`.
3. On any `σ`-finite reference measure `μ`, the entropy gap and free-energy excess equal the
   Kullback–Leibler divergence `InformationTheory.klDiv` between the induced probability measures.

## Main declarations

* `Papers.arxiv_2609_20410.IsProbDensity`: measurability, nonnegativity, and unit-integral
  normalization `∫ x, p x ∂μ = 1`.
* `Papers.arxiv_2609_20410.shannonEntropy`: Shannon differential entropy
  `- ∫ x, p x * Real.log (p x) ∂μ`.
* `Papers.arxiv_2609_20410.gibbsExpDensity`: Boltzmann–Gibbs exponential-family density
  `Real.exp (lam * beta x) / ∫ y, Real.exp (lam * beta y) ∂μ`.
* `Papers.arxiv_2609_20410.shannonEntropy_le_gibbsExpDensity` and
  `Papers.arxiv_2609_20410.shannonEntropy_lt_gibbsExpDensity_of_ne`: global Maximum Entropy
  theorem and `μ`-a.e. uniqueness under fixed expected potential.
* `Papers.arxiv_2609_20410.busemannFreeEnergy`: Busemann variational free energy functional
  `- ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`.
* `Papers.arxiv_2609_20410.busemannFreeEnergy_gibbsExpDensity_le` and
  `Papers.arxiv_2609_20410.busemannFreeEnergy_gibbsExpDensity_lt_of_ne`: global free-energy
  minimization and `μ`-a.e. uniqueness for `0 < lam`.
* `Papers.arxiv_2609_20410.paperBusemannFreeEnergy`,
  `Papers.arxiv_2609_20410.paperBusemannFreeEnergy_eq_busemannFreeEnergy_neg`, and
  `Papers.arxiv_2609_20410.paperBusemannFreeEnergy_neg_gibbs_minimizes`: verbatim Section 3.1
  free-energy functional `+ ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`, its identification
  with `busemannFreeEnergy μ (-beta) lam p`, and its minimization at
  `gibbsExpDensity μ (-beta) lam`.
* `Papers.arxiv_2609_20410.klDiv_withDensity_gibbsExpDensity`: exact bridge to Mathlib's
  `InformationTheory.klDiv`.

## Source correspondence

* `Manuscript.tex`, Section 2, equations `\label{entropy}` and `\label{normalize}` (lines 149–169).
* `Manuscript.tex`, Section 3.1, equation `\label{free_energy}` and equilibrium free energy
  identity `ℱ_min = - λ⁻¹ log Z` (lines 595–630).

## Formalization Notes

* Sign convention in `Manuscript.tex` Section 3.1 (`\label{free_energy}`, line 601): Section 2.3
  (`\label{MaxEnt_Busemann_constraint_Bergman}`, line 531) derives the positive-exponent MaxEnt
  density `p(ξ | λ, z) ∝ exp(λ β_ξ(z))`, whereas line 601 writes
  `ℱ(p) = ∫ β_ξ(z) p(ξ) dσ(ξ) - λ⁻¹ H(p)` (`paperBusemannFreeEnergy`) with a `+` sign on the
  potential term before concluding that `p(ξ | λ, z)` minimizes `ℱ` with minimum `- λ⁻¹ log Z`.
  As shown in `paperBusemannFreeEnergy_eq_busemannFreeEnergy_neg` and
  `paperBusemannFreeEnergy_neg_gibbs_minimizes`, the verbatim `+∫ β p - λ⁻¹ H(p)` functional
  equals `busemannFreeEnergy μ (-beta) lam p` and is minimized at `gibbsExpDensity μ (-beta) lam`
  (proportional to `exp(-λ β)`), whereas `gibbsExpDensity μ beta lam` minimizes
  `busemannFreeEnergy μ beta lam p = - ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2609_20410

section ProbDensity

variable {α : Type*} [MeasurableSpace α]

/-- A measurable nonnegative function `p : α → ℝ` is a probability density with respect to `μ`
if `∫ x, p x ∂μ = 1` (equation `\label{normalize}` in `arXiv:2609.20410v1`). -/
def IsProbDensity (μ : Measure α) (p : α → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1

@[simp]
lemma isProbDensity_iff {μ : Measure α} {p : α → ℝ} :
    IsProbDensity μ p ↔ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1 :=
  Iff.rfl

lemma IsProbDensity.measurable {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) :
    Measurable p :=
  hp.1

lemma IsProbDensity.nonneg {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) (x : α) :
    0 ≤ p x :=
  hp.2.1 x

lemma IsProbDensity.ae_nonneg {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) :
    0 ≤ᵐ[μ] p :=
  Filter.Eventually.of_forall hp.nonneg

lemma IsProbDensity.integral_eq_one {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) :
    ∫ x, p x ∂μ = 1 :=
  hp.2.2

/-- Any probability density is Bochner integrable with respect to its reference measure, since its
integral equals `1 ≠ 0`. -/
lemma IsProbDensity.integrable {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) :
    Integrable p μ := by
  by_contra h
  have h1 := hp.integral_eq_one
  rw [integral_undef h] at h1
  exact zero_ne_one h1

/-- Weighting a measure `μ` by a probability density `p` produces a `ProbabilityMeasure`
(`IsProbabilityMeasure`). -/
lemma IsProbDensity.withDensity_isProbabilityMeasure {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable hp.ae_nonneg,
    hp.integral_eq_one, ENNReal.ofReal_one]

/-- The constant function `1` is a probability density with respect to any probability measure. -/
lemma isProbDensity_one (μ : Measure α) [IsProbabilityMeasure μ] : IsProbDensity μ 1 :=
  ⟨measurable_const, fun _ ↦ zero_le_one, by simp⟩

end ProbDensity

section ShannonEntropy

variable {α : Type*} [MeasurableSpace α]

/-- Shannon differential entropy `H(p) = - ∫ x, p x * Real.log (p x) ∂μ` of a density `p` with
respect to a reference measure `μ` (equation `\label{entropy}` in `arXiv:2609.20410v1`). -/
noncomputable def shannonEntropy (μ : Measure α) (p : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x) ∂μ

lemma shannonEntropy_def (μ : Measure α) (p : α → ℝ) :
    shannonEntropy μ p = -∫ x, p x * Real.log (p x) ∂μ :=
  rfl

/-- Shannon differential entropy expressed via `Real.negMulLog x = - x * Real.log x`. -/
lemma shannonEntropy_eq_integral_negMulLog (μ : Measure α) (p : α → ℝ) :
    shannonEntropy μ p = ∫ x, Real.negMulLog (p x) ∂μ := by
  rw [shannonEntropy_def, ← integral_neg]
  congr 1 with x
  simp [Real.negMulLog]

/-- Two `μ`-almost everywhere equal densities have the same Shannon differential entropy. -/
lemma shannonEntropy_congr_ae {μ : Measure α} {p q : α → ℝ} (hpq : p =ᵐ[μ] q) :
    shannonEntropy μ p = shannonEntropy μ q := by
  rw [shannonEntropy_def, shannonEntropy_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpq] with x hx
  rw [hx]

/-- On a normalized reference measure (`μ Set.univ = 1`), the constant function `fun _ ↦ c` has
Shannon differential entropy `-(c * Real.log c)`. -/
theorem shannonEntropy_const_eq_neg_log {μ : Measure α} (hμ : μ Set.univ = 1) (c : ℝ) :
    shannonEntropy μ (fun _ ↦ c) = -(c * Real.log c) := by
  rw [shannonEntropy_def, integral_const, measureReal_def, hμ]
  simp

/-- The uniform density `p = 1` on a normalized measure space (`μ Set.univ = 1`) has zero Shannon
differential entropy. -/
theorem shannonEntropy_uniform_eq_zero {μ : Measure α} (hμ : μ Set.univ = 1) :
    shannonEntropy μ 1 = 0 := by
  change shannonEntropy μ (fun _ ↦ (1 : ℝ)) = 0
  rw [shannonEntropy_const_eq_neg_log hμ 1]
  simp

end ShannonEntropy

section GibbsDensity

variable {α : Type*} [MeasurableSpace α]

/-- Exponential-family (Boltzmann–Gibbs) probability density associated with potential
`beta : α → ℝ` and inverse temperature `lam : ℝ` with respect to reference measure `μ`:
`p^*(x) = Real.exp (lam * beta x) / ∫ y, Real.exp (lam * beta y) ∂μ`. -/
noncomputable def gibbsExpDensity (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (x : α) : ℝ :=
  Real.exp (lam * beta x) / ∫ y, Real.exp (lam * beta y) ∂μ

lemma gibbsExpDensity_def (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (x : α) :
    gibbsExpDensity μ beta lam x =
      Real.exp (lam * beta x) / ∫ y, Real.exp (lam * beta y) ∂μ :=
  rfl

/-- `gibbsExpDensity` is strictly positive everywhere whenever the partition function
`∫ y, Real.exp (lam * beta y) ∂μ` is strictly positive. -/
lemma gibbsExpDensity_pos {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) (x : α) :
    0 < gibbsExpDensity μ beta lam x :=
  div_pos (Real.exp_pos _) hZ

/-- `gibbsExpDensity` is everywhere nonnegative. -/
lemma gibbsExpDensity_nonneg (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (x : α) :
    0 ≤ gibbsExpDensity μ beta lam x :=
  div_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ Real.exp_nonneg _)

/-- Measurability of `gibbsExpDensity` for a measurable potential `beta`. -/
lemma measurable_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hbeta : Measurable beta) :
    Measurable (gibbsExpDensity μ beta lam) :=
  ((measurable_const.mul hbeta).exp).div_const _

/-- Total integral of `gibbsExpDensity` equals `1` whenever the partition function is positive. -/
lemma integral_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) :
    ∫ x, gibbsExpDensity μ beta lam x ∂μ = 1 := by
  simp only [gibbsExpDensity_def, div_eq_mul_inv]
  rw [integral_mul_const, mul_inv_cancel₀ hZ.ne']

/-- When `beta` is measurable and the partition function `∫ y, Real.exp (lam * beta y) ∂μ` is
positive, `gibbsExpDensity μ beta lam` is a normalized probability density with respect to `μ`. -/
theorem isProbDensity_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hbeta : Measurable beta) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) :
    IsProbDensity μ (gibbsExpDensity μ beta lam) :=
  ⟨measurable_gibbsExpDensity hbeta, gibbsExpDensity_nonneg μ beta lam,
    integral_gibbsExpDensity hZ⟩

/-- On a nonzero measure space `[NeZero μ]`, integrability of `fun y ↦ Real.exp (lam * beta y)`
for a measurable potential `beta` ensures `gibbsExpDensity μ beta lam` is a probability density. -/
theorem isProbDensity_gibbsExpDensity_of_integrable {μ : Measure α} [NeZero μ] {beta : α → ℝ}
    {lam : ℝ} (hbeta : Measurable beta)
    (hexp : Integrable (fun y ↦ Real.exp (lam * beta y)) μ) :
    IsProbDensity μ (gibbsExpDensity μ beta lam) :=
  isProbDensity_gibbsExpDensity hbeta (integral_exp_pos hexp)

/-- Pointwise logarithm of `gibbsExpDensity` when the partition function is positive. -/
lemma log_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) (x : α) :
    Real.log (gibbsExpDensity μ beta lam x) =
      lam * beta x - Real.log (∫ y, Real.exp (lam * beta y) ∂μ) := by
  rw [gibbsExpDensity_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

private lemma integrable_gibbsExpDensity_of_pos {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) :
    Integrable (gibbsExpDensity μ beta lam) μ := by
  by_contra h
  have h1 := integral_gibbsExpDensity hZ
  rw [integral_undef h] at h1
  exact zero_ne_one h1

/-- Exact Shannon differential entropy of the Boltzmann–Gibbs exponential-family density:
`H(p^*) = log Z - lam * ∫ x, beta x * p^*(x) ∂μ`. -/
theorem shannonEntropy_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hbeta_int : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ) :
    shannonEntropy μ (gibbsExpDensity μ beta lam) =
      Real.log (∫ y, Real.exp (lam * beta y) ∂μ) -
        lam * ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ := by
  set Z := ∫ y, Real.exp (lam * beta y) ∂μ
  set q := gibbsExpDensity μ beta lam
  have hq_int : Integrable q μ := integrable_gibbsExpDensity_of_pos hZ
  have h_pt : (fun x ↦ q x * Real.log (q x)) =
      fun x ↦ lam * (beta x * q x) - Real.log Z * q x := by
    ext x
    rw [log_gibbsExpDensity hZ x]
    ring
  rw [shannonEntropy_def, h_pt, integral_sub (hbeta_int.const_mul lam) (hq_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_gibbsExpDensity hZ, mul_one]
  ring

end GibbsDensity

section MaxEnt

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise Gibbs' inequality: `a - b ≤ a * Real.log (a / b)` for `0 ≤ a` and `0 < b`. -/
lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := Real.self_sub_one_le_mul_log (div_nonneg ha hb.le)
  have hmul := mul_le_mul_of_nonneg_left h hb.le
  have h1 : b * (a / b - 1) = a - b := by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one]
  have h2 : b * (a / b * Real.log (a / b)) = a * Real.log (a / b) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
  linarith

/-- Strict pointwise Gibbs' inequality: `a - b < a * Real.log (a / b)` for `0 ≤ a`, `0 < b`,
and `a ≠ b`. -/
lemma sub_lt_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have hdiv : a / b ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq hb.ne').mp h)
  have h := Real.self_sub_one_lt_mul_log (div_nonneg ha hb.le) hdiv
  have hmul := mul_lt_mul_of_pos_left h hb
  have h1 : b * (a / b - 1) = a - b := by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one]
  have h2 : b * (a / b * Real.log (a / b)) = a * Real.log (a / b) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
  linarith

private lemma mul_log_div_gibbs_eq {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ) (p : α → ℝ) (x : α) :
    p x * Real.log (p x / gibbsExpDensity μ beta lam x) =
      p x * Real.log (p x) -
        (lam * (beta x * p x) - Real.log (∫ y, Real.exp (lam * beta y) ∂μ) * p x) := by
  by_cases hpx : p x = 0
  · simp [hpx]
  · rw [Real.log_div hpx (gibbsExpDensity_pos hZ x).ne', log_gibbsExpDensity hZ x]
    ring

private lemma integrable_mul_log_div_gibbs {μ : Measure α} {beta : α → ℝ} {lam : ℝ} {p : α → ℝ}
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    Integrable (fun x ↦ p x * Real.log (p x / gibbsExpDensity μ beta lam x)) μ := by
  have h_eq : (fun x ↦ p x * Real.log (p x / gibbsExpDensity μ beta lam x)) =
      fun x ↦ p x * Real.log (p x) -
        (lam * (beta x * p x) - Real.log (∫ y, Real.exp (lam * beta y) ∂μ) * p x) := by
    ext x
    exact mul_log_div_gibbs_eq hZ p x
  rw [h_eq]
  exact hp_log.sub ((hp_beta.const_mul lam).sub (hp.integrable.const_mul _))

/-- Exact relative-entropy identity for a probability density `p` against `gibbsExpDensity`:
`∫ x, p x * Real.log (p x / p^*(x)) ∂μ = (log Z - lam * ∫ x, beta x * p x ∂μ) - H(p)`. -/
lemma integral_mul_log_div_gibbsExpDensity_eq {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    ∫ x, p x * Real.log (p x / gibbsExpDensity μ beta lam x) ∂μ =
      (Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
        shannonEntropy μ p := by
  set Z := ∫ y, Real.exp (lam * beta y) ∂μ
  have h_eq : (fun x ↦ p x * Real.log (p x / gibbsExpDensity μ beta lam x)) =
      fun x ↦ p x * Real.log (p x) - (lam * (beta x * p x) - Real.log Z * p x) := by
    ext x
    exact mul_log_div_gibbs_eq hZ p x
  have h_sub1 :
      ∫ x, (p x * Real.log (p x) - (lam * (beta x * p x) - Real.log Z * p x)) ∂μ =
        ∫ x, p x * Real.log (p x) ∂μ -
          ∫ x, (lam * (beta x * p x) - Real.log Z * p x) ∂μ :=
    integral_sub hp_log ((hp_beta.const_mul lam).sub (hp.integrable.const_mul (Real.log Z)))
  have h_sub2 :
      ∫ x, (lam * (beta x * p x) - Real.log Z * p x) ∂μ =
        ∫ x, lam * (beta x * p x) ∂μ - ∫ x, Real.log Z * p x ∂μ :=
    integral_sub (hp_beta.const_mul lam) (hp.integrable.const_mul (Real.log Z))
  rw [h_eq, h_sub1, h_sub2, integral_const_mul, integral_const_mul, hp.integral_eq_one,
    mul_one, shannonEntropy_def]
  ring

/-- Nonnegativity of the relative entropy integral against `gibbsExpDensity`:
`shannonEntropy μ p ≤ Real.log Z - lam * ∫ x, beta x * p x ∂μ`. -/
lemma integral_mul_log_div_gibbsExpDensity_nonneg {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    0 ≤ (Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
      shannonEntropy μ p := by
  set q := gibbsExpDensity μ beta lam
  have hq_int : Integrable q μ := integrable_gibbsExpDensity_of_pos hZ
  have h_diff_zero : ∫ x, (p x - q x) ∂μ = 0 := by
    rw [integral_sub hp.integrable hq_int, hp.integral_eq_one, integral_gibbsExpDensity hZ,
      sub_self]
  rw [← integral_mul_log_div_gibbsExpDensity_eq hZ hp hp_log hp_beta, ← h_diff_zero]
  exact integral_mono (hp.integrable.sub hq_int)
    (integrable_mul_log_div_gibbs hZ hp hp_log hp_beta)
    fun x ↦ sub_le_mul_log_div (hp.nonneg x) (gibbsExpDensity_pos hZ x)

/-- Strict positivity of the relative entropy integral when `p` is not `μ`-almost everywhere equal
to `gibbsExpDensity μ beta lam`. -/
lemma integral_mul_log_div_gibbsExpDensity_pos_of_ne {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hne : ¬ p =ᵐ[μ] gibbsExpDensity μ beta lam) :
    0 < (Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
      shannonEntropy μ p := by
  set q := gibbsExpDensity μ beta lam
  have hq_int : Integrable q μ := integrable_gibbsExpDensity_of_pos hZ
  have h_diff_int : Integrable (fun x ↦ p x - q x) μ := hp.integrable.sub hq_int
  have h_lhs_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ :=
    integrable_mul_log_div_gibbs hZ hp hp_log hp_beta
  have h_gap_nonneg : ∀ x, 0 ≤ p x * Real.log (p x / q x) - (p x - q x) :=
    fun x ↦ sub_nonneg.mpr (sub_le_mul_log_div (hp.nonneg x) (gibbsExpDensity_pos hZ x))
  have h_gap_pos : 0 < ∫ x, (p x * Real.log (p x / q x) - (p x - q x)) ∂μ := by
    by_contra h_le
    push Not at h_le
    have h_ae := (integral_eq_zero_iff_of_nonneg h_gap_nonneg (h_lhs_int.sub h_diff_int)).mp
      (le_antisymm h_le (integral_nonneg h_gap_nonneg))
    apply hne
    filter_upwards [h_ae] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    by_contra hxq
    exact (sub_lt_mul_log_div (hp.nonneg x) (gibbsExpDensity_pos hZ x) hxq).ne hx.symm
  rw [← integral_mul_log_div_gibbsExpDensity_eq hZ hp hp_log hp_beta]
  rw [integral_sub h_lhs_int h_diff_int, integral_sub hp.integrable hq_int,
    hp.integral_eq_one, integral_gibbsExpDensity hZ, sub_self, sub_zero] at h_gap_pos
  exact h_gap_pos

/-- **Global Maximum Entropy Theorem**: among all probability densities `p` on `(α, μ)` with the
same expected potential `∫ x, beta x * p x ∂μ = ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ`,
the Boltzmann–Gibbs exponential density `gibbsExpDensity μ beta lam` maximizes Shannon
differential entropy. -/
theorem shannonEntropy_le_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ)
    (h_moment : ∫ x, beta x * p x ∂μ = ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ) :
    shannonEntropy μ p ≤ shannonEntropy μ (gibbsExpDensity μ beta lam) := by
  have h_nonneg := integral_mul_log_div_gibbsExpDensity_nonneg hZ hp hp_log hp_beta
  rw [shannonEntropy_gibbsExpDensity hZ hq_beta, ← h_moment]
  linarith

/-- **Strict Uniqueness in the Global Maximum Entropy Theorem**: any probability density `p`
satisfying the expected-potential constraint that is not `μ`-almost everywhere equal to
`gibbsExpDensity μ beta lam` has strictly smaller Shannon differential entropy. -/
theorem shannonEntropy_lt_gibbsExpDensity_of_ne {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ)
    (h_moment : ∫ x, beta x * p x ∂μ = ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ)
    (hne : ¬ p =ᵐ[μ] gibbsExpDensity μ beta lam) :
    shannonEntropy μ p < shannonEntropy μ (gibbsExpDensity μ beta lam) := by
  have h_pos := integral_mul_log_div_gibbsExpDensity_pos_of_ne hZ hp hp_log hp_beta hne
  rw [shannonEntropy_gibbsExpDensity hZ hq_beta, ← h_moment]
  linarith

end MaxEnt

section FreeEnergy

variable {α : Type*} [MeasurableSpace α]

/-- Busemann variational free energy functional (Section 3.1, equation `\label{free_energy}`):
`ℱ(p) = - ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`.
Under this sign convention (corresponding to potential `-beta`), the positive-exponent
Boltzmann–Gibbs density `gibbsExpDensity μ beta lam` is the global minimizer for `0 < lam`. -/
noncomputable def busemannFreeEnergy (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (p : α → ℝ) : ℝ :=
  -∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p

lemma busemannFreeEnergy_def (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (p : α → ℝ) :
    busemannFreeEnergy μ beta lam p =
      -∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p :=
  rfl

/-- Equilibrium value of the Busemann variational free energy at `gibbsExpDensity μ beta lam` for
nonzero inverse temperature `lam ≠ 0` (`ℱ_min = - lam⁻¹ * Real.log Z`). -/
theorem busemannFreeEnergy_gibbsExpDensity {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hbeta_int : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ) :
    busemannFreeEnergy μ beta lam (gibbsExpDensity μ beta lam) =
      -lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ) := by
  rw [busemannFreeEnergy_def, shannonEntropy_gibbsExpDensity hZ hbeta_int]
  have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam
  calc -∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ -
        lam⁻¹ * (Real.log (∫ y, Real.exp (lam * beta y) ∂μ) -
          lam * ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ)
      = -∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ -
          lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ) +
          (lam⁻¹ * lam) * ∫ x, beta x * gibbsExpDensity μ beta lam x ∂μ := by ring
    _ = -lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ) := by
          rw [hinv, one_mul]
          ring

/-- Exact free-energy excess of any probability density `p` over `gibbsExpDensity μ beta lam`:
`ℱ(p) - ℱ(p^*) = lam⁻¹ * ((Real.log Z - lam * ∫ x, beta x * p x ∂μ) - H(p))`. -/
lemma busemannFreeEnergy_sub_gibbsExpDensity_eq {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hlam : lam ≠ 0) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ) :
    busemannFreeEnergy μ beta lam p -
        busemannFreeEnergy μ beta lam (gibbsExpDensity μ beta lam) =
      lam⁻¹ * ((Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
        shannonEntropy μ p) := by
  rw [busemannFreeEnergy_gibbsExpDensity hlam hZ hq_beta, busemannFreeEnergy_def]
  have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam
  calc -∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p -
        -lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ)
      = lam⁻¹ * Real.log (∫ y, Real.exp (lam * beta y) ∂μ) -
          (lam⁻¹ * lam) * ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p := by
          rw [hinv, one_mul]
          ring
    _ = lam⁻¹ * ((Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
          shannonEntropy μ p) := by ring

/-- **Global Free Energy Minimization Theorem**: for positive inverse temperature `0 < lam`,
`gibbsExpDensity μ beta lam` minimizes `busemannFreeEnergy μ beta lam` over all probability
densities `p` on `(α, μ)` with integrable `p * Real.log p` and `beta * p`. -/
theorem busemannFreeEnergy_gibbsExpDensity_le {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hlam : 0 < lam) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ) :
    busemannFreeEnergy μ beta lam (gibbsExpDensity μ beta lam) ≤
      busemannFreeEnergy μ beta lam p := by
  have h_eq := busemannFreeEnergy_sub_gibbsExpDensity_eq hlam.ne' hZ hq_beta (p := p)
  have h_nonneg := integral_mul_log_div_gibbsExpDensity_nonneg hZ hp hp_log hp_beta
  have h_prod : 0 ≤ lam⁻¹ *
      ((Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
        shannonEntropy μ p) :=
    mul_nonneg (inv_nonneg.mpr hlam.le) h_nonneg
  linarith

/-- **Strict Uniqueness in Global Free Energy Minimization**: for `0 < lam`, any probability
density `p` not `μ`-almost everywhere equal to `gibbsExpDensity μ beta lam` has strictly larger
Busemann variational free energy. -/
theorem busemannFreeEnergy_gibbsExpDensity_lt_of_ne {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hlam : 0 < lam) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ)
    (hne : ¬ p =ᵐ[μ] gibbsExpDensity μ beta lam) :
    busemannFreeEnergy μ beta lam (gibbsExpDensity μ beta lam) <
      busemannFreeEnergy μ beta lam p := by
  have h_eq := busemannFreeEnergy_sub_gibbsExpDensity_eq hlam.ne' hZ hq_beta (p := p)
  have h_pos := integral_mul_log_div_gibbsExpDensity_pos_of_ne hZ hp hp_log hp_beta hne
  have h_prod : 0 < lam⁻¹ *
      ((Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
        shannonEntropy μ p) :=
    mul_pos (inv_pos.mpr hlam) h_pos
  linarith

/-- Verbatim Busemann variational free energy functional from Section 3.1 (equation
`\label{free_energy}` in `arXiv:2609.20410v1`, line 601):
`ℱ(p) = ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`, written with a positive sign on the
potential term. -/
noncomputable def paperBusemannFreeEnergy (μ : Measure α) (beta : α → ℝ) (lam : ℝ)
    (p : α → ℝ) : ℝ :=
  ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p

lemma paperBusemannFreeEnergy_def (μ : Measure α) (beta : α → ℝ) (lam : ℝ) (p : α → ℝ) :
    paperBusemannFreeEnergy μ beta lam p =
      ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p :=
  rfl

/-- The verbatim Section 3.1 free-energy functional `paperBusemannFreeEnergy μ beta lam p`
coincides identically with `busemannFreeEnergy μ (-beta) lam p` under sign reversal of the
potential `beta ↦ -beta`. -/
theorem paperBusemannFreeEnergy_eq_busemannFreeEnergy_neg (μ : Measure α) (beta : α → ℝ)
    (lam : ℝ) (p : α → ℝ) :
    paperBusemannFreeEnergy μ beta lam p = busemannFreeEnergy μ (-beta) lam p := by
  rw [paperBusemannFreeEnergy_def, busemannFreeEnergy_def]
  have h_neg : (fun x ↦ (-beta) x * p x) = fun x ↦ -(beta x * p x) := by
    ext x
    simp only [Pi.neg_apply, neg_mul]
  rw [h_neg, integral_neg, neg_neg]

/-- **Minimization of the Verbatim Section 3.1 Free-Energy Functional**: for positive inverse
temperature `0 < lam`, the verbatim functional
`paperBusemannFreeEnergy μ beta lam p = ∫ x, beta x * p x ∂μ - lam⁻¹ * shannonEntropy μ p`
(equation `\label{free_energy}`) is minimized over probability densities `p` at the
reversed-sign Boltzmann–Gibbs density `gibbsExpDensity μ (-beta) lam` (proportional to
`exp (-lam * beta x)`), with strict inequality whenever `p` is not `μ`-almost everywhere equal to
`gibbsExpDensity μ (-beta) lam`. -/
theorem paperBusemannFreeEnergy_neg_gibbs_minimizes {μ : Measure α} {beta : α → ℝ} {lam : ℝ}
    {p : α → ℝ} (hlam : 0 < lam) (hZ : 0 < ∫ y, Real.exp (lam * (-beta y)) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ (-beta) lam x) μ) :
    paperBusemannFreeEnergy μ beta lam (gibbsExpDensity μ (-beta) lam) ≤
        paperBusemannFreeEnergy μ beta lam p ∧
      (¬ p =ᵐ[μ] gibbsExpDensity μ (-beta) lam →
        paperBusemannFreeEnergy μ beta lam (gibbsExpDensity μ (-beta) lam) <
          paperBusemannFreeEnergy μ beta lam p) := by
  have hp_neg_eq : (fun x ↦ (-beta) x * p x) = fun x ↦ -(beta x * p x) := by
    ext x
    simp only [Pi.neg_apply, neg_mul]
  have hq_neg_eq :
      (fun x ↦ (-beta) x * gibbsExpDensity μ (-beta) lam x) =
        fun x ↦ -(beta x * gibbsExpDensity μ (-beta) lam x) := by
    ext x
    simp only [Pi.neg_apply, neg_mul]
  have hp_neg : Integrable (fun x ↦ (-beta) x * p x) μ := hp_neg_eq ▸ hp_beta.neg
  have hq_neg : Integrable (fun x ↦ (-beta) x * gibbsExpDensity μ (-beta) lam x) μ :=
    hq_neg_eq ▸ hq_beta.neg
  rw [paperBusemannFreeEnergy_eq_busemannFreeEnergy_neg,
    paperBusemannFreeEnergy_eq_busemannFreeEnergy_neg]
  exact ⟨busemannFreeEnergy_gibbsExpDensity_le hlam hZ hp hp_log hp_neg hq_neg,
    fun hne ↦ busemannFreeEnergy_gibbsExpDensity_lt_of_ne hlam hZ hp hp_log hp_neg hq_neg hne⟩

end FreeEnergy

section KLBridge

variable {α : Type*} [MeasurableSpace α]

/-- Weighting `μ` by `gibbsExpDensity μ beta lam` coincides definitionally with Mathlib's
exponentially tilted measure `μ.tilted (fun x ↦ lam * beta x)`. -/
lemma withDensity_gibbsExpDensity_eq_tilted (μ : Measure α) (beta : α → ℝ) (lam : ℝ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x)) =
      μ.tilted (fun x ↦ lam * beta x) :=
  rfl

private lemma rnDeriv_withDensity_gibbs_toReal {μ : Measure α} [SigmaFinite μ] {beta : α → ℝ}
    {lam : ℝ} {p : α → ℝ} (hbeta : Measurable beta) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p) :
    (fun x ↦ ((μ.withDensity fun y ↦ ENNReal.ofReal (p y)).rnDeriv
      (μ.withDensity fun y ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam y)) x).toReal) =ᵐ[μ]
        fun x ↦ p x / gibbsExpDensity μ beta lam x := by
  let P := μ.withDensity fun y ↦ ENNReal.ofReal (p y)
  have : IsProbabilityMeasure P := hp.withDensity_isProbabilityMeasure
  have hq_meas : Measurable fun y ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam y) :=
    (measurable_gibbsExpDensity hbeta).ennreal_ofReal
  have hq_pos : ∀ᵐ x ∂μ, ENNReal.ofReal (gibbsExpDensity μ beta lam x) ≠ 0 :=
    Filter.Eventually.of_forall fun x ↦
      (ENNReal.ofReal_pos.mpr (gibbsExpDensity_pos hZ x)).ne'
  have hq_top : ∀ᵐ x ∂μ, ENNReal.ofReal (gibbsExpDensity μ beta lam x) ≠ ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have h1 := Measure.rnDeriv_withDensity_right P μ hq_meas.aemeasurable hq_pos hq_top
  have h2 := Measure.rnDeriv_withDensity μ (hp.measurable.ennreal_ofReal)
  filter_upwards [h1, h2] with x hx1 hx2
  change ((P.rnDeriv
    (μ.withDensity fun y ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam y)) x)).toReal = _
  rw [hx1, hx2, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (gibbsExpDensity_nonneg μ beta lam x),
    ENNReal.toReal_ofReal (hp.nonneg x), inv_mul_eq_div]

private lemma integrable_llr_withDensity_gibbs {μ : Measure α} [SigmaFinite μ] {beta : α → ℝ}
    {lam : ℝ} {p : α → ℝ} (hbeta : Measurable beta) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    Integrable (llr (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x)))
      (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  have hp_meas : Measurable fun x ↦ ENNReal.ofReal (p x) := hp.measurable.ennreal_ofReal
  have hp_top : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hp_meas hp_top]
  refine (integrable_congr ?_).mpr (integrable_mul_log_div_gibbs hZ hp hp_log hp_beta)
  filter_upwards [rnDeriv_withDensity_gibbs_toReal hbeta hZ hp] with x hx
  simp only [llr, hx, ENNReal.toReal_ofReal (hp.nonneg x), mul_comm]

/-- **Kullback–Leibler Bridge Theorem**: on any `σ`-finite reference measure `μ`, the
Kullback–Leibler divergence `InformationTheory.klDiv` from the probability measure with density
`p` to the Boltzmann–Gibbs measure with density `gibbsExpDensity μ beta lam` equals
`ENNReal.ofReal ((Real.log Z - lam * ∫ x, beta x * p x ∂μ) - shannonEntropy μ p)`. -/
theorem klDiv_withDensity_gibbsExpDensity {μ : Measure α} [SigmaFinite μ] {beta : α → ℝ}
    {lam : ℝ} {p : α → ℝ} (hbeta : Measurable beta) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    InformationTheory.klDiv
        (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x)) =
      ENNReal.ofReal
        ((Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
          shannonEntropy μ p) := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q := μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x)
  have : IsProbabilityMeasure P := hp.withDensity_isProbabilityMeasure
  have : IsProbabilityMeasure Q :=
    (isProbDensity_gibbsExpDensity hbeta hZ).withDensity_isProbabilityMeasure
  have hμQ : μ ≪ Q := withDensity_absolutelyContinuous'
    ((measurable_gibbsExpDensity hbeta).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall fun x ↦
      (ENNReal.ofReal_pos.mpr (gibbsExpDensity_pos hZ x)).ne')
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous _ _).trans hμQ
  have h_llr_int : Integrable (llr P Q) P :=
    integrable_llr_withDensity_gibbs hbeta hZ hp hp_log hp_beta
  have hp_meas : Measurable fun x ↦ ENNReal.ofReal (p x) := hp.measurable.ennreal_ofReal
  have hp_top : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have h_int_eq : ∫ x, llr P Q x ∂P =
      ∫ x, p x * Real.log (p x / gibbsExpDensity μ beta lam x) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas hp_top]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_withDensity_gibbs_toReal hbeta hZ hp] with x hx
    dsimp only [P, Q]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg x), llr, hx]
  rw [klDiv_of_ac_of_integrable hPQ h_llr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    h_int_eq, integral_mul_log_div_gibbsExpDensity_eq hZ hp hp_log hp_beta]

/-- Real-valued form of `klDiv_withDensity_gibbsExpDensity`. -/
theorem toReal_klDiv_withDensity_gibbsExpDensity {μ : Measure α} [SigmaFinite μ] {beta : α → ℝ}
    {lam : ℝ} {p : α → ℝ} (hbeta : Measurable beta) (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ) :
    (InformationTheory.klDiv
        (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x))).toReal =
      (Real.log (∫ y, Real.exp (lam * beta y) ∂μ) - lam * ∫ x, beta x * p x ∂μ) -
        shannonEntropy μ p := by
  rw [klDiv_withDensity_gibbsExpDensity hbeta hZ hp hp_log hp_beta,
    ENNReal.toReal_ofReal (integral_mul_log_div_gibbsExpDensity_nonneg hZ hp hp_log hp_beta)]

/-- Connection between Busemann variational free energy excess and Kullback–Leibler divergence:
for `0 < lam`, `klDiv P Q = ENNReal.ofReal (lam * (ℱ(p) - ℱ(p^*)))`. -/
theorem klDiv_withDensity_gibbsExpDensity_eq_freeEnergy_diff {μ : Measure α} [SigmaFinite μ]
    {beta : α → ℝ} {lam : ℝ} {p : α → ℝ} (hlam : 0 < lam) (hbeta : Measurable beta)
    (hZ : 0 < ∫ y, Real.exp (lam * beta y) ∂μ)
    (hp : IsProbDensity μ p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hp_beta : Integrable (fun x ↦ beta x * p x) μ)
    (hq_beta : Integrable (fun x ↦ beta x * gibbsExpDensity μ beta lam x) μ) :
    InformationTheory.klDiv
        (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (gibbsExpDensity μ beta lam x)) =
      ENNReal.ofReal (lam * (busemannFreeEnergy μ beta lam p -
        busemannFreeEnergy μ beta lam (gibbsExpDensity μ beta lam))) := by
  rw [klDiv_withDensity_gibbsExpDensity hbeta hZ hp hp_log hp_beta,
    busemannFreeEnergy_sub_gibbsExpDensity_eq hlam.ne' hZ hq_beta,
    mul_inv_cancel_left₀ hlam.ne']

end KLBridge

end Papers.arxiv_2609_20410
