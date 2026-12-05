module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Ram, Aaditya Ramdas, "An Asymptotic
   Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$", arXiv:2602.05259,
   https://arxiv.org/abs/2602.05259v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.StrongLaw
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Core Definitions, Variational Bounds, and Local Quadratic Theory for $\mathrm{KL}_{\inf}$

This module formalizes the foundational empirical statistics, constrained and unconstrained
one-sided Kullback–Leibler projection functionals, Taylor and Donsker–Varadhan inequalities,
mass-sprinkling constructions, strong laws of large numbers, and deterministic local-quadratic
upper and lower bounds for `arXiv:2602.05259v1` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_05259.empiricalMeasure`, `empiricalMean`, `empiricalVar`, `meanDeficit`:
  1-indexed empirical distribution $\widehat{P}_t = t^{-1} \sum_{i=1}^t \delta_{X_i}$, empirical
  mean $\widehat{\mu}_t$, empirical variance $\widehat{\sigma}_t^2$, and one-sided mean deficit
  $\Delta_t = \max(0, \mu - \widehat{\mu}_t)$.
* `Papers.arxiv_2602_05259.tendsto_empiricalMean_ae`,
  `Papers.arxiv_2602_05259.tendsto_empiricalVar_ae`,
  `Papers.arxiv_2602_05259.tendsto_meanDeficit_ae`: almost-sure convergence of the 1-indexed
  empirical mean, variance, and mean deficit under i.i.d. sampling.
* `Papers.arxiv_2602_05259.klInf`, `klInfReal`, `klInfEnv`: compactly constrained, unconstrained
  real-line, and time-varying envelope-constrained $\mathrm{KL}_{\inf}$ projection functionals,
  together with `envelopeEvent`, `lilRatio`, and `lilEnvRatio`.
* `Papers.arxiv_2602_05259.neg_log_one_add_le`, `log_one_add_ge`: uniform third-order Taylor
  upper bound on $-\log(1 + u)$ and companion lower bound on $\log(1 + u)$ on $[-r, r]$ for
  $r \in (0, 1)$.
* `Papers.arxiv_2602_05259.donsker_varadhan_lower`, `donsker_varadhan_lower_toReal`,
  `klDiv_eq_top_of_not_ac`: Donsker–Varadhan variational lower bound for bounded measurable
  potentials and infinite-divergence convention off absolute continuity.
* `Papers.arxiv_2602_05259.klInfReal_eq_zero`: collapse of unconstrained $\mathrm{KL}_{\inf}$ on
  $\mathbb{R}$ when $m > \int x\,d\nu(x)$.
* `Papers.arxiv_2602_05259.sprinklingMeasure`, `klDiv_sprinklingMeasure_le`,
  `klInf_le_sprinkling`, `klDiv_sprinklingMeasure_eq_of_measure_singleton_eq_zero`,
  `tendsto_neg_log_one_sub_div`, `neg_log_one_sub_le_two_mul`: boundary mass-sprinkling
  competitor and sharp logarithmic upper/exact bounds.
* `Papers.arxiv_2602_05259.klInf_le_quadratic_of_supp_Icc`,
  `klInf_ge_integral_log_of_supp_Icc`, `klInf_ge_quadratic_of_supp_Icc`,
  `klInf_ge_quadratic_of_supp_Icc'`: deterministic affine-tilt upper bound and dual variational
  local-quadratic lower bounds on $\mathrm{KL}_{\inf}(\nu, m)$ for measures supported on $[a, b]$.

## Source correspondence

* `sec:upper-law` (`colt/appendix_lil_kl_inf.tex`): `empiricalMeasure`, `empiricalMean`,
  `empiricalVar`, `meanDeficit`, `klInf`, `lilRatio`, `klInf_eq_zero_of_le_integral`,
  `klInf_le_quadratic_of_supp_Icc`.
* `lem:Taylor` (`colt/appendix_lil_kl_inf.tex`, `colt/omitted_proofs.tex`):
  `neg_log_one_add_le`, `log_one_add_ge`.
* `sec:LIL-KLinf-lower` and `lem:DV-lower` (`colt/appendix_lil_kl_inf.tex`,
  `colt/omitted_proofs.tex`): `donsker_varadhan_lower`, `donsker_varadhan_lower_toReal`,
  `klDiv_eq_top_of_not_ac`, `klInf_ge_integral_log_of_supp_Icc`,
  `klInf_ge_quadratic_of_supp_Icc`.
* `sec:beyond-bounded` and `prop:KLinf-degenerate` (`colt/appendix_lil_kl_inf.tex`,
  `colt/omitted_proofs.tex`): `klInfReal`, `klInfReal_eq_zero`, `klInfEnv`, `envelopeEvent`,
  `lilEnvRatio`, `klInf_eq_top_of_gt`, `klInf_ge_quadratic_of_supp_Icc'`.
* `sec:env-tightness` and `lem:sprinkling-upper` (`colt/additional_cases.tex`):
  `sprinklingMeasure`, `sprinklingWeight_mem_Ioo`, `isProbabilityMeasure_sprinklingMeasure`,
  `sprinklingMeasure_compl_Icc_eq_zero`, `integral_id_sprinklingMeasure`,
  `klDiv_sprinklingMeasure_le`, `klInf_le_sprinkling`,
  `klDiv_sprinklingMeasure_eq_of_measure_singleton_eq_zero`, `tendsto_neg_log_one_sub_div`,
  `neg_log_one_sub_le_two_mul`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05259

/-! ### 1-Indexed Empirical Measure, Mean, Variance, Deficit, and Strong Law -/

section Empirical

private lemma sum_range_add_one_eq_sum_Icc {M : Type*} [AddCommMonoid M] (t : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range t, g (j + 1) = ∑ i ∈ Finset.Icc 1 t, g i := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma sum_fin_add_one_eq_sum_Icc {M : Type*} [AddCommMonoid M] (t : ℕ) (g : ℕ → M) :
    ∑ j : Fin t, g (j.val + 1) = ∑ i ∈ Finset.Icc 1 t, g i :=
  (Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1)) t).trans (sum_range_add_one_eq_sum_Icc t g)

/-- The 1-indexed empirical measure
$\widehat{P}_t(\omega) = t^{-1} \sum_{i=1}^t \delta_{X_i(\omega)}$ of the first $t$ observations
$X_1(\omega), \dots, X_t(\omega)$, defined via `TauCeti.Probability.empiricalFiniteMeasure` over
`Fin t` (taking value `0` at `t = 0`). -/
noncomputable def empiricalMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Measure ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun j : Fin t ↦ X (j.val + 1) ω) : Measure ℝ)

/-- Definitional unfolding of `empiricalMeasure` in terms of `empiricalFiniteMeasure`. -/
theorem empiricalMeasure_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalMeasure X t ω =
      (TauCeti.Probability.empiricalFiniteMeasure (fun j : Fin t ↦ X (j.val + 1) ω) : Measure ℝ) :=
  by rfl

@[simp, grind =]
theorem empiricalMeasure_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalMeasure X 0 ω = 0 := by
  simp [empiricalMeasure]

/-- The 1-indexed empirical measure equals $t^{-1} \sum_{i=1}^t \delta_{X_i(\omega)}$
(taking value `0` when `t = 0`). -/
theorem empiricalMeasure_eq_sum_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalMeasure X t ω = (t : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc 1 t, Measure.dirac (X i ω) := by
  rw [empiricalMeasure, TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
    ← Finset.smul_sum]
  exact congrArg ((t : ℝ≥0∞)⁻¹ • ·)
    (sum_fin_add_one_eq_sum_Icc t fun i ↦ Measure.dirac (X i ω))

/-- Evaluation of `empiricalMeasure` on a measurable set `s`. -/
theorem empiricalMeasure_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) {s : Set ℝ}
    (hs : MeasurableSet s) :
    empiricalMeasure X t ω s =
      (t : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.Icc 1 t, s.indicator (1 : ℝ → ℝ≥0∞) (X i ω) := by
  rw [empiricalMeasure, TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fintype.card_fin]
  exact congrArg ((t : ℝ≥0∞)⁻¹ * ·)
    (sum_fin_add_one_eq_sum_Icc t fun i ↦ s.indicator (1 : ℝ → ℝ≥0∞) (X i ω))

/-- For any nonzero sample size `t`, `empiricalMeasure X t ω` is a probability measure. -/
instance isProbabilityMeasure_empiricalMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) [NeZero t]
    (ω : Ω) : IsProbabilityMeasure (empiricalMeasure X t ω) := by
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne t))
  rw [empiricalMeasure]
  infer_instance

/-- For $1 \le t$, `empiricalMeasure X t ω` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure_of_one_le {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) : IsProbabilityMeasure (empiricalMeasure X t ω) := by
  have : NeZero t := ⟨by omega⟩
  infer_instance

/-- Every real-valued function on `ℝ` is integrable with respect to `empiricalMeasure X t ω`. -/
theorem integrable_empiricalMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (f : ℝ → ℝ) :
    Integrable f (empiricalMeasure X t ω) := by
  rw [empiricalMeasure_eq_sum_Icc]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · refine (integrable_finsetSum_measure.mpr fun i _ ↦ integrable_dirac (by simp)).smul_measure ?_
    simp [ht]

/-- Integrating any real-valued function against `empiricalMeasure X t ω` computes the empirical
average over $i \in \{1, \dots, t\}$. -/
theorem integral_empiricalMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (f : ℝ → ℝ) :
    ∫ x, f x ∂(empiricalMeasure X t ω) = (t : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 t, f (X i ω) := by
  rw [empiricalMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, smul_eq_mul]
  exact congrArg ((t : ℝ)⁻¹ * ·) (sum_fin_add_one_eq_sum_Icc t fun i ↦ f (X i ω))

/-- If $X_1(\omega), \dots, X_t(\omega)$ all lie in $[a, b]$, then `empiricalMeasure X t ω`
assigns zero mass to the complement of $[a, b]$. -/
theorem empiricalMeasure_compl_Icc_eq_zero {Ω : Type*} {X : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} {a b : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ t → X i ω ∈ Set.Icc a b) :
    empiricalMeasure X t ω (Set.Icc a b)ᶜ = 0 := by
  rw [empiricalMeasure_apply X t ω isClosed_Icc.measurableSet.compl]
  suffices ∑ i ∈ Finset.Icc 1 t, (Set.Icc a b)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (X i ω) = 0 by
    simp [this]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact Set.indicator_of_notMem (not_notMem.mpr (h i hi.1 hi.2)) _

/-- The 1-indexed empirical mean $\widehat{\mu}_t(\omega) = \int x\,d\widehat{P}_t(\omega)(x)$. -/
noncomputable def empiricalMean {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∫ x, x ∂(empiricalMeasure X t ω)

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalMean X t ω = ∫ x, x ∂(empiricalMeasure X t ω) := by
  rfl

@[simp, grind =]
theorem empiricalMean_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalMean X 0 ω = 0 := by
  simp [empiricalMean]

/-- The empirical mean equals $t^{-1} \sum_{i=1}^t X_i(\omega)$. -/
theorem empiricalMean_eq_sum_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalMean X t ω = (t : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 t, X i ω :=
  integral_empiricalMeasure X t ω id

/-- Expression of `empiricalMean` as a `Finset.range t` average of $j \mapsto X_{j+1}(\omega)$. -/
theorem empiricalMean_eq_sum_range {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalMean X t ω = (∑ j ∈ Finset.range t, X (j + 1) ω) / (t : ℝ) := by
  rw [empiricalMean_eq_sum_Icc, ← sum_range_add_one_eq_sum_Icc, div_eq_inv_mul]

/-- If $1 \le t$ and $X_1(\omega), \dots, X_t(\omega) \in [a, b]$, then
$\widehat{\mu}_t(\omega) \in [a, b]$. -/
theorem empiricalMean_mem_Icc {Ω : Type*} {X : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} {a b : ℝ}
    (ht : 1 ≤ t) (h : ∀ i, 1 ≤ i → i ≤ t → X i ω ∈ Set.Icc a b) :
    empiricalMean X t ω ∈ Set.Icc a b := by
  rw [empiricalMean_eq_sum_Icc]
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hcard : ((Finset.Icc 1 t).card : ℝ) = t := by
    rw [Nat.card_Icc]
    have : t + 1 - 1 = t := by omega
    exact_mod_cast this
  constructor
  · refine (le_inv_mul_iff₀ htpos).mpr ?_
    calc (t : ℝ) * a = ∑ _i ∈ Finset.Icc 1 t, a := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ i ∈ Finset.Icc 1 t, X i ω :=
          Finset.sum_le_sum fun i hi ↦ (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1
  · refine (inv_mul_le_iff₀ htpos).mpr ?_
    calc ∑ i ∈ Finset.Icc 1 t, X i ω ≤ ∑ _i ∈ Finset.Icc 1 t, b :=
          Finset.sum_le_sum fun i hi ↦ (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2
      _ = (t : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The 1-indexed empirical variance
$\widehat{\sigma}_t^2(\omega) = \int (x - \widehat{\mu}_t(\omega))^2\,d\widehat{P}_t(\omega)(x)$. -/
noncomputable def empiricalVar {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∫ x, (x - empiricalMean X t ω) ^ 2 ∂(empiricalMeasure X t ω)

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalVar X t ω = ∫ x, (x - empiricalMean X t ω) ^ 2 ∂(empiricalMeasure X t ω) := by
  rfl

@[simp, grind =]
theorem empiricalVar_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalVar X 0 ω = 0 := by
  simp [empiricalVar]

/-- The empirical variance equals
$t^{-1} \sum_{i=1}^t (X_i(\omega) - \widehat{\mu}_t(\omega))^2$. -/
theorem empiricalVar_eq_sum_Icc {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    empiricalVar X t ω = (t : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 t, (X i ω - empiricalMean X t ω) ^ 2 :=
  integral_empiricalMeasure X t ω (fun x ↦ (x - empiricalMean X t ω) ^ 2)

/-- The empirical variance is nonnegative. -/
theorem empiricalVar_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ empiricalVar X t ω :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Second-moment decomposition of the empirical variance for $t \ge 1$:
$\widehat{\sigma}_t^2 = \int x^2\,d\widehat{P}_t(x) - \widehat{\mu}_t^2$. -/
theorem empiricalVar_eq_integral_sq_sub_sq {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) :
    empiricalVar X t ω =
      (∫ x, x ^ 2 ∂(empiricalMeasure X t ω)) - (empiricalMean X t ω) ^ 2 := by
  have : IsProbabilityMeasure (empiricalMeasure X t ω) :=
    isProbabilityMeasure_empiricalMeasure_of_one_le X ht ω
  set μt := empiricalMean X t ω
  have h1 := integrable_empiricalMeasure X t ω (fun x : ℝ ↦ x ^ 2)
  have h2 := integrable_empiricalMeasure X t ω (fun x : ℝ ↦ 2 * μt * x)
  have h12 : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * μt * x) (empiricalMeasure X t ω) := h1.sub h2
  have hexp : (fun x : ℝ ↦ (x - μt) ^ 2) = fun x ↦ (x ^ 2 - 2 * μt * x) + μt ^ 2 := by
    ext x; ring
  rw [empiricalVar_def, hexp, integral_add h12 (integrable_empiricalMeasure X t ω _),
    integral_sub h1 h2, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change (∫ x, x ^ 2 ∂empiricalMeasure X t ω) - 2 * μt * μt + μt ^ 2 =
    (∫ x, x ^ 2 ∂empiricalMeasure X t ω) - μt ^ 2
  ring

/-- The one-sided empirical mean deficit
$\Delta_t(\omega) = \max(0, \mu - \widehat{\mu}_t(\omega))$. -/
noncomputable def meanDeficit {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  max 0 (μ - empiricalMean X t ω)

/-- Definitional unfolding of `meanDeficit`. -/
theorem meanDeficit_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    meanDeficit X μ t ω = max 0 (μ - empiricalMean X t ω) := by rfl

@[simp]
theorem meanDeficit_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ meanDeficit X μ t ω := le_max_left 0 _

theorem meanDeficit_eq_zero_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    meanDeficit X μ t ω = 0 ↔ μ ≤ empiricalMean X t ω := by
  rw [meanDeficit_def, max_eq_left_iff, sub_nonpos]

theorem meanDeficit_pos_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    0 < meanDeficit X μ t ω ↔ empiricalMean X t ω < μ := by
  rw [meanDeficit_def, lt_max_iff]; simp [sub_pos]

theorem meanDeficit_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {μ : ℝ} {t : ℕ} {ω : Ω}
    (h : empiricalMean X t ω < μ) :
    meanDeficit X μ t ω = μ - empiricalMean X t ω :=
  max_eq_right (sub_pos.mpr h).le

theorem meanDeficit_le_abs {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    meanDeficit X μ t ω ≤ |empiricalMean X t ω - μ| := by
  rw [meanDeficit_def, abs_sub_comm]; exact max_le (abs_nonneg _) (le_abs_self _)

/-- Strong law of large numbers for the 1-indexed empirical mean under pairwise independence. -/
theorem tendsto_empiricalMean_ae_of_pairwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 1) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i : ℕ ↦ X (i + 1)))
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ empiricalMean X t ω) atTop (𝓝 (P[X 1])) :=
  (ProbabilityTheory.strong_law_ae_real (fun j : ℕ ↦ X (j + 1)) hint hindep hident).mono fun _ hω ↦
    by simpa only [← empiricalMean_eq_sum_range] using hω

/-- Strong law of large numbers for the 1-indexed empirical mean of i.i.d. integrable
observations. -/
theorem tendsto_empiricalMean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 1) P)
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ empiricalMean X t ω) atTop (𝓝 (P[X 1])) :=
  tendsto_empiricalMean_ae_of_pairwise hint (fun _ _ hij ↦ hindep.indepFun hij) hident

/-- Under the strong law of large numbers, the empirical mean deficit at the true mean converges
almost surely to $0$. -/
theorem tendsto_meanDeficit_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 1) P)
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ meanDeficit X (P[X 1]) t ω) atTop (𝓝 0) := by
  filter_upwards [tendsto_empiricalMean_ae hint hindep hident] with ω hω
  have hsub : Tendsto (fun t : ℕ ↦ P[X 1] - empiricalMean X t ω) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := P[X 1])).sub hω
  simpa only [meanDeficit_def, max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub

/-- Strong law of large numbers for the 1-indexed empirical variance under pairwise independence
and finite second moment. -/
theorem tendsto_empiricalVar_ae_of_pairwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmem : MemLp (X 1) 2 P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i : ℕ ↦ X (i + 1)))
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ empiricalVar X t ω) atTop (𝓝 Var[X 1; P]) := by
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  have hmean := tendsto_empiricalMean_ae_of_pairwise (hmem.integrable one_le_two) hindep hident
  have hmean2 := ProbabilityTheory.strong_law_ae_real (fun j ω ↦ (X (j + 1) ω) ^ 2)
    hmem.integrable_sq (fun i j hij ↦ (hindep hij).comp hsq_meas hsq_meas)
    (fun i ↦ (hident i).comp hsq_meas)
  filter_upwards [hmean, hmean2] with ω hω1 hω2
  rw [ProbabilityTheory.variance_eq_sub hmem]
  have hω2' : Tendsto (fun t : ℕ ↦ ∫ x, x ^ 2 ∂(empiricalMeasure X t ω))
      atTop (𝓝 (∫ ω', (X 1 ω') ^ 2 ∂P)) :=
    hω2.congr fun t ↦ by
      rw [integral_empiricalMeasure, ← sum_range_add_one_eq_sum_Icc, div_eq_inv_mul]
  have hdiff : Tendsto
      (fun t : ℕ ↦ (∫ x, x ^ 2 ∂(empiricalMeasure X t ω)) - (empiricalMean X t ω) ^ 2)
      atTop (𝓝 ((∫ ω', (X 1 ω') ^ 2 ∂P) - (P[X 1]) ^ 2)) := by
    simpa [Pi.pow_apply] using hω2'.sub (hω1.pow 2)
  exact hdiff.congr' ((eventually_ge_atTop 1).mono fun t ht ↦
    (empiricalVar_eq_integral_sq_sub_sq X ht ω).symm)

/-- Strong law of large numbers for the 1-indexed empirical variance of i.i.d. square-integrable
observations. -/
theorem tendsto_empiricalVar_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmem : MemLp (X 1) 2 P)
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ empiricalVar X t ω) atTop (𝓝 Var[X 1; P]) :=
  tendsto_empiricalVar_ae_of_pairwise hmem (fun _ _ hij ↦ hindep.indepFun hij) hident

end Empirical

/-! ### Constrained and Unconstrained $\mathrm{KL}_{\inf}$ Functionals, Envelopes, and Ratios -/

section KLInfFunctionals

/-- Any measurable function bounded on $[a, b]$ is integrable with respect to a finite measure
supported on $[a, b]$. -/
private lemma integrable_of_bounded_on_Icc {a b : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_iff.mpr hsupp).mono fun x hx ↦ Real.norm_eq_abs _ ▸ hC x hx)

/-- Every finite measure supported on $[a, b]$ integrates the identity function on $\mathbb{R}$. -/
theorem integrable_id_of_supp_Icc {a b : ℝ} {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc a b)ᶜ = 0) : Integrable (id : ℝ → ℝ) Q := by
  refine integrable_of_bounded_on_Icc hsupp measurable_id (C := max |a| |b|) fun x hx ↦ ?_
  rw [id_eq, abs_le]
  have h1 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
  have h2 : -|a| ≤ x := (neg_abs_le a).trans hx.1
  have h3 : x ≤ max |a| |b| := hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  exact ⟨h1.trans h2, h3⟩

/-- If a probability measure $Q$ is supported on $[a, b]$, then $a \le b$ and the mean of $Q$ lies
in $[a, b]$. -/
theorem integral_mem_Icc_of_supp_Icc {a b : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc a b)ᶜ = 0) : (∫ x, x ∂Q) ∈ Set.Icc a b ∧ a ≤ b := by
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have hempty : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hlt
    rw [hempty, Set.compl_empty] at hsupp
    exact absurd hsupp (by simp)
  have hint : Integrable (fun x : ℝ ↦ x) Q := integrable_id_of_supp_Icc hsupp
  have hae : ∀ᵐ x ∂Q, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  refine ⟨⟨?_, ?_⟩, hab⟩
  · have hle : ∫ _ : ℝ, a ∂Q ≤ ∫ x, x ∂Q :=
      integral_mono_ae (integrable_const a) hint (hae.mono fun _ hx ↦ hx.1)
    simpa using hle
  · have hle : ∫ x, x ∂Q ≤ ∫ _ : ℝ, b ∂Q :=
      integral_mono_ae hint (integrable_const b) (hae.mono fun _ hx ↦ hx.2)
    simpa using hle

/-- The compactly constrained one-sided Kullback–Leibler projection functional
$\mathrm{KL}_{\inf}(\nu, m) = \inf\{\mathrm{KL}(\nu \| Q) : Q \in \mathcal{P}([a, b]),\,
\int x\,dQ(x) \ge m\}$. -/
noncomputable def klInf (a b : ℝ) (ν : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (_ : Q (Set.Icc a b)ᶜ = 0)
    (_ : m ≤ ∫ x, x ∂Q), InformationTheory.klDiv ν Q

/-- Definitional unfolding of `klInf`. -/
theorem klInf_def (a b : ℝ) (ν : Measure ℝ) (m : ℝ) :
    klInf a b ν m =
      ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (_ : Q (Set.Icc a b)ᶜ = 0)
        (_ : m ≤ ∫ x, x ∂Q), InformationTheory.klDiv ν Q := by
  rfl

/-- Any probability measure $Q$ supported on $[a, b]$ with mean at least $m$ upper-bounds
`klInf a b ν m` by `klDiv ν Q`. -/
theorem klInf_le_of_feasible {a b : ℝ} {ν Q : Measure ℝ} {m : ℝ} [IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc a b)ᶜ = 0) (hmean : m ≤ ∫ x, x ∂Q) :
    klInf a b ν m ≤ InformationTheory.klDiv ν Q :=
  iInf_le_of_le Q <| iInf_le_of_le ‹_› <| iInf_le_of_le hsupp <| iInf_le _ hmean

theorem le_klInf_iff {a b : ℝ} {ν : Measure ℝ} {m : ℝ} {c : ℝ≥0∞} :
    c ≤ klInf a b ν m ↔
      ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → Q (Set.Icc a b)ᶜ = 0 → m ≤ ∫ x, x ∂Q →
        c ≤ InformationTheory.klDiv ν Q := by
  simp only [klInf, le_iInf_iff]

/-- If $\nu$ is itself a probability measure supported on $[a, b]$ with mean at least $m$, then
$\mathrm{KL}_{\inf}(\nu, m) = 0$. -/
theorem klInf_eq_zero_of_le_integral {a b : ℝ} {ν : Measure ℝ} {m : ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) (hm : m ≤ ∫ x, x ∂ν) :
    klInf a b ν m = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using klInf_le_of_feasible (ν := ν) hsupp hm)

/-- If the target mean $m$ strictly exceeds the right endpoint $b$, no probability measure supported
on $[a, b]$ can have mean at least $m$, so $\mathrm{KL}_{\inf}(\nu, m) = \infty$. -/
theorem klInf_eq_top_of_gt {a b : ℝ} (ν : Measure ℝ) {m : ℝ} (hbm : b < m) :
    klInf a b ν m = ⊤ := by
  rw [eq_top_iff, le_klInf_iff]
  intro Q hQprob hQsupp hQmean
  let _ := hQprob
  have hQb : ∫ x, x ∂Q ≤ b := (integral_mem_Icc_of_supp_Icc hQsupp).1.2
  linarith

/-- Enlarging the support interval $[a, b] \subseteq [a', b']$ can only decrease `klInf`. -/
theorem klInf_anti_Icc {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (ν : Measure ℝ) (m : ℝ) :
    klInf a' b' ν m ≤ klInf a b ν m := by
  rw [le_klInf_iff]
  intro Q hQprob hQsupp hQmean
  let _ := hQprob
  have hsupp' : Q (Set.Icc a' b')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc ha hb)) hQsupp
  exact klInf_le_of_feasible hsupp' hQmean

/-- The unconstrained one-sided Kullback–Leibler projection functional on $\mathbb{R}$:
$\mathrm{KL}_{\inf}^{\mathbb{R}}(\nu, m) = \inf\{\mathrm{KL}(\nu \| Q) :
Q \in \mathcal{P}(\mathbb{R}),\, \int |x|\,dQ(x) < \infty,\, \int x\,dQ(x) \ge m\}$.
The explicit `Integrable id Q` guard excludes unintegrable measures where Bochner integration
defaults to `0`. -/
noncomputable def klInfReal (ν : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (_ : Integrable id Q)
    (_ : m ≤ ∫ x, x ∂Q), InformationTheory.klDiv ν Q

/-- Definitional unfolding of `klInfReal`. -/
theorem klInfReal_def (ν : Measure ℝ) (m : ℝ) :
    klInfReal ν m =
      ⨅ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (_ : Integrable id Q)
        (_ : m ≤ ∫ x, x ∂Q), InformationTheory.klDiv ν Q := by
  rfl

/-- Any integrable probability measure $Q$ on $\mathbb{R}$ with mean at least $m$ upper-bounds
`klInfReal ν m` by `klDiv ν Q`. -/
theorem klInfReal_le_of_feasible {ν Q : Measure ℝ} {m : ℝ} [IsProbabilityMeasure Q]
    (hint : Integrable id Q) (hmean : m ≤ ∫ x, x ∂Q) :
    klInfReal ν m ≤ InformationTheory.klDiv ν Q :=
  iInf_le_of_le Q <| iInf_le_of_le ‹_› <| iInf_le_of_le hint <| iInf_le _ hmean

theorem le_klInfReal_iff {ν : Measure ℝ} {m : ℝ} {c : ℝ≥0∞} :
    c ≤ klInfReal ν m ↔
      ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → Integrable id Q → m ≤ ∫ x, x ∂Q →
        c ≤ InformationTheory.klDiv ν Q := by
  simp only [klInfReal, le_iInf_iff]

/-- Unconstrained `klInfReal` is bounded above by any compactly constrained `klInf`. -/
theorem klInfReal_le_klInf (a b : ℝ) (ν : Measure ℝ) (m : ℝ) :
    klInfReal ν m ≤ klInf a b ν m := by
  rw [le_klInf_iff]
  intro Q hQprob hQsupp hQmean
  let _ := hQprob
  exact klInfReal_le_of_feasible (integrable_id_of_supp_Icc hQsupp) hQmean

/-- If $\nu$ is an integrable probability measure on $\mathbb{R}$ with mean at least $m$, then
$\mathrm{KL}_{\inf}^{\mathbb{R}}(\nu, m) = 0$. -/
theorem klInfReal_eq_zero_of_le_integral {ν : Measure ℝ} {m : ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (hm : m ≤ ∫ x, x ∂ν) :
    klInfReal ν m = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using klInfReal_le_of_feasible (ν := ν) hint hm)

/-- The time-$t$ envelope-constrained projection functional
$\mathrm{KL}_{\inf}^{(t)}(\nu, m) = \mathrm{KL}_{\inf}([-B_t, B_t], \nu, m)$. -/
noncomputable def klInfEnv (B : ℕ → ℝ) (t : ℕ) (ν : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  klInf (-B t) (B t) ν m

/-- Definitional unfolding of `klInfEnv`. -/
theorem klInfEnv_def (B : ℕ → ℝ) (t : ℕ) (ν : Measure ℝ) (m : ℝ) :
    klInfEnv B t ν m = klInf (-B t) (B t) ν m := by
  rfl

theorem klInfEnv_eq_zero_of_le_integral {B : ℕ → ℝ} {t : ℕ} {ν : Measure ℝ} {m : ℝ}
    [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc (-B t) (B t))ᶜ = 0) (hm : m ≤ ∫ x, x ∂ν) :
    klInfEnv B t ν m = 0 :=
  klInf_eq_zero_of_le_integral hsupp hm

theorem klInfEnv_eq_top_of_gt (B : ℕ → ℝ) (t : ℕ) (ν : Measure ℝ) {m : ℝ} (hBm : B t < m) :
    klInfEnv B t ν m = ⊤ :=
  klInf_eq_top_of_gt ν hBm

/-- The almost-sure sample-envelope event
$\mathcal{E}_B = \{\omega : \exists T \in \mathbb{N},\, \forall t \ge T,\,
\forall i \in \{1, \dots, t\},\, |X_i(\omega)| \le B_t\}$. -/
def envelopeEvent {Ω : Type*} (B : ℕ → ℝ) (X : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ T : ℕ, ∀ t ≥ T, ∀ i, 1 ≤ i → i ≤ t → |X i ω| ≤ B t}

/-- Definitional unfolding of `envelopeEvent`. -/
theorem envelopeEvent_def {Ω : Type*} (B : ℕ → ℝ) (X : ℕ → Ω → ℝ) :
    envelopeEvent B X = {ω | ∃ T : ℕ, ∀ t ≥ T, ∀ i, 1 ≤ i → i ≤ t → |X i ω| ≤ B t} := by
  rfl

@[simp, grind =]
theorem mem_envelopeEvent_iff {Ω : Type*} {B : ℕ → ℝ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    ω ∈ envelopeEvent B X ↔ ∃ T : ℕ, ∀ t ≥ T, ∀ i, 1 ≤ i → i ≤ t → |X i ω| ≤ B t :=
  Iff.rfl

/-- Iterated-logarithm normalized empirical $\mathrm{KL}_{\inf}$ ratio on $[a, b]$:
$(t / \log\log t) \cdot \mathrm{KL}_{\inf}(\widehat{P}_t(\omega), \mu)$ in `ℝ≥0∞`. -/
noncomputable def lilRatio {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) * klInf a b (empiricalMeasure X t ω) μ

/-- Definitional unfolding of `lilRatio`. -/
theorem lilRatio_def {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    lilRatio a b X μ t ω =
      ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
        klInf a b (empiricalMeasure X t ω) μ := by
  rfl

/-- Iterated-logarithm normalized time-varying envelope $\mathrm{KL}_{\inf}^{(t)}$ ratio:
$(t / \log\log t) \cdot \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t(\omega), \mu)$ in `ℝ≥0∞`. -/
noncomputable def lilEnvRatio {Ω : Type*} (B : ℕ → ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
    klInfEnv B t (empiricalMeasure X t ω) μ

/-- Definitional unfolding of `lilEnvRatio`. -/
theorem lilEnvRatio_def {Ω : Type*} (B : ℕ → ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    lilEnvRatio B X μ t ω =
      ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
        klInfEnv B t (empiricalMeasure X t ω) μ := by
  rfl

theorem lilEnvRatio_eq_lilRatio {Ω : Type*} (B : ℕ → ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ) (t : ℕ) (ω : Ω) :
    lilEnvRatio B X μ t ω = lilRatio (-B t) (B t) X μ t ω := by
  rfl

end KLInfFunctionals

/-! ### Uniform Taylor Bounds and Donsker–Varadhan Variational Inequality -/

section TaylorAndVariational

/-- Uniform third-order Taylor upper bound on $-\log(1 + u)$: for every $r \in (0, 1)$ and
$u \in [-r, r]$,
$-\log(1 + u) \le -u + u^2 / 2 + |u|^3 / (3 (1 - r)^3)$. -/
theorem neg_log_one_add_le {r u : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Icc (-r) r) :
    -Real.log (1 + u) ≤ -u + u ^ 2 / 2 + |u| ^ 3 / (3 * (1 - r) ^ 3) := by
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  rcases le_total 0 u with hu0 | hu0
  · let g : ℝ → ℝ := fun t ↦ -t + t ^ 2 / 2 + Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id' t).neg
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹) t := by
        simpa using ((hasDerivAt_id' t).const_add 1).log ht1
      have hsum : HasDerivAt g (-1 + t + (1 + t)⁻¹) t := (hd1.add hd2).add hd3
      convert hsum using 1; field_simp [ht1]; ring
    have hmono : MonotoneOn g (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hderiv t (interior_subset ht)).deriv]
          exact div_nonneg (sq_nonneg t) (by linarith [(interior_subset ht).1])
    have hg0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [g, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one] at hg0
    have hrem : 0 ≤ |u| ^ 3 / (3 * (1 - r) ^ 3) := by positivity
    linarith
  · set v := -u
    have hv0 : 0 ≤ v := neg_nonneg.mpr hu0
    let k : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2 + t ^ 3 / (3 * (1 - r) ^ 3) + Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.Icc 0 v,
        HasDerivAt k (t ^ 2 / (1 - r) ^ 3 - t ^ 2 / (1 - t)) t := fun t ht ↦ by
      have ht1 : 0 < 1 - t := by linarith [ht.2, hu.1]
      have hne2 : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 hr1.ne'
      have hd1a : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / (3 * (1 - r) ^ 3))
          (t ^ 2 / (1 - r) ^ 3) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 * (1 - r) ^ 3) using 1
        push_cast; field_simp [hne2]
      have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
        ((hasDerivAt_id' t).const_sub (1 : ℝ)).log ht1.ne'
      have hsum : HasDerivAt k (1 + t + t ^ 2 / (1 - r) ^ 3 + -1 / (1 - t)) t :=
        (((hasDerivAt_id' t).add hd1a).add hd2).add hd3
      convert hsum using 1
      have hne1 : 1 - t ≠ 0 := ht1.ne'
      field_simp [hne1, hne2]; ring
    have hmono : MonotoneOn k (Set.Icc 0 v) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' := interior_subset ht
          rw [(hderiv t ht').deriv, sub_nonneg]
          have h1mr_le : (1 - r) ^ 3 ≤ 1 - t := by
            have : 1 - r ≤ 1 := by linarith [hr.1]
            calc (1 - r) ^ 3 = (1 - r) * (1 - r) * (1 - r) := by ring
              _ ≤ 1 * 1 * (1 - r) := by gcongr
              _ ≤ 1 - t := by linarith [ht'.2, hu.1]
          exact div_le_div_of_nonneg_left (sq_nonneg t) (pow_pos hr1 3) h1mr_le
    have hk0 : k 0 ≤ k v := hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    simp only [k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      sub_zero, Real.log_one] at hk0
    have hvu : 1 - v = 1 + u := by ring
    have hv2 : v ^ 2 = u ^ 2 := by simp [v]
    rw [hvu, hv2] at hk0
    rw [abs_of_nonpos hu0]
    linarith

/-- Companion third-order Taylor lower bound on $\log(1 + u)$: for every $r \in (0, 1)$ and
$u \in [-r, r]$,
$u - u^2 / 2 - |u|^3 / (3 (1 - r)^3) \le \log(1 + u)$. -/
theorem log_one_add_ge {r u : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Icc (-r) r) :
    u - u ^ 2 / 2 - |u| ^ 3 / (3 * (1 - r) ^ 3) ≤ Real.log (1 + u) := by
  linarith [neg_log_one_add_le hr hu]

/-- Donsker–Varadhan variational lower bound for probability measures: for any bounded measurable
function $\varphi : \Omega \to \mathbb{R}$,
$\mathrm{ofReal}\!\left(\int \varphi\,d\nu - \log\int e^{\varphi}\,dQ\right)
\le \mathrm{KL}(\nu \| Q)$. -/
theorem donsker_varadhan_lower {Ω : Type*} [MeasurableSpace Ω] (ν Q : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] {φ : Ω → ℝ} (hφ : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ ω, |φ ω| ≤ C) :
    ENNReal.ofReal ((∫ ω, φ ω ∂ν) - Real.log (∫ ω, Real.exp (φ ω) ∂Q)) ≤
      InformationTheory.klDiv ν Q := by
  obtain ⟨C, hC⟩ := hbdd
  have hf : Integrable φ ν :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hC ω)
  have hef : Integrable (fun ω ↦ Real.exp (φ ω)) Q :=
    Integrable.of_bound hφ.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_of_abs_le (hC ω)))
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef

/-- Real-valued Donsker–Varadhan variational lower bound when $\mathrm{KL}(\nu \| Q) < \infty$. -/
theorem donsker_varadhan_lower_toReal {Ω : Type*} [MeasurableSpace Ω] (ν Q : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] {φ : Ω → ℝ} (hφ : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ ω, |φ ω| ≤ C) (hfin : InformationTheory.klDiv ν Q ≠ ⊤) :
    (∫ ω, φ ω ∂ν) - Real.log (∫ ω, Real.exp (φ ω) ∂Q) ≤
      (InformationTheory.klDiv ν Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (donsker_varadhan_lower ν Q hφ hbdd)

/-- When $\nu$ is not absolutely continuous with respect to $Q$, the Kullback–Leibler divergence
$\mathrm{KL}(\nu \| Q)$ equals $\infty$. -/
theorem klDiv_eq_top_of_not_ac {Ω : Type*} [MeasurableSpace Ω] (ν Q : Measure Ω)
    (h : ¬ ν ≪ Q) : InformationTheory.klDiv ν Q = ⊤ :=
  InformationTheory.klDiv_of_not_ac h

end TaylorAndVariational

/-! ### Mass-Sprinkling Construction and Unconstrained Degeneracy -/

section SprinklingAndDegeneracy

private noncomputable def diracMixture (ε : ℝ) (ν : Measure ℝ) (M : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • Measure.dirac M

private lemma isProbabilityMeasure_diracMixture {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℝ) :
    IsProbabilityMeasure (diracMixture ε ν M) := by
  refine ⟨?_⟩
  rw [diracMixture, add_apply, smul_apply, smul_apply]
  simp only [smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_pos.mpr hε.2).le hε.1.le]
  simp

private lemma integrable_id_diracMixture {ε : ℝ} (ν : Measure ℝ) (hint : Integrable id ν)
    (M : ℝ) : Integrable id (diracMixture ε ν M) := by
  rw [diracMixture]
  refine (hint.smul_measure ENNReal.ofReal_ne_top).add_measure ?_
  have hd : Integrable (id : ℝ → ℝ) (Measure.dirac M) :=
    integrable_dirac (by simp [eNorm_lt_top])
  exact hd.smul_measure ENNReal.ofReal_ne_top

private lemma integral_id_diracMixture {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure ℝ)
    (hint : Integrable id ν) (M : ℝ) :
    ∫ x, x ∂(diracMixture ε ν M) = (1 - ε) * (∫ x, x ∂ν) + ε * M := by
  have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 - ε) • ν) :=
    hint.smul_measure ENNReal.ofReal_ne_top
  have hd : Integrable (fun x : ℝ ↦ x) (Measure.dirac M) :=
    integrable_dirac (by simp [eNorm_lt_top])
  have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal ε • Measure.dirac M) :=
    hd.smul_measure ENNReal.ofReal_ne_top
  rw [diracMixture, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_pos.mpr hε.2).le,
    ENNReal.toReal_ofReal hε.1.le]

/-- Explicit Radon–Nikodym density of $\nu$ with respect to
$(1 - \varepsilon)\nu + \varepsilon \delta_M$: equal to $(1 - \varepsilon)^{-1}$ off $\{M\}$ and
to $\nu(\{M\}) / Q(\{M\})$ at $M$. -/
private lemma withDensity_diracMixture_eq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (M : ℝ) :
    (diracMixture ε ν M).withDensity
        (fun x ↦ if x = M then ν {M} / (diracMixture ε ν M) {M}
          else (ENNReal.ofReal (1 - ε))⁻¹) = ν := by
  set Q := diracMixture ε ν M
  set c := ENNReal.ofReal (1 - ε)
  set d := ENNReal.ofReal ε
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hε.2)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd0 : d ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hε.1
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_diracMixture hε ν M
  have hQM0 : Q {M} ≠ 0 := by
    have hle : d ≤ Q {M} := by simp [Q, diracMixture, d]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hd0) hle)
  have hQMtop : Q {M} ≠ ⊤ := measure_ne_top Q {M}
  set f : ℝ → ℝ≥0∞ := fun x ↦ if x = M then ν {M} / Q {M} else c⁻¹
  have hoff : ∀ {T : Set ℝ}, MeasurableSet T → M ∉ T → Q.withDensity f T = ν T := by
    intro T hT hMT
    rw [withDensity_apply f hT]
    have hcongr : ∀ x ∈ T, f x = c⁻¹ := fun x hx ↦ by
      have hxM : x ≠ M := fun h ↦ hMT (h ▸ hx)
      simp [f, hxM]
    rw [setLIntegral_congr_fun hT hcongr, setLIntegral_const]
    have hQT : Q T = c * ν T := by
      simp [Q, diracMixture, c, Measure.dirac_apply' M hT, Set.indicator_of_notMem hMT]
    rw [hQT, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  ext S hS
  by_cases hMS : M ∈ S
  · have hdiff_meas : MeasurableSet (S \ {M}) := hS.diff (measurableSet_singleton M)
    have hunion : S \ {M} ∪ {M} = S := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hMS)
    have hdisj : Disjoint (S \ {M}) {M} := Set.disjoint_sdiff_left
    rw [← hunion, measure_union hdisj (measurableSet_singleton M),
      measure_union hdisj (measurableSet_singleton M), hoff hdiff_meas (by simp)]
    congr 1
    rw [withDensity_apply f (measurableSet_singleton M)]
    have hcongr : ∀ x ∈ ({M} : Set ℝ), f x = ν {M} / Q {M} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      simp [f, hx]
    rw [setLIntegral_congr_fun (measurableSet_singleton M) hcongr, setLIntegral_const,
      ENNReal.div_mul_cancel hQM0 hQMtop]
  · exact hoff hS hMS

private lemma ac_and_rnDeriv_diracMixture {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (M : ℝ) :
    ν ≪ diracMixture ε ν M ∧
      ν.rnDeriv (diracMixture ε ν M) =ᵐ[ν]
        fun x ↦ if x = M then ν {M} / (diracMixture ε ν M) {M}
          else (ENNReal.ofReal (1 - ε))⁻¹ := by
  set Q := diracMixture ε ν M
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_diracMixture hε ν M
  set f : ℝ → ℝ≥0∞ := fun x ↦ if x = M then ν {M} / Q {M} else (ENNReal.ofReal (1 - ε))⁻¹
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton M) measurable_const measurable_const
  have hwd : Q.withDensity f = ν := withDensity_diracMixture_eq hε ν M
  have hac : ν ≪ Q := hwd ▸ withDensity_absolutelyContinuous Q f
  exact ⟨hac, hac.ae_le (hwd ▸ Measure.rnDeriv_withDensity Q hf)⟩

private lemma klDiv_diracMixture_eq_of_singleton_zero {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {M : ℝ} (hνM : ν {M} = 0) :
    InformationTheory.klDiv ν (diracMixture ε ν M) = ENNReal.ofReal (-Real.log (1 - ε)) := by
  let _ : IsProbabilityMeasure (diracMixture ε ν M) := isProbabilityMeasure_diracMixture hε ν M
  obtain ⟨hac, hrn⟩ := ac_and_rnDeriv_diracMixture hε ν M
  have hcpos : 0 < 1 - ε := sub_pos.mpr hε.2
  have haeM : ∀ᵐ x ∂ν, x ≠ M := by rw [ae_iff]; simpa using hνM
  have hllr : llr ν (diracMixture ε ν M) =ᵐ[ν] fun _ ↦ -Real.log (1 - ε) := by
    filter_upwards [hrn, haeM] with x hx hxM
    simp only [llr, hx, ite_eq_right hxM, ENNReal.toReal_inv, ENNReal.toReal_ofReal hcpos.le,
      Real.log_inv]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac
    ((integrable_congr hllr).mpr (integrable_const _)), integral_congr_ae hllr]
  simp

private lemma klDiv_diracMixture_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (M : ℝ) :
    InformationTheory.klDiv ν (diracMixture ε ν M) ≤ ENNReal.ofReal (-Real.log (1 - ε)) := by
  by_cases hνM : ν {M} = 0
  · exact (klDiv_diracMixture_eq_of_singleton_zero hε ν hνM).le
  · set Q := diracMixture ε ν M
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_diracMixture hε ν M
    obtain ⟨hac, hrn⟩ := ac_and_rnDeriv_diracMixture hε ν M
    have hcpos : 0 < 1 - ε := sub_pos.mpr hε.2
    have hQM0 : Q {M} ≠ 0 := fun h0 ↦ hνM (hac h0)
    have hQMtop : Q {M} ≠ ⊤ := measure_ne_top Q {M}
    set rM := (ν {M} / Q {M}).toReal
    have hrM_pos : 0 < rM := ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨hνM, hQMtop⟩)
      (ENNReal.div_ne_top (measure_ne_top ν {M}) hQM0)
    have hrM_le : rM ≤ (1 - ε)⁻¹ := by
      have hcν_le : ENNReal.ofReal (1 - ε) * ν {M} ≤ Q {M} := by simp [Q, diracMixture]
      have hreal_le : (1 - ε) * (ν {M}).toReal ≤ (Q {M}).toReal := by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le] using
          ENNReal.toReal_mono hQMtop hcν_le
      rw [show rM = (ν {M}).toReal / (Q {M}).toReal from ENNReal.toReal_div (ν {M}) (Q {M}),
        div_le_iff₀ (ENNReal.toReal_pos hQM0 hQMtop)]
      simpa [mul_comm] using (le_inv_mul_iff₀ hcpos).mpr hreal_le
    set g : ℝ → ℝ := fun x ↦ if x = M then Real.log rM else -Real.log (1 - ε)
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_singleton M) measurable_const measurable_const
    have hg_int : Integrable g ν :=
      Integrable.of_bound hg_meas.aestronglyMeasurable
        (max |Real.log rM| |-Real.log (1 - ε)|) (ae_of_all _ fun x ↦ by
          by_cases hx : x = M <;> simp [g, hx])
    have hllr : llr ν Q =ᵐ[ν] g := hrn.mono fun x hx ↦ by
      have hx' : ν.rnDeriv Q x = if x = M then ν {M} / Q {M} else (ENNReal.ofReal (1 - ε))⁻¹ := hx
      by_cases hxM : x = M
      · simp only [llr, hx', g, ite_eq_left hxM, rM]
      · simp only [llr, hx', g, ite_eq_right hxM, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hcpos.le, Real.log_inv]
    have hg_le : ∀ x, g x ≤ -Real.log (1 - ε) := fun x ↦ by
      by_cases hxM : x = M
      · simp only [g, ite_eq_left hxM]
        exact (Real.log_le_log hrM_pos hrM_le).trans_eq (Real.log_inv (1 - ε))
      · simp only [g, ite_eq_right hxM, le_rfl]
    rw [InformationTheory.klDiv_of_ac_of_integrable hac ((integrable_congr hllr).mpr hg_int)]
    simp only [probReal_univ, add_sub_cancel_right]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x, llr ν Q x ∂ν = ∫ x, g x ∂ν := integral_congr_ae hllr
      _ ≤ ∫ _ : ℝ, (-Real.log (1 - ε)) ∂ν := integral_mono hg_int (integrable_const _) hg_le
      _ = -Real.log (1 - ε) := by simp

/-- Degeneracy of unconstrained $\mathrm{KL}_{\inf}$ on $\mathbb{R}$: for any integrable
probability measure $\nu$ on $\mathbb{R}$ and any target mean $m > \int x\,d\nu(x)$,
$\mathrm{KL}_{\inf}^{\mathbb{R}}(\nu, m) = 0$. -/
theorem klInfReal_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] (hint : Integrable id ν)
    {m : ℝ} (hm : ∫ x, x ∂ν < m) : klInfReal ν m = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  set μ_ν := ∫ x, x ∂ν
  set ε : ℝ → ℝ := fun M ↦ (m - μ_ν) / (M - μ_ν)
  have htend_ε : Tendsto ε atTop (𝓝 0) := by
    have hden : Tendsto (fun M : ℝ ↦ M - μ_ν) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-μ_ν) tendsto_id
    simpa [ε, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  have htend : Tendsto (fun M : ℝ ↦ ENNReal.ofReal (-Real.log (1 - ε M))) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (-Real.log (1 - t))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp <|
        (Real.continuousAt_log (by norm_num) |>.comp (continuousAt_const.sub continuousAt_id)).neg
    simpa [Function.comp_def] using hcont.tendsto.comp htend_ε
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_gt_atTop m] with M hM
  have hden : 0 < M - μ_ν := by linarith [hm, hM]
  have hε : ε M ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hm) hden, (div_lt_one hden).mpr (by linarith [hM])⟩
  let _ : IsProbabilityMeasure (diracMixture (ε M) ν M) :=
    isProbabilityMeasure_diracMixture hε ν M
  have hmean : m ≤ ∫ x, x ∂(diracMixture (ε M) ν M) := by
    rw [integral_id_diracMixture hε ν hint M]
    have hden_ne : M - μ_ν ≠ 0 := hden.ne'
    have hid : (1 - ε M) * μ_ν + ε M * M = m := by simp only [ε]; field_simp [hden_ne]; ring
    linarith
  exact (klInfReal_le_of_feasible (integrable_id_diracMixture ν hint M) hmean).trans
    (klDiv_diracMixture_le hε ν M)

/-- Boundary mass-sprinkling measure $Q = (1 - \varepsilon)\nu + \varepsilon \delta_B$ with
$\varepsilon = (m - \int x\,d\nu(x)) / (B - \int x\,d\nu(x))$. -/
noncomputable def sprinklingMeasure (B : ℝ) (ν : Measure ℝ) (m : ℝ) : Measure ℝ :=
  let ε := (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν)
  ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • Measure.dirac B

/-- Definitional unfolding of `sprinklingMeasure`. -/
theorem sprinklingMeasure_def (B : ℝ) (ν : Measure ℝ) (m : ℝ) :
    sprinklingMeasure B ν m =
      ENNReal.ofReal (1 - (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν)) • ν +
        ENNReal.ofReal ((m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν)) • Measure.dirac B := by
  rfl

/-- For $m \in (\int x\,d\nu(x), B)$, the sprinkling weight
$\varepsilon = (m - \int x\,d\nu(x)) / (B - \int x\,d\nu(x))$ lies in $(0, 1)$. -/
theorem sprinklingWeight_mem_Ioo {B : ℝ} {ν : Measure ℝ} {m : ℝ}
    (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) :
    (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < B - ∫ x, x ∂ν := by linarith [hm.1, hm.2]
  exact ⟨div_pos (sub_pos.mpr hm.1) hden, (div_lt_one hden).mpr (by linarith [hm.2])⟩

/-- For $m \in (\int x\,d\nu(x), B)$, `sprinklingMeasure B ν m` is a probability measure. -/
theorem isProbabilityMeasure_sprinklingMeasure {B : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {m : ℝ} (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) :
    IsProbabilityMeasure (sprinklingMeasure B ν m) :=
  isProbabilityMeasure_diracMixture (sprinklingWeight_mem_Ioo hm) ν B

/-- When $B > 0$ and $\nu$ is supported on $[-B, B]$, `sprinklingMeasure B ν m` is supported on
$[-B, B]$. -/
theorem sprinklingMeasure_compl_Icc_eq_zero {B : ℝ} (hB : 0 < B) (ν : Measure ℝ) {m : ℝ}
    (hsupp : ν (Set.Icc (-B) B)ᶜ = 0) :
    sprinklingMeasure B ν m (Set.Icc (-B) B)ᶜ = 0 := by
  have hdirac : (Measure.dirac B) (Set.Icc (-B) B)ᶜ = 0 := by
    rw [Measure.dirac_apply' B isClosed_Icc.measurableSet.compl, Set.indicator_of_notMem]
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]
    intro h; linarith [h (by linarith)]
  simp [sprinklingMeasure_def, hsupp, hdirac]

/-- When $\nu$ is a probability measure supported on $[-B, B]$ and $m \in (\int x\,d\nu(x), B)$,
`sprinklingMeasure B ν m` has mean exactly $m$. -/
theorem integral_id_sprinklingMeasure {B : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (-B) B)ᶜ = 0) {m : ℝ} (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) :
    ∫ x, x ∂(sprinklingMeasure B ν m) = m := by
  change ∫ x, x ∂(diracMixture ((m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν)) ν B) = m
  rw [integral_id_diracMixture (sprinklingWeight_mem_Ioo hm) ν (integrable_id_of_supp_Icc hsupp) B]
  have hden : B - ∫ x, x ∂ν ≠ 0 := by linarith [hm.1, hm.2]
  field_simp [hden]; ring

/-- Upper bound on the Kullback–Leibler divergence of `sprinklingMeasure B ν m`: for
$m \in (\int x\,d\nu(x), B)$,
$\mathrm{KL}(\nu \| Q) \le \mathrm{ofReal}(-\log(1 - \varepsilon))$. -/
theorem klDiv_sprinklingMeasure_le {B : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℝ}
    (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) :
    InformationTheory.klDiv ν (sprinklingMeasure B ν m) ≤
      ENNReal.ofReal (-Real.log (1 - (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν))) :=
  klDiv_diracMixture_le (sprinklingWeight_mem_Ioo hm) ν B

/-- Upper bound on $\mathrm{KL}_{\inf}([-B, B], \nu, m)$ via boundary mass sprinkling at $B$. -/
theorem klInf_le_sprinkling {B : ℝ} (hB : 0 < B) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (-B) B)ᶜ = 0) {m : ℝ} (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) :
    klInf (-B) B ν m ≤
      ENNReal.ofReal (-Real.log (1 - (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν))) := by
  let _ := isProbabilityMeasure_sprinklingMeasure ν hm
  exact (klInf_le_of_feasible (sprinklingMeasure_compl_Icc_eq_zero hB ν hsupp)
    (integral_id_sprinklingMeasure ν hsupp hm).ge).trans (klDiv_sprinklingMeasure_le ν hm)

/-- Exact Kullback–Leibler divergence of `sprinklingMeasure B ν m` when $\nu(\{B\}) = 0$. -/
theorem klDiv_sprinklingMeasure_eq_of_measure_singleton_eq_zero {B : ℝ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {m : ℝ} (hm : m ∈ Set.Ioo (∫ x, x ∂ν) B) (hB0 : ν {B} = 0) :
    InformationTheory.klDiv ν (sprinklingMeasure B ν m) =
      ENNReal.ofReal (-Real.log (1 - (m - ∫ x, x ∂ν) / (B - ∫ x, x ∂ν))) :=
  klDiv_diracMixture_eq_of_singleton_zero (sprinklingWeight_mem_Ioo hm) ν hB0

/-- Right-hand derivative asymptotic $(-\log(1 - \varepsilon)) / \varepsilon \to 1$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_neg_log_one_sub_div :
    Tendsto (fun ε : ℝ ↦ (-Real.log (1 - ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - 0)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)
    convert hlog.neg using 1; norm_num
  refine hd.tendsto_slope_zero_right.congr fun ε ↦ ?_
  simp only [smul_eq_mul, zero_add, sub_zero, Real.log_one, neg_zero]
  ring

/-- Elementary linear upper bound $-\log(1 - \varepsilon) \le 2\varepsilon$ for
$\varepsilon \in [0, 1/2]$. -/
theorem neg_log_one_sub_le_two_mul {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -Real.log (1 - ε) ≤ 2 * ε := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have hlog : Real.log ((1 - ε)⁻¹) ≤ (1 - ε)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hfrac : (1 - ε)⁻¹ - 1 ≤ 2 * ε := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1]; nlinarith [hε.1, hε.2]
  exact hlog.trans hfrac

end SprinklingAndDegeneracy

/-! ### Deterministic Local-Quadratic Upper and Lower Bounds on $\mathrm{KL}_{\inf}$ -/

section QuadraticBounds

private lemma abs_sub_le_of_mem_Icc {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |x - y| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma abs_le_max_abs_of_Icc {L U z : ℝ} (h1 : L ≤ z) (h2 : z ≤ U) :
    |z| ≤ max |L| |U| := by
  rw [abs_le]
  have hlo : -max |L| |U| ≤ -|L| := neg_le_neg (le_max_left |L| |U|)
  have hhi : |U| ≤ max |L| |U| := le_max_right |L| |U|
  exact ⟨hlo.trans ((neg_abs_le L).trans h1), h2.trans ((le_abs_self U).trans hhi)⟩

private lemma lt_of_supp_Icc_of_var_pos {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) : a < b := by
  obtain ⟨hμ_mem, hab⟩ := integral_mem_Icc_of_supp_Icc hsupp
  rcases hab.eq_or_lt with rfl | hlt
  · exfalso
    have hae : ∀ᵐ x ∂ν, (x - ∫ y, y ∂ν) ^ 2 = 0 := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have hxa : x = a := le_antisymm hx.2 hx.1
      have hμa : ∫ y, y ∂ν = a := le_antisymm hμ_mem.2 hμ_mem.1
      simp [hxa, hμa]
    rw [integral_congr_ae hae, integral_zero] at hσ
    exact lt_irrefl 0 hσ
  · exact hlt

private lemma integrable_sq_sub_mean_of_supp_Icc {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) :
    Integrable (fun x : ℝ ↦ (x - ∫ y, y ∂ν) ^ 2) ν := by
  have hμ_mem := (integral_mem_Icc_of_supp_Icc hsupp).1
  refine integrable_of_bounded_on_Icc hsupp
    ((measurable_id.sub measurable_const).pow_const 2) (C := (b - a) ^ 2) fun x hx ↦ ?_
  have hxμ := abs_sub_le_of_mem_Icc hx hμ_mem
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hxμ 2

private lemma integral_mul_sub_sq_eq {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) (m lam : ℝ) :
    ∫ x, (lam * (m - x)) ^ 2 ∂ν =
      lam ^ 2 * ((∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) + (m - ∫ y, y ∂ν) ^ 2) := by
  set μ_ν := ∫ y, y ∂ν
  set Δ := m - μ_ν
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := integrable_id_of_supp_Icc hsupp
  have hint_sub : Integrable (fun x : ℝ ↦ x - μ_ν) ν := hint_id.sub (integrable_const μ_ν)
  have hint_sub_zero : ∫ x, (x - μ_ν) ∂ν = 0 := by
    rw [integral_sub hint_id (integrable_const μ_ν), integral_const]
    simp [μ_ν]
  have hint_sq : Integrable (fun x : ℝ ↦ (x - μ_ν) ^ 2) ν :=
    integrable_sq_sub_mean_of_supp_Icc hsupp
  have hexp : (fun x : ℝ ↦ (lam * (m - x)) ^ 2) =
      fun x ↦ (lam ^ 2 * (x - μ_ν) ^ 2 - 2 * lam ^ 2 * Δ * (x - μ_ν)) + lam ^ 2 * Δ ^ 2 := by
    ext x; simp only [Δ]; ring
  have h1 : Integrable (fun x : ℝ ↦ lam ^ 2 * (x - μ_ν) ^ 2) ν := hint_sq.const_mul (lam ^ 2)
  have h2 : Integrable (fun x : ℝ ↦ 2 * lam ^ 2 * Δ * (x - μ_ν)) ν :=
    hint_sub.const_mul (2 * lam ^ 2 * Δ)
  have h12 : Integrable (fun x : ℝ ↦ lam ^ 2 * (x - μ_ν) ^ 2 - 2 * lam ^ 2 * Δ * (x - μ_ν)) ν :=
    h1.sub h2
  rw [hexp, integral_add h12 (integrable_const _), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, hint_sub_zero, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Construction and exact relative-entropy formula for the affine-tilted competitor
$dQ/d\nu(x) = \mathbf{1}_{[a, b]}(x) (1 + \theta (x - \mu_\nu))$ when $|u(x)| \le r < 1$ on
$[a, b]$. -/
private lemma affineTilt_klDiv_eq {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m : ℝ} (hμm : ∫ x, x ∂ν < m)
    (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν)
    (hr : ((m - ∫ x, x ∂ν) / ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) * (b - a) < 1) :
    let μ_ν := ∫ x, x ∂ν
    let σ2_ν := ∫ x, (x - μ_ν) ^ 2 ∂ν
    let θ := (m - μ_ν) / σ2_ν
    let r := θ * (b - a)
    let w_clamp : ℝ → ℝ := fun x ↦ max (1 - r) (min (1 + r) (1 + θ * (x - μ_ν)))
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q (Set.Icc a b)ᶜ = 0 ∧ m ≤ ∫ x, x ∂Q ∧
      Integrable (fun x ↦ -Real.log (w_clamp x)) ν ∧
      InformationTheory.klDiv ν Q = ENNReal.ofReal (∫ x, -Real.log (w_clamp x) ∂ν) := by
  intro μ_ν σ2_ν θ r w_clamp
  have hab : a < b := lt_of_supp_Icc_of_var_pos hsupp hσ
  have hμ_mem : μ_ν ∈ Set.Icc a b := (integral_mem_Icc_of_supp_Icc hsupp).1
  have hθ : 0 < θ := div_pos (sub_pos.mpr hμm) hσ
  have hr0 : 0 < r := mul_pos hθ (sub_pos.mpr hab)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  have haeIcc : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  have hu_bdd : ∀ x ∈ Set.Icc a b, |θ * (x - μ_ν)| ≤ r := fun x hx ↦ by
    rw [abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc hx hμ_mem) hθ.le
  have hpos_on : ∀ x ∈ Set.Icc a b, 1 - r ≤ 1 + θ * (x - μ_ν) := fun x hx ↦ by
    linarith [(abs_le.mp (hu_bdd x hx)).1]
  set w : ℝ → ℝ := fun x ↦ 1 + θ * (x - μ_ν)
  have hw_meas : Measurable w :=
    measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
  set g : ℝ → ℝ≥0∞ := (Set.Icc a b).indicator fun x ↦ ENNReal.ofReal (w x)
  have hg_meas : Measurable g := hw_meas.ennreal_ofReal.indicator isClosed_Icc.measurableSet
  set Q := ν.withDensity g
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := integrable_id_of_supp_Icc hsupp
  have hint_sub : Integrable (fun x : ℝ ↦ x - μ_ν) ν := hint_id.sub (integrable_const μ_ν)
  have hint_sub_zero : ∫ x, (x - μ_ν) ∂ν = 0 := by
    rw [integral_sub hint_id (integrable_const μ_ν), integral_const]; simp [μ_ν]
  have hint_w : Integrable w ν := (integrable_const 1).add (hint_sub.const_mul θ)
  have hg_ae : g =ᵐ[ν] fun x ↦ ENNReal.ofReal (w x) :=
    haeIcc.mono fun x hx ↦ Set.indicator_of_mem hx _
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [withDensity_apply g MeasurableSet.univ, setLIntegral_univ, lintegral_congr_ae hg_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint_w]
    · rw [show w = fun x ↦ 1 + θ * (x - μ_ν) from rfl,
        integral_add (integrable_const 1) (hint_sub.const_mul θ), integral_const,
        integral_const_mul, hint_sub_zero]
      simp
    · exact haeIcc.mono fun x hx ↦ (lt_of_lt_of_le h1mr (hpos_on x hx)).le
  let _ := hQprob
  have hg_lt_top : ∀ᵐ x ∂ν, g x < ⊤ := hg_ae.mono fun x hx ↦ hx ▸ ENNReal.ofReal_lt_top
  have hQmean : m ≤ ∫ x, x ∂Q := by
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt_top]
    have hcongr : (fun x ↦ (g x).toReal • x) =ᵐ[ν]
        fun x ↦ (x + θ * (x - μ_ν) ^ 2) + θ * μ_ν * (x - μ_ν) :=
      haeIcc.mono fun x hx ↦ by
        have hwpos : 0 ≤ w x := (lt_of_lt_of_le h1mr (hpos_on x hx)).le
        simp only [g, Set.indicator_of_mem hx, ENNReal.toReal_ofReal hwpos, smul_eq_mul, w]; ring
    have hint_sq : Integrable (fun x : ℝ ↦ (x - μ_ν) ^ 2) ν :=
      integrable_sq_sub_mean_of_supp_Icc hsupp
    have h1 : Integrable (fun x : ℝ ↦ θ * (x - μ_ν) ^ 2) ν := hint_sq.const_mul θ
    have h12 : Integrable (fun x : ℝ ↦ x + θ * (x - μ_ν) ^ 2) ν := hint_id.add h1
    have h3 : Integrable (fun x : ℝ ↦ θ * μ_ν * (x - μ_ν)) ν := hint_sub.const_mul (θ * μ_ν)
    rw [integral_congr_ae hcongr, integral_add h12 h3, integral_add hint_id h1,
      integral_const_mul, integral_const_mul, hint_sub_zero]
    have hθσ : θ * σ2_ν = m - μ_ν := div_mul_cancel₀ (m - μ_ν) hσ.ne'
    change μ_ν + θ * σ2_ν + θ * μ_ν * 0 ≥ m; linarith
  set g_inv : ℝ → ℝ≥0∞ := (Set.Icc a b).indicator fun x ↦ (ENNReal.ofReal (w x))⁻¹
  have hg_inv_meas : Measurable g_inv :=
    hw_meas.ennreal_ofReal.inv.indicator isClosed_Icc.measurableSet
  have hwd : Q.withDensity g_inv = ν := by
    rw [show Q = ν.withDensity g from rfl, ← withDensity_mul ν hg_meas hg_inv_meas]
    have hmul_one : g * g_inv =ᵐ[ν] 1 := haeIcc.mono fun x hx ↦ by
      have hwpos : 0 < w x := lt_of_lt_of_le h1mr (hpos_on x hx)
      simp only [Pi.mul_apply, Pi.one_apply, g, g_inv, Set.indicator_of_mem hx]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hwpos) ENNReal.ofReal_ne_top
    rw [withDensity_congr_ae hmul_one, withDensity_one]
  have hac : ν ≪ Q := hwd ▸ withDensity_absolutelyContinuous Q g_inv
  have hrn : ν.rnDeriv Q =ᵐ[ν] g_inv :=
    hac.ae_le (hwd ▸ Measure.rnDeriv_withDensity Q hg_inv_meas)
  have hw_clamp_meas : Measurable w_clamp := measurable_const.max (measurable_const.min hw_meas)
  have hint_log : Integrable (fun x ↦ -Real.log (w_clamp x)) ν :=
    Integrable.of_bound hw_clamp_meas.log.neg.aestronglyMeasurable
      (max |-Real.log (1 + r)| |-Real.log (1 - r)|) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_of_Icc
          (neg_le_neg (Real.log_le_log (lt_of_lt_of_le h1mr (le_max_left _ _))
            (max_le (by linarith) (min_le_left _ _))))
          (neg_le_neg (Real.log_le_log h1mr (le_max_left _ _))))
  have hllr : llr ν Q =ᵐ[ν] fun x ↦ -Real.log (w_clamp x) := by
    filter_upwards [hrn, haeIcc] with x hx hxIcc
    have hub := abs_le.mp (hu_bdd x hxIcc)
    have hwc : w_clamp x = w x := by
      simp only [w_clamp, w]; rw [min_eq_right (by linarith [hub.2]), max_eq_right (by linarith)]
    have hwpos : 0 < w x := lt_of_lt_of_le h1mr (hpos_on x hxIcc)
    simp only [llr, hx, g_inv, Set.indicator_of_mem hxIcc, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hwpos.le, Real.log_inv, hwc]
  refine ⟨Q, hQprob, withDensity_absolutelyContinuous ν g hsupp, hQmean, hint_log, ?_⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hac ((integrable_congr hllr).mpr hint_log),
    integral_congr_ae hllr]
  simp

private lemma integrable_pow_and_log_of_bdd {a b r : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) (hr : r ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ x ∈ Set.Icc a b, |u x| ≤ r) :
    Integrable (fun x ↦ u x ^ 2) ν ∧ Integrable (fun x ↦ |u x| ^ 3) ν ∧
      Integrable (fun x ↦ Real.log (1 + u x)) ν := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have habs_meas : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu_meas
  refine ⟨integrable_of_bounded_on_Icc hsupp (hu_meas.pow_const 2) (C := r ^ 2) fun x hx ↦ ?_,
    integrable_of_bounded_on_Icc hsupp (habs_meas.pow_const 3) (C := r ^ 3) fun x hx ↦ ?_,
    integrable_of_bounded_on_Icc hsupp (measurable_const.add hu_meas).log
      (C := max |Real.log (1 - r)| |Real.log (1 + r)|) fun x hx ↦ ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x hx) 2
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x hx) 3
  · have hub := abs_le.mp (hu_bdd x hx)
    exact abs_le_max_abs_of_Icc (Real.log_le_log h1mr (by linarith [hub.1]))
      (Real.log_le_log (by linarith [hub.1]) (by linarith [hub.2]))

/-- Deterministic affine-tilt local-quadratic upper bound on $\mathrm{KL}_{\inf}(\nu, m)$ for any
probability measure $\nu$ supported on $[a, b]$: when $\mu_\nu := \int x\,d\nu(x) < m$,
$\sigma_\nu^2 := \int (x - \mu_\nu)^2\,d\nu(x) > 0$, and
$r := ((m - \mu_\nu) / \sigma_\nu^2) (b - a) < 1$,
$\mathrm{KL}_{\inf}(\nu, m) \le \mathrm{ofReal}\!\left(\frac{(m - \mu_\nu)^2}{2\sigma_\nu^2}
\left(1 + \frac{2r}{3(1 - r)^3}\right)\right)$. -/
theorem klInf_le_quadratic_of_supp_Icc {a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m : ℝ} (hμm : ∫ x, x ∂ν < m)
    (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν)
    (hr : ((m - ∫ x, x ∂ν) / ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) * (b - a) < 1) :
    let μ_ν := ∫ x, x ∂ν
    let σ2_ν := ∫ x, (x - μ_ν) ^ 2 ∂ν
    let r := ((m - μ_ν) / σ2_ν) * (b - a)
    klInf a b ν m ≤
      ENNReal.ofReal (((m - μ_ν) ^ 2 / (2 * σ2_ν)) * (1 + 2 * r / (3 * (1 - r) ^ 3))) := by
  intro μ_ν σ2_ν r
  obtain ⟨Q, hQprob, hQsupp, hQmean, hint_log, hkl⟩ := affineTilt_klDiv_eq hsupp hμm hσ hr
  let _ := hQprob
  have hab : a < b := lt_of_supp_Icc_of_var_pos hsupp hσ
  have hμ_mem : μ_ν ∈ Set.Icc a b := (integral_mem_Icc_of_supp_Icc hsupp).1
  set Δ := m - μ_ν
  set θ := Δ / σ2_ν
  have hθ : 0 < θ := div_pos (sub_pos.mpr hμm) hσ
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hθ (sub_pos.mpr hab), hr⟩
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  have haeIcc : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  set u : ℝ → ℝ := fun x ↦ θ * (x - μ_ν)
  have hu_meas : Measurable u := measurable_const.mul (measurable_id.sub measurable_const)
  have hu_bdd : ∀ x ∈ Set.Icc a b, |u x| ≤ r := fun x hx ↦ by
    simp only [u, abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc hx hμ_mem) hθ.le
  obtain ⟨hint_u2, hint_u3, -⟩ := integrable_pow_and_log_of_bdd hsupp hr_mem hu_meas hu_bdd
  set w_clamp : ℝ → ℝ := fun x ↦ max (1 - r) (min (1 + r) (1 + u x))
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := integrable_id_of_supp_Icc hsupp
  have hint_u : Integrable (fun x ↦ -u x) ν :=
    ((hint_id.sub (integrable_const μ_ν)).const_mul θ).neg
  have h2 : Integrable (fun x ↦ u x ^ 2 / 2) ν := hint_u2.div_const 2
  have h12 : Integrable (fun x ↦ -u x + u x ^ 2 / 2) ν := hint_u.add h2
  have h3 : Integrable (fun x ↦ |u x| ^ 3 / (3 * (1 - r) ^ 3)) ν := hint_u3.div_const _
  have hae_taylor : (fun x ↦ -Real.log (w_clamp x)) ≤ᵐ[ν]
      fun x ↦ (-u x + u x ^ 2 / 2) + |u x| ^ 3 / (3 * (1 - r) ^ 3) := by
    filter_upwards [haeIcc] with x hx
    have hub := abs_le.mp (hu_bdd x hx)
    have hwc : w_clamp x = 1 + u x := by
      simp only [w_clamp]; rw [min_eq_right (by linarith [hub.2]), max_eq_right (by linarith)]
    exact hwc ▸ neg_log_one_add_le hr_mem ⟨hub.1, hub.2⟩
  have hint_u_zero : ∫ x, -u x ∂ν = 0 := by
    have : (fun x ↦ -u x) = fun x ↦ (-θ) * (x - μ_ν) := by ext x; simp [u]
    rw [this, integral_const_mul, integral_sub hint_id (integrable_const μ_ν), integral_const]
    simp [μ_ν]
  have hint_u2_eq : ∫ x, u x ^ 2 ∂ν = Δ ^ 2 / σ2_ν := by
    have : (fun x ↦ u x ^ 2) = fun x ↦ θ ^ 2 * (x - μ_ν) ^ 2 := by ext x; simp [u]; ring
    rw [this, integral_const_mul]
    change θ ^ 2 * σ2_ν = Δ ^ 2 / σ2_ν
    have hσne : σ2_ν ≠ 0 := hσ.ne'
    simp only [θ]; field_simp [hσne]
  have hint_u3_le : ∫ x, |u x| ^ 3 ∂ν ≤ r * (Δ ^ 2 / σ2_ν) := by
    have hae_u3_le : (fun x ↦ |u x| ^ 3) ≤ᵐ[ν] fun x ↦ r * u x ^ 2 := haeIcc.mono fun x hx ↦ by
      calc |u x| ^ 3 = |u x| * |u x| ^ 2 := by ring
        _ ≤ r * |u x| ^ 2 := mul_le_mul_of_nonneg_right (hu_bdd x hx) (sq_nonneg _)
        _ = r * u x ^ 2 := by rw [sq_abs]
    calc ∫ x, |u x| ^ 3 ∂ν ≤ ∫ x, r * u x ^ 2 ∂ν :=
          integral_mono_ae hint_u3 (hint_u2.const_mul r) hae_u3_le
      _ = r * (Δ ^ 2 / σ2_ν) := by rw [integral_const_mul, hint_u2_eq]
  refine (klInf_le_of_feasible hQsupp hQmean).trans (hkl.trans_le (ENNReal.ofReal_le_ofReal ?_))
  have hstep1 : ∫ x, -Real.log (w_clamp x) ∂ν ≤
      ∫ x, ((-u x + u x ^ 2 / 2) + |u x| ^ 3 / (3 * (1 - r) ^ 3)) ∂ν :=
    integral_mono_ae hint_log (h12.add h3) hae_taylor
  rw [integral_add h12 h3, integral_add hint_u h2,
    integral_div, integral_div, hint_u_zero, hint_u2_eq] at hstep1
  have hstep2 : (∫ x, |u x| ^ 3 ∂ν) / (3 * (1 - r) ^ 3) ≤
      (r * (Δ ^ 2 / σ2_ν)) / (3 * (1 - r) ^ 3) :=
    div_le_div_of_nonneg_right hint_u3_le (by positivity)
  have hid : 0 + (Δ ^ 2 / σ2_ν) / 2 + (r * (Δ ^ 2 / σ2_ν)) / (3 * (1 - r) ^ 3) =
      ((m - μ_ν) ^ 2 / (2 * σ2_ν)) * (1 + 2 * r / (3 * (1 - r) ^ 3)) := by
    have hσne : σ2_ν ≠ 0 := hσ.ne'
    have h1mrne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 h1mr.ne'
    simp only [Δ]; field_simp [hσne, h1mrne]; ring
  linarith

/-- Dual variational lower bound on $\mathrm{KL}_{\inf}(\nu, m)$ for any probability measure $\nu$
supported on $[a, b]$: for every $\lambda \ge 0$ with $\lambda (b - m) < 1$,
$\mathrm{ofReal}\!\left(\int \log(1 + \lambda (m - x))\,d\nu(x)\right)
\le \mathrm{KL}_{\inf}(\nu, m)$. -/
theorem klInf_ge_integral_log_of_supp_Icc {a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m lam : ℝ} (hlam0 : 0 ≤ lam) (hlamb : lam * (b - m) < 1) :
    ENNReal.ofReal (∫ x, Real.log (1 + lam * (m - x)) ∂ν) ≤ klInf a b ν m := by
  have hab : a ≤ b := (integral_mem_Icc_of_supp_Icc hsupp).2
  have hlo_pos : 0 < 1 - lam * (b - m) := sub_pos.mpr hlamb
  set clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc a b := fun x ↦
    ⟨le_max_left a _, max_le hab (min_le_left b x)⟩
  have hclamp_eq : ∀ x ∈ Set.Icc a b, clamp x = x := fun x hx ↦ by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have harg_lo : ∀ x, 1 - lam * (b - m) ≤ 1 + lam * (m - clamp x) := fun x ↦ by
    have hcb : clamp x ≤ b := (hclamp_mem x).2; nlinarith
  have harg_hi : ∀ x, 1 + lam * (m - clamp x) ≤ 1 + lam * (m - a) := fun x ↦ by
    have hac : a ≤ clamp x := (hclamp_mem x).1; nlinarith
  have harg_pos : ∀ x, 0 < 1 + lam * (m - clamp x) := fun x ↦
    lt_of_lt_of_le hlo_pos (harg_lo x)
  set φ : ℝ → ℝ := fun x ↦ Real.log (1 + lam * (m - clamp x))
  have hφ_meas : Measurable φ :=
    (measurable_const.add (measurable_const.mul (measurable_const.sub hclamp_meas))).log
  have hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C :=
    ⟨max |Real.log (1 - lam * (b - m))| |Real.log (1 + lam * (m - a))|, fun x ↦
      abs_le_max_abs_of_Icc (Real.log_le_log hlo_pos (harg_lo x))
        (Real.log_le_log (harg_pos x) (harg_hi x))⟩
  have hφ_int_ν : ∫ x, φ x ∂ν = ∫ x, Real.log (1 + lam * (m - x)) ∂ν :=
    integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ by simp only [φ, hclamp_eq x hx])
  rw [le_klInf_iff]
  intro Q hQprob hQsupp hQmean
  let _ := hQprob
  have hexp_ae : (fun x ↦ Real.exp (φ x)) =ᵐ[Q] fun x ↦ (1 + lam * m) - lam * x :=
    (ae_iff.mpr hQsupp).mono fun x hx ↦ by
      simp only [φ]; rw [Real.exp_log (harg_pos x), hclamp_eq x hx]; ring
  have hintQ_id : Integrable (fun x : ℝ ↦ x) Q := integrable_id_of_supp_Icc hQsupp
  have hexp_int : ∫ x, Real.exp (φ x) ∂Q = 1 + lam * (m - ∫ x, x ∂Q) := by
    rw [integral_congr_ae hexp_ae, integral_sub (integrable_const _) (hintQ_id.const_mul lam),
      integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]; ring
  have hexp_pos : 0 < ∫ x, Real.exp (φ x) ∂Q := by
    obtain ⟨C, hC⟩ := hφ_bdd
    exact integral_exp_pos <| Integrable.of_bound hφ_meas.exp.aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_of_abs_le (hC x)))
  have hexp_le_one : ∫ x, Real.exp (φ x) ∂Q ≤ 1 := by rw [hexp_int]; nlinarith
  have hlog_nonpos : Real.log (∫ x, Real.exp (φ x) ∂Q) ≤ 0 := by
    simpa using Real.log_le_log hexp_pos hexp_le_one
  refine le_trans ?_ (donsker_varadhan_lower ν Q hφ_meas hφ_bdd)
  rw [hφ_int_ν]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Shared dual-potential Taylor lower bound for $\lambda = (m - \mu_\nu) / \sigma_\nu^2$. -/
private lemma integral_log_add_lam_sub_ge {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m : ℝ} (hμm : ∫ x, x ∂ν < m) (hmb : m ≤ b)
    (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν)
    (hr : ((m - ∫ x, x ∂ν) / ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) * (b - a) < 1) :
    let μ_ν := ∫ x, x ∂ν
    let σ2_ν := ∫ x, (x - μ_ν) ^ 2 ∂ν
    let r := ((m - μ_ν) / σ2_ν) * (b - a)
    let lam := (m - μ_ν) / σ2_ν
    ((m - μ_ν) ^ 2 / (2 * σ2_ν) - (m - μ_ν) ^ 4 / (2 * σ2_ν ^ 2) -
        (b - a) ^ 3 * (m - μ_ν) ^ 3 / (3 * (1 - r) ^ 3 * σ2_ν ^ 3) ≤
      ∫ x, Real.log (1 + lam * (m - x)) ∂ν) ∧
    ((m - μ_ν) ^ 2 / σ2_ν -
        (1 / 2 + r / (3 * (1 - r) ^ 3)) * ((m - μ_ν) ^ 2 / σ2_ν + (m - μ_ν) ^ 4 / σ2_ν ^ 2) ≤
      ∫ x, Real.log (1 + lam * (m - x)) ∂ν) := by
  intro μ_ν σ2_ν r lam
  have hab : a < b := lt_of_supp_Icc_of_var_pos hsupp hσ
  have hμ_mem : μ_ν ∈ Set.Icc a b := (integral_mem_Icc_of_supp_Icc hsupp).1
  have hm_mem : m ∈ Set.Icc a b := ⟨hμ_mem.1.trans hμm.le, hmb⟩
  set Δ := m - μ_ν
  have hlam : 0 < lam := div_pos (sub_pos.mpr hμm) hσ
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hlam (sub_pos.mpr hab), hr⟩
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  have haeIcc : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  set u : ℝ → ℝ := fun x ↦ lam * (m - x)
  have hu_meas : Measurable u := measurable_const.mul (measurable_const.sub measurable_id)
  have hu_bdd : ∀ x ∈ Set.Icc a b, |u x| ≤ r := fun x hx ↦ by
    simp only [u, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_Icc hm_mem hx) hlam.le
  obtain ⟨hint_u2, hint_u3, hint_log⟩ :=
    integrable_pow_and_log_of_bdd hsupp hr_mem hu_meas hu_bdd
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := integrable_id_of_supp_Icc hsupp
  have hint_u : Integrable (fun x ↦ u x) ν := by
    have : (fun x ↦ u x) = fun x ↦ lam * m - lam * x := by ext x; simp [u]; ring
    exact this ▸ (integrable_const _).sub (hint_id.const_mul lam)
  have hint_u_eq : ∫ x, u x ∂ν = lam * Δ := by
    have : (fun x ↦ u x) = fun x ↦ lam * m - lam * x := by ext x; simp [u]; ring
    rw [this, integral_sub (integrable_const _) (hint_id.const_mul lam), integral_const,
      integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change lam * m - lam * μ_ν = lam * Δ; simp only [Δ]; ring
  have hint_u2_eq : ∫ x, u x ^ 2 ∂ν = lam ^ 2 * (σ2_ν + Δ ^ 2) :=
    integral_mul_sub_sq_eq hsupp m lam
  have h2 : Integrable (fun x ↦ u x ^ 2 / 2) ν := hint_u2.div_const 2
  have h12 : Integrable (fun x ↦ u x - u x ^ 2 / 2) ν := hint_u.sub h2
  have h3 : Integrable (fun x ↦ |u x| ^ 3 / (3 * (1 - r) ^ 3)) ν := hint_u3.div_const _
  have hae_taylor : (fun x ↦ (u x - u x ^ 2 / 2) - |u x| ^ 3 / (3 * (1 - r) ^ 3)) ≤ᵐ[ν]
      fun x ↦ Real.log (1 + u x) :=
    haeIcc.mono fun x hx ↦ log_one_add_ge hr_mem ⟨(abs_le.mp (hu_bdd x hx)).1,
      (abs_le.mp (hu_bdd x hx)).2⟩
  have hstep1 : lam * Δ - (lam ^ 2 * (σ2_ν + Δ ^ 2)) / 2 -
      (∫ x, |u x| ^ 3 ∂ν) / (3 * (1 - r) ^ 3) ≤ ∫ x, Real.log (1 + u x) ∂ν := by
    have h : ∫ x, ((u x - u x ^ 2 / 2) - |u x| ^ 3 / (3 * (1 - r) ^ 3)) ∂ν ≤
        ∫ x, Real.log (1 + u x) ∂ν :=
      integral_mono_ae (h12.sub h3) hint_log hae_taylor
    rwa [integral_sub h12 h3, integral_sub hint_u h2,
      integral_div, integral_div, hint_u_eq, hint_u2_eq] at h
  have hσne : σ2_ν ≠ 0 := hσ.ne'
  have h1mrne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 h1mr.ne'
  constructor
  · have hu3_le : ∫ x, |u x| ^ 3 ∂ν ≤ lam ^ 3 * (b - a) ^ 3 := by
      have hae_le : (fun x ↦ |u x| ^ 3) ≤ᵐ[ν] fun _ ↦ r ^ 3 :=
        haeIcc.mono fun x hx ↦ pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x hx) 3
      calc ∫ x, |u x| ^ 3 ∂ν ≤ ∫ _ : ℝ, r ^ 3 ∂ν :=
            integral_mono_ae hint_u3 (integrable_const _) hae_le
        _ = lam ^ 3 * (b - a) ^ 3 := by simp [r]; ring
    have hdiv : (∫ x, |u x| ^ 3 ∂ν) / (3 * (1 - r) ^ 3) ≤
        (lam ^ 3 * (b - a) ^ 3) / (3 * (1 - r) ^ 3) :=
      div_le_div_of_nonneg_right hu3_le (by positivity)
    have hid : lam * Δ - (lam ^ 2 * (σ2_ν + Δ ^ 2)) / 2 -
        (lam ^ 3 * (b - a) ^ 3) / (3 * (1 - r) ^ 3) =
        (m - μ_ν) ^ 2 / (2 * σ2_ν) - (m - μ_ν) ^ 4 / (2 * σ2_ν ^ 2) -
          (b - a) ^ 3 * (m - μ_ν) ^ 3 / (3 * (1 - r) ^ 3 * σ2_ν ^ 3) := by
      simp only [lam, Δ]; field_simp [hσne, h1mrne]; ring
    linarith
  · have hu3_le : ∫ x, |u x| ^ 3 ∂ν ≤ r * (lam ^ 2 * (σ2_ν + Δ ^ 2)) := by
      have hae_le : (fun x ↦ |u x| ^ 3) ≤ᵐ[ν] fun x ↦ r * u x ^ 2 := haeIcc.mono fun x hx ↦ by
        calc |u x| ^ 3 = |u x| * |u x| ^ 2 := by ring
          _ ≤ r * |u x| ^ 2 := mul_le_mul_of_nonneg_right (hu_bdd x hx) (sq_nonneg _)
          _ = r * u x ^ 2 := by rw [sq_abs]
      calc ∫ x, |u x| ^ 3 ∂ν ≤ ∫ x, r * u x ^ 2 ∂ν :=
            integral_mono_ae hint_u3 (hint_u2.const_mul r) hae_le
        _ = r * (lam ^ 2 * (σ2_ν + Δ ^ 2)) := by rw [integral_const_mul, hint_u2_eq]
    have hdiv : (∫ x, |u x| ^ 3 ∂ν) / (3 * (1 - r) ^ 3) ≤
        (r * (lam ^ 2 * (σ2_ν + Δ ^ 2))) / (3 * (1 - r) ^ 3) :=
      div_le_div_of_nonneg_right hu3_le (by positivity)
    have hid : lam * Δ - (lam ^ 2 * (σ2_ν + Δ ^ 2)) / 2 -
        (r * (lam ^ 2 * (σ2_ν + Δ ^ 2))) / (3 * (1 - r) ^ 3) =
        (m - μ_ν) ^ 2 / σ2_ν - (1 / 2 + r / (3 * (1 - r) ^ 3)) *
          ((m - μ_ν) ^ 2 / σ2_ν + (m - μ_ν) ^ 4 / σ2_ν ^ 2) := by
      simp only [lam, Δ]; field_simp [hσne, h1mrne]; ring
    linarith

/-- Deterministic local-quadratic lower bound on $\mathrm{KL}_{\inf}(\nu, m)$ with explicit cubic
support-width remainder: when $\mu_\nu := \int x\,d\nu(x) < m$,
$\sigma_\nu^2 := \int (x - \mu_\nu)^2\,d\nu(x) > 0$, and
$r := ((m - \mu_\nu) / \sigma_\nu^2) (b - a) < 1$,
$\mathrm{ofReal}\!\left(\frac{(m - \mu_\nu)^2}{2\sigma_\nu^2} -
\frac{(m - \mu_\nu)^4}{2\sigma_\nu^4} -
\frac{(b - a)^3 (m - \mu_\nu)^3}{3(1 - r)^3 \sigma_\nu^6}\right)
\le \mathrm{KL}_{\inf}(\nu, m)$. -/
theorem klInf_ge_quadratic_of_supp_Icc {a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m : ℝ} (hμm : ∫ x, x ∂ν < m)
    (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν)
    (hr : ((m - ∫ x, x ∂ν) / ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) * (b - a) < 1) :
    let μ_ν := ∫ x, x ∂ν
    let σ2_ν := ∫ x, (x - μ_ν) ^ 2 ∂ν
    let r := ((m - μ_ν) / σ2_ν) * (b - a)
    ENNReal.ofReal ((m - μ_ν) ^ 2 / (2 * σ2_ν) - (m - μ_ν) ^ 4 / (2 * σ2_ν ^ 2) -
        (b - a) ^ 3 * (m - μ_ν) ^ 3 / (3 * (1 - r) ^ 3 * σ2_ν ^ 3)) ≤
      klInf a b ν m := by
  intro μ_ν σ2_ν r
  by_cases hmb : m ≤ b
  · have hμ_mem : μ_ν ∈ Set.Icc a b := (integral_mem_Icc_of_supp_Icc hsupp).1
    set lam := (m - μ_ν) / σ2_ν
    have hlam : 0 < lam := div_pos (sub_pos.mpr hμm) hσ
    have hlamb : lam * (b - m) < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [hμ_mem.1, hμm]) hlam.le).trans_lt hr
    exact (ENNReal.ofReal_le_ofReal (integral_log_add_lam_sub_ge hsupp hμm hmb hσ hr).1).trans
      (klInf_ge_integral_log_of_supp_Icc ν hsupp hlam.le hlamb)
  · rw [klInf_eq_top_of_gt ν (lt_of_not_ge hmb)]
    exact le_top

/-- Companion deterministic local-quadratic lower bound on $\mathrm{KL}_{\inf}(\nu, m)$ with
uniform-radius remainder $r |u|^2 \ge |u|^3$ (convenient for time-varying envelopes $[-B_t, B_t]$):
when $\mu_\nu := \int x\,d\nu(x) < m$, $\sigma_\nu^2 := \int (x - \mu_\nu)^2\,d\nu(x) > 0$, and
$r := ((m - \mu_\nu) / \sigma_\nu^2) (b - a) < 1$,
$\mathrm{ofReal}\!\left(\frac{(m - \mu_\nu)^2}{\sigma_\nu^2} -
\left(\frac{1}{2} + \frac{r}{3(1 - r)^3}\right)
\left(\frac{(m - \mu_\nu)^2}{\sigma_\nu^2} + \frac{(m - \mu_\nu)^4}{\sigma_\nu^4}\right)\right)
\le \mathrm{KL}_{\inf}(\nu, m)$. -/
theorem klInf_ge_quadratic_of_supp_Icc' {a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) {m : ℝ} (hμm : ∫ x, x ∂ν < m)
    (hσ : 0 < ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν)
    (hr : ((m - ∫ x, x ∂ν) / ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) * (b - a) < 1) :
    let μ_ν := ∫ x, x ∂ν
    let σ2_ν := ∫ x, (x - μ_ν) ^ 2 ∂ν
    let r := ((m - μ_ν) / σ2_ν) * (b - a)
    ENNReal.ofReal ((m - μ_ν) ^ 2 / σ2_ν -
        (1 / 2 + r / (3 * (1 - r) ^ 3)) * ((m - μ_ν) ^ 2 / σ2_ν + (m - μ_ν) ^ 4 / σ2_ν ^ 2)) ≤
      klInf a b ν m := by
  intro μ_ν σ2_ν r
  by_cases hmb : m ≤ b
  · have hμ_mem : μ_ν ∈ Set.Icc a b := (integral_mem_Icc_of_supp_Icc hsupp).1
    set lam := (m - μ_ν) / σ2_ν
    have hlam : 0 < lam := div_pos (sub_pos.mpr hμm) hσ
    have hlamb : lam * (b - m) < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [hμ_mem.1, hμm]) hlam.le).trans_lt hr
    exact (ENNReal.ofReal_le_ofReal (integral_log_add_lam_sub_ge hsupp hμm hmb hσ hr).2).trans
      (klInf_ge_integral_log_of_supp_Icc ν hsupp hlam.le hlamb)
  · rw [klInf_eq_top_of_gt ν (lt_of_not_ge hmb)]
    exact le_top

end QuadraticBounds

end Papers.arxiv_2602_05259
