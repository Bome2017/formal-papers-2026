module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   "Cyclic fractional Gaussian noise: time and frequency domain properties", arXiv:2604.22813
   (v1), https://arxiv.org/abs/2604.22813. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BivariateFractionalBrownian.CovarianceStructure
public import Mathlib.Order.Bounds.Defs

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Second-Order Cyclostationarity and Two-Dimensional fBm / fGn

This module formalizes Section 2.1 and the time-domain theory of Section 2.2 of Hubert Woszczek
and Agnieszka Wyłomańska, *Cyclic fractional Gaussian noise: time and frequency domain properties*
(`arXiv:2604.22813v1`).

Specifically, we define continuous-time (`t ≥ 0`) and discrete-time (`ℕ`) second-order
cyclostationary periods and minimal cyclostationary periods, formalize deterministic amplitude
modulation of stationary processes, and provide the `Fin 2`-indexed coordinate and `2 × 2`
covariance-matrix entry interfaces for causal and well-balanced moving-average bivariate fractional
Brownian motion (2d fBm) and discrete-time bivariate fractional Gaussian noise (2d fGn).

## Main declarations

* `Papers.arxiv_2604_22813.IsCyclostationaryPeriodCont`,
  `Papers.arxiv_2604_22813.IsSecondOrderCyclostationaryCont`,
  `Papers.arxiv_2604_22813.IsCyclostationaryPeriodNat`,
  `Papers.arxiv_2604_22813.IsSecondOrderCyclostationaryNat`: continuous-time and discrete-time
  second-order cyclostationary period predicates and minimal-period predicates.
* `Papers.arxiv_2604_22813.exists_isSecondOrderCyclostationaryNat_of_period`: existence and
  uniqueness of the minimal positive discrete-time cyclostationary period.
* `Papers.arxiv_2604_22813.amplitudeModulatedCont`,
  `Papers.arxiv_2604_22813.amplitudeModulatedCont_isCyclostationaryPeriodCont`,
  `Papers.arxiv_2604_22813.amplitudeModulatedNat`,
  `Papers.arxiv_2604_22813.amplitudeModulatedNat_isCyclostationaryPeriodNat`: continuous-time
  and discrete-time amplitude-modulated stationary processes and their cyclostationarity.
* `Papers.arxiv_2604_22813.fbmHurst`, `Papers.arxiv_2604_22813.bivariateFbmCoord`,
  `Papers.arxiv_2604_22813.bivariateFbmCovEntry`,
  `Papers.arxiv_2604_22813.bivariateFbmCoord_variance_one`,
  `Papers.arxiv_2604_22813.bivariateFbmCoord_covariance_eq`: `Fin 2`-indexed 2d fBm coordinates,
  unit-time marginal variance identity, and `2 × 2` covariance structure.
* `Papers.arxiv_2604_22813.bivariateFgnLag`, `Papers.arxiv_2604_22813.bivariateFgnCoord`,
  `Papers.arxiv_2604_22813.bivariateFgnCovEntry`,
  `Papers.arxiv_2604_22813.bivariateFgnCoord_covariance_eq`,
  `Papers.arxiv_2604_22813.bivariateFgnCovEntry_neg_swap`: lag-`τ` increment process, unit-lag
  2d fGn coordinates, exact lag-`h` covariance structure, and lag-reflection symmetry.

## Source correspondence

* `main_2.tex` (`arXiv:2604.22813v1`):
  * Section 2.1, Definition 1 (`main_2.tex:216–222`):
    `IsCyclostationaryPeriodCont`, `IsSecondOrderCyclostationaryCont`,
    `IsCyclostationaryPeriodNat`, `IsSecondOrderCyclostationaryNat`,
    `exists_isSecondOrderCyclostationaryNat_of_period`
  * Section 2.1, Eq. `\eqref{eq1}` (`main_2.tex:224–227`): `amplitudeModulatedCont`,
    `amplitudeModulatedCont_isCyclostationaryPeriodCont`, `amplitudeModulatedNat`,
    `amplitudeModulatedNat_isCyclostationaryPeriodNat`
  * Section 2.2, Definitions 2–3, Eqs. `\eqref{aconstant}` and
    `\eqref{astarconstant}` (`main_2.tex:275–333`): `fbmHurst`, `bivariateFbmCoord`,
    `bivariateFbmCoord_variance_one`, `bivariateFbmCoord_second_moment_one`
  * Section 2.2, Theorem 1 (`\label{th1}`, `main_2.tex:335–359`):
    `bivariateFbmCovEntry`, `bivariateFbmCoord_integral_eq_zero`, `bivariateFbmCoord_covariance_eq`
  * Section 2.2, lag-`τ` increment (`main_2.tex:361–364`) and Theorem 2 (`\label{gammaeq}`,
    `main_2.tex:365–372`): `bivariateFgnLag`, `bivariateFgnCoord`, `bivariateFgnCovEntry`,
    `bivariateFgnCoord_integral_eq_zero`, `bivariateFgnCoord_isWeaklyStationary`,
    `bivariateFgnCoord_covariance_eq`, `bivariateFgnCovEntry_neg_swap`,
    `bivariateFgnCovEntry_diag_neg`

## Formalization Notes

Statement discrepancies in `arXiv:2604.22813v1` Section 2.2 (repaired via the canonical
`ProbabilityTheory` kernels from `CovarianceStructure` and documented with counterexamples in
`README.md#formalization-notes`):
* In Definition 3 (`main_2.tex:326`), the well-balanced kernel display writes
  `f_+(s; t, H_j - 1/2) + f_-(s : t H_j - 1/2)`; the odd-symmetric well-balanced representation
  uses the difference `f_+ - f_-` (`ProbabilityTheory.wellBalancedFbmKernel`), whereas `f_+ + f_-`
  vanishes almost everywhere at `H_j = 1/2`.
* In Theorem 1 (`\label{th1}`, `main_2.tex:338–358`), the covariance display (`main_2.tex:338`)
  writes `|s|^{H_j H_k}` for `|s|^{H_j + H_k}`; Eq. `\eqref{wfunction}` prints `H_j + H_k ≠ 1` on
  both branches instead of `H_j + H_k = 1` on the logarithmic branch; the `ρ_{12}` display
  (`main_2.tex:349`) writes `\cos((H_1 + H_2)\pi/2)` in the denominator of `\rho_{12}` instead of
  `\sin((H_1 + H_2)\pi/2)` and includes the factor `\cos((H_2 - H_1)\pi/2)` which belongs only to
  the causal model; and the `\eta_{12}` display (`main_2.tex:353`) omits the leading minus sign in
  `\eta_{12}` for `H_1 + H_2 ≠ 1` as well as the `H_1 + H_2 = 1` critical-line value.
* In Theorem 2 (`\label{gammaeq}`, `main_2.tex:368`), `\gamma_{jk}^1(h) =
  \mathrm{Cov}(b_{j,H}^1(n+h), b_{k,H}^1(n))` (the argument convention used in Proposition 1,
  Eq. `\eqref{varproof1}`) includes an extra factor `\rho_{jk}` outside `w_{jk}` (which already
  contains `\rho_{jk}`) and writes `(h + 1)^{H_j + H_k}` and `h^{H_j + H_k}` without absolute
  values `|h + 1|` and `|h|` for negative integer lags `h`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2604_22813

/-! ### 1. Second-Order Cyclostationary Processes and Amplitude Modulation -/

/-- Continuous-time amplitude-modulated stochastic process `Y(t, ω) = f(t) Z(t, ω)`. -/
def amplitudeModulatedCont {Ω : Type*} (f : ℝ → ℝ) (Z : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  f t * Z t ω

theorem amplitudeModulatedCont_def {Ω : Type*} (f : ℝ → ℝ) (Z : ℝ → Ω → ℝ) :
    amplitudeModulatedCont f Z = fun t ω ↦ f t * Z t ω := by
  rfl

@[simp, grind =]
theorem amplitudeModulatedCont_apply {Ω : Type*} (f : ℝ → ℝ) (Z : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    amplitudeModulatedCont f Z t ω = f t * Z t ω := by
  rfl

/-- Discrete-time amplitude-modulated stochastic process `Y(n, ω) = f(n) Z(n, ω)` on `ℕ` driven by
a two-sided process `Z : ℤ → Ω → ℝ`. -/
def amplitudeModulatedNat {Ω : Type*} (f : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  f n * Z n ω

theorem amplitudeModulatedNat_def {Ω : Type*} (f : ℕ → ℝ) (Z : ℤ → Ω → ℝ) :
    amplitudeModulatedNat f Z = fun n ω ↦ f n * Z n ω := by
  rfl

@[simp, grind =]
theorem amplitudeModulatedNat_apply {Ω : Type*} (f : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    amplitudeModulatedNat f Z n ω = f n * Z n ω := by
  rfl

section Cyclostationary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real parameter `T > 0` is a continuous-time second-order cyclostationary period of a
stochastic process `Y : ℝ → Ω → ℝ` on `[0, ∞)` with respect to `μ` if every marginal `Y t`
(`t ≥ 0`) belongs to `L²(μ)` and both the expectation and autocovariance on `[0, ∞)` are periodic
with period `T`. -/
def IsCyclostationaryPeriodCont (Y : ℝ → Ω → ℝ) (μ : Measure Ω) (T : ℝ) : Prop :=
  0 < T ∧
    (∀ t : ℝ, 0 ≤ t → MemLp (Y t) 2 μ) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, Y t ω ∂μ = ∫ ω, Y (t + T) ω ∂μ) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → cov[Y s, Y t; μ] = cov[Y (s + T), Y (t + T); μ])

theorem isCyclostationaryPeriodCont_def (Y : ℝ → Ω → ℝ) (μ : Measure Ω) (T : ℝ) :
    IsCyclostationaryPeriodCont Y μ T =
      (0 < T ∧
        (∀ t : ℝ, 0 ≤ t → MemLp (Y t) 2 μ) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ ω, Y t ω ∂μ = ∫ ω, Y (t + T) ω ∂μ) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → cov[Y s, Y t; μ] = cov[Y (s + T), Y (t + T); μ])) := by
  rfl

@[simp, grind =]
theorem isCyclostationaryPeriodCont_iff {Y : ℝ → Ω → ℝ} {μ : Measure Ω} {T : ℝ} :
    IsCyclostationaryPeriodCont Y μ T ↔
      0 < T ∧
        (∀ t : ℝ, 0 ≤ t → MemLp (Y t) 2 μ) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ ω, Y t ω ∂μ = ∫ ω, Y (t + T) ω ∂μ) ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → cov[Y s, Y t; μ] = cov[Y (s + T), Y (t + T); μ]) := by
  rfl

/-- Continuous-time second-order cyclostationarity with fundamental (smallest positive) period
`T > 0` on `[0, ∞)`. -/
def IsSecondOrderCyclostationaryCont (Y : ℝ → Ω → ℝ) (μ : Measure Ω) (T : ℝ) : Prop :=
  IsLeast {p : ℝ | IsCyclostationaryPeriodCont Y μ p} T

theorem isSecondOrderCyclostationaryCont_def (Y : ℝ → Ω → ℝ) (μ : Measure Ω) (T : ℝ) :
    IsSecondOrderCyclostationaryCont Y μ T =
      IsLeast {p : ℝ | IsCyclostationaryPeriodCont Y μ p} T := by
  rfl

@[grind =]
theorem isSecondOrderCyclostationaryCont_iff {Y : ℝ → Ω → ℝ} {μ : Measure Ω} {T : ℝ} :
    IsSecondOrderCyclostationaryCont Y μ T ↔
      IsCyclostationaryPeriodCont Y μ T ∧
        ∀ p : ℝ, IsCyclostationaryPeriodCont Y μ p → T ≤ p := by
  rfl

/-- Modulating a continuous-time process `Z` on `[0, ∞)` having finite second moments, constant
mean, and `T`-invariant covariance by a deterministic `T`-periodic function `f` yields a process
with continuous-time cyclostationary period `T`. -/
theorem amplitudeModulatedCont_isCyclostationaryPeriodCont {f : ℝ → ℝ} {Z : ℝ → Ω → ℝ}
    {μ : Measure Ω} {T : ℝ} (hT : 0 < T) (hf : Function.Periodic f T)
    (hL2 : ∀ t : ℝ, 0 ≤ t → MemLp (Z t) 2 μ)
    (hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, Z t ω ∂μ = ∫ ω, Z 0 ω ∂μ)
    (hcov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → cov[Z (s + T), Z (t + T); μ] = cov[Z s, Z t; μ]) :
    IsCyclostationaryPeriodCont (amplitudeModulatedCont f Z) μ T := by
  rw [isCyclostationaryPeriodCont_iff]
  refine ⟨hT, fun t ht ↦ ?_, fun t ht ↦ ?_, fun s t hs ht ↦ ?_⟩
  · simpa only [amplitudeModulatedCont_def] using (hL2 t ht).const_mul (f t)
  · have htT : 0 ≤ t + T := by linarith
    simp only [amplitudeModulatedCont_apply, integral_const_mul, hf t, hmean t ht,
      hmean (t + T) htT]
  · change cov[f s • Z s, f t • Z t; μ] = cov[f (s + T) • Z (s + T), f (t + T) • Z (t + T); μ]
    rw [covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
      hf s, hf t, hcov s t hs ht]

/-- A natural number `T > 0` is a discrete-time second-order cyclostationary period of a stochastic
process `Y : ℕ → Ω → ℝ` with respect to `μ` if every marginal `Y n` belongs to `L²(μ)` and both the
expectation and autocovariance on `ℕ` are periodic with period `T`. -/
def IsCyclostationaryPeriodNat (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (T : ℕ) : Prop :=
  0 < T ∧
    (∀ n : ℕ, MemLp (Y n) 2 μ) ∧
    (∀ n : ℕ, ∫ ω, Y n ω ∂μ = ∫ ω, Y (n + T) ω ∂μ) ∧
    (∀ m n : ℕ, cov[Y m, Y n; μ] = cov[Y (m + T), Y (n + T); μ])

theorem isCyclostationaryPeriodNat_def (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (T : ℕ) :
    IsCyclostationaryPeriodNat Y μ T =
      (0 < T ∧
        (∀ n : ℕ, MemLp (Y n) 2 μ) ∧
        (∀ n : ℕ, ∫ ω, Y n ω ∂μ = ∫ ω, Y (n + T) ω ∂μ) ∧
        (∀ m n : ℕ, cov[Y m, Y n; μ] = cov[Y (m + T), Y (n + T); μ])) := by
  rfl

@[simp, grind =]
theorem isCyclostationaryPeriodNat_iff {Y : ℕ → Ω → ℝ} {μ : Measure Ω} {T : ℕ} :
    IsCyclostationaryPeriodNat Y μ T ↔
      0 < T ∧
        (∀ n : ℕ, MemLp (Y n) 2 μ) ∧
        (∀ n : ℕ, ∫ ω, Y n ω ∂μ = ∫ ω, Y (n + T) ω ∂μ) ∧
        (∀ m n : ℕ, cov[Y m, Y n; μ] = cov[Y (m + T), Y (n + T); μ]) := by
  rfl

/-- Discrete-time second-order cyclostationarity on `ℕ` with fundamental (smallest positive) period
`T > 0`. -/
def IsSecondOrderCyclostationaryNat (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (T : ℕ) : Prop :=
  IsLeast {p : ℕ | IsCyclostationaryPeriodNat Y μ p} T

theorem isSecondOrderCyclostationaryNat_def (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (T : ℕ) :
    IsSecondOrderCyclostationaryNat Y μ T =
      IsLeast {p : ℕ | IsCyclostationaryPeriodNat Y μ p} T := by
  rfl

@[grind =]
theorem isSecondOrderCyclostationaryNat_iff {Y : ℕ → Ω → ℝ} {μ : Measure Ω} {T : ℕ} :
    IsSecondOrderCyclostationaryNat Y μ T ↔
      IsCyclostationaryPeriodNat Y μ T ∧
        ∀ p : ℕ, IsCyclostationaryPeriodNat Y μ p → T ≤ p := by
  rfl

/-- Every discrete-time process `Y : ℕ → Ω → ℝ` admitting at least one cyclostationary period `T₀`
possesses a unique fundamental cyclostationary period `T` satisfying
`IsSecondOrderCyclostationaryNat Y μ T`. -/
theorem exists_isSecondOrderCyclostationaryNat_of_period {Y : ℕ → Ω → ℝ} {μ : Measure Ω}
    {T₀ : ℕ} (hT₀ : IsCyclostationaryPeriodNat Y μ T₀) :
    ∃! T : ℕ, IsSecondOrderCyclostationaryNat Y μ T := by
  classical
  have hex : ∃ p : ℕ, IsCyclostationaryPeriodNat Y μ p := ⟨T₀, hT₀⟩
  have hmin : IsSecondOrderCyclostationaryNat Y μ (Nat.find hex) := by
    rw [isSecondOrderCyclostationaryNat_iff]
    exact ⟨Nat.find_spec hex, fun p hp ↦ Nat.find_min' hex hp⟩
  refine ⟨Nat.find hex, hmin, fun T hT ↦ ?_⟩
  exact hT.unique hmin

/-- Modulating a weakly stationary process `Z : ℤ → Ω → ℝ` by a `T`-periodic deterministic sequence
`f : ℕ → ℝ` (`T > 0`) yields a discrete-time cyclostationary process with period `T`. -/
theorem amplitudeModulatedNat_isCyclostationaryPeriodNat {f : ℕ → ℝ} {Z : ℤ → Ω → ℝ}
    {μ : Measure Ω} {T : ℕ} (hT : 0 < T) (hf : ∀ n : ℕ, f (n + T) = f n)
    (hZ : IsWeaklyStationary Z μ) :
    IsCyclostationaryPeriodNat (amplitudeModulatedNat f Z) μ T := by
  rw [isCyclostationaryPeriodNat_iff]
  refine ⟨hT, fun n ↦ ?_, fun n ↦ ?_, fun m n ↦ ?_⟩
  · simpa only [amplitudeModulatedNat_def] using (hZ.memLp (n : ℤ)).const_mul (f n)
  · simp only [amplitudeModulatedNat_apply, integral_const_mul, hf n, hZ.integral_eq (n : ℤ),
      hZ.integral_eq ((n + T : ℕ) : ℤ)]
  · change cov[f m • Z (m : ℤ), f n • Z (n : ℤ); μ] =
        cov[f (m + T) • Z ((m + T : ℕ) : ℤ), f (n + T) • Z ((n + T : ℕ) : ℤ); μ]
    have hdiff : ((m + T : ℕ) : ℤ) - ((n + T : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := by push_cast; ring
    rw [covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
      hf m, hf n, hZ.cov_eq (m : ℤ) (n : ℤ), hZ.cov_eq ((m + T : ℕ) : ℤ) ((n + T : ℕ) : ℤ), hdiff]

end Cyclostationary

/-! ### 2. Two-Dimensional fBm and fGn Time-Domain Coordinate and Matrix Entry Interfaces -/

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  omega

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  decide

/-- `Fin 2`-indexed Hurst exponent pair `(H₁, H₂)` assigning `H₁` to coordinate `0` and `H₂` to
coordinate `1`. -/
def fbmHurst (H₁ H₂ : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then H₁ else H₂

theorem fbmHurst_def (H₁ H₂ : ℝ) :
    fbmHurst H₁ H₂ = fun j ↦ if j = 0 then H₁ else H₂ := by
  rfl

@[simp, grind =]
theorem fbmHurst_apply (H₁ H₂ : ℝ) (j : Fin 2) :
    fbmHurst H₁ H₂ j = if j = 0 then H₁ else H₂ := by
  rfl

/-- `2 × 2` covariance matrix entry `γ_{jk}(s, t) = Cov(Z_j(t), Z_k(s))` of moving-average
bivariate fractional Brownian motion indexed by `j, k : Fin 2`. -/
noncomputable def bivariateFbmCovEntry (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (s t : ℝ) : ℝ :=
  if j = 0 then
    if k = 0 then bivariateFbmCov kind H₁ H₁ 1 σ₁ σ₁ s t
    else bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t
  else
    if k = 0 then bivariateFbmCov kind H₂ H₁ ρ σ₂ σ₁ s t
    else bivariateFbmCov kind H₂ H₂ 1 σ₂ σ₂ s t

theorem bivariateFbmCovEntry_def :
    bivariateFbmCovEntry = fun kind H₁ H₂ ρ σ₁ σ₂ j k s t ↦
      if j = 0 then
        if k = 0 then bivariateFbmCov kind H₁ H₁ 1 σ₁ σ₁ s t
        else bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t
      else
        if k = 0 then bivariateFbmCov kind H₂ H₁ ρ σ₂ σ₁ s t
        else bivariateFbmCov kind H₂ H₂ 1 σ₂ σ₂ s t := by
  rfl

@[simp, grind =]
theorem bivariateFbmCovEntry_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (s t : ℝ) :
    bivariateFbmCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k s t =
      if j = 0 then
        if k = 0 then bivariateFbmCov kind H₁ H₁ 1 σ₁ σ₁ s t
        else bivariateFbmCov kind H₁ H₂ ρ σ₁ σ₂ s t
      else
        if k = 0 then bivariateFbmCov kind H₂ H₁ ρ σ₂ σ₁ s t
        else bivariateFbmCov kind H₂ H₂ 1 σ₂ σ₂ s t := by
  rfl

/-- Transpose symmetry `γ_{kj}(t, s) = γ_{jk}(s, t)` of `bivariateFbmCovEntry`. -/
theorem bivariateFbmCovEntry_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (s t : ℝ) :
    bivariateFbmCovEntry kind H₁ H₂ ρ σ₁ σ₂ k j t s =
      bivariateFbmCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k s t := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp only [bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, bivariateFbmCov_swap]

/-- `2 × 2` lag-`h` cross-covariance matrix entry `γ_{jk}^1(h) = Cov(b_j(n + h), b_k(n))` of
discrete-time bivariate fractional Gaussian noise indexed by `j, k : Fin 2` and `h : ℤ`. -/
noncomputable def bivariateFgnCovEntry (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (h : ℤ) : ℝ :=
  if j = 0 then
    if k = 0 then bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ h
    else bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h
  else
    if k = 0 then bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ h
    else bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ h

theorem bivariateFgnCovEntry_def :
    bivariateFgnCovEntry = fun kind H₁ H₂ ρ σ₁ σ₂ j k h ↦
      if j = 0 then
        if k = 0 then bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ h
        else bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h
      else
        if k = 0 then bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ h
        else bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ h := by
  rfl

@[simp, grind =]
theorem bivariateFgnCovEntry_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (h : ℤ) :
    bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h =
      if j = 0 then
        if k = 0 then bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ h
        else bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ h
      else
        if k = 0 then bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ h
        else bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ h := by
  rfl

/-- Lag-reflection transpose symmetry `γ_{kj}^1(h) = γ_{jk}^1(-h)` of `bivariateFgnCovEntry`. -/
theorem bivariateFgnCovEntry_neg_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (h : ℤ) :
    bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ k j h =
      bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k (-h) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl
  · simpa only [bivariateFgnCovEntry_apply, ↓reduceIte] using
      (bivariateFgnCov_neg_swap kind H₁ H₁ 1 σ₁ σ₁ h).symm
  · simpa only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, neg_neg] using
      bivariateFgnCov_neg_swap kind H₁ H₂ ρ σ₁ σ₂ (-h)
  · simpa only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, neg_neg] using
      bivariateFgnCov_neg_swap kind H₂ H₁ ρ σ₂ σ₁ (-h)
  · simpa only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte] using
      (bivariateFgnCov_neg_swap kind H₂ H₂ 1 σ₂ σ₂ h).symm

/-- Evenness `γ_{jj}^1(-h) = γ_{jj}^1(h)` of the diagonal entries of `bivariateFgnCovEntry`. -/
theorem bivariateFgnCovEntry_diag_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (h : ℤ) :
    bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j j (-h) =
      bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j j h :=
  (bivariateFgnCovEntry_neg_swap kind H₁ H₂ ρ σ₁ σ₂ j j h).symm

section StochasticProcesses

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

private lemma memLp_bivariateFbm_fst' (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) :
    MemLp (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1)
      2 (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFbm_apply]
  exact (Lp.memLp _).comp_measurePreserving measurePreserving_fst

private lemma memLp_bivariateFbm_snd' (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ t : ℝ) :
    MemLp (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2)
      2 (P₁.prod P₂) := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFbm_apply]
  have h1 : MemLp (fun ω : Ω₁ × Ω₂ ↦
      twoSidedWienerIntegral hpos₁ hneg₁ hind₁ (fbmMovingAverageLp kind σ₂ H₂ t) ω.1)
      2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun ω : Ω₁ × Ω₂ ↦
      twoSidedWienerIntegral hpos₂ hneg₂ hind₂ (fbmMovingAverageLp kind σ₂ H₂ t) ω.2)
      2 (P₁.prod P₂) := (Lp.memLp _).comp_measurePreserving measurePreserving_snd
  exact (h1.const_mul ρ).add (h2.const_mul (Real.sqrt (1 - ρ ^ 2)))

/-- `Fin 2`-indexed coordinate process `Z_j(t)` of moving-average bivariate fractional Brownian
motion on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
noncomputable def bivariateFbmCoord (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (t : ℝ) (ω : Ω₁ × Ω₂) : ℝ :=
  if j = 0 then
    (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1
  else
    (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2

theorem bivariateFbmCoord_def :
    bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ j t ω ↦
        if j = 0 then
          (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1
        else
          (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2 := by
  rfl

@[simp, grind =]
theorem bivariateFbmCoord_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (t : ℝ) (ω : Ω₁ × Ω₂) :
    bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j t ω =
      if j = 0 then
        (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1
      else
        (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2 := by
  rfl

/-- Every coordinate marginal `Z_j(t)` of bivariate fractional Brownian motion belongs to
`L²(P₁.prod P₂)`. -/
theorem memLp_bivariateFbmCoord (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (t : ℝ) :
    MemLp (bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j t)
      2 (P₁.prod P₂) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFbmCoord_def, ↓reduceIte] using
      memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t
  · simpa only [bivariateFbmCoord_def, fin2_one_ne_zero, ↓reduceIte] using
      memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t

/-- Every coordinate marginal `Z_j(t)` of bivariate fractional Brownian motion has zero mean. -/
theorem bivariateFbmCoord_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (t : ℝ) :
    ∫ ω, bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j t ω
      ∂(P₁.prod P₂) = 0 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hp := bivariateFbm_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t
  rw [show (fun ω ↦ bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω) =
      fun ω ↦ ((bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).1,
        (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω).2) from rfl,
    integral_pair
      ((memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
        t).integrable one_le_two)
      ((memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
        t).integrable one_le_two)] at hp
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFbmCoord_apply, ↓reduceIte] using (Prod.mk.inj hp).1
  · simpa only [bivariateFbmCoord_apply, fin2_one_ne_zero, ↓reduceIte] using (Prod.mk.inj hp).2

/-- Exact `2 × 2` covariance structure `Cov(Z_j(t), Z_k(s)) = γ_{jk}(s, t)` of causal and
well-balanced moving-average bivariate fractional Brownian motion for `H₁, H₂ ∈ (0, 1)` and
`|ρ| ≤ 1`. -/
theorem bivariateFbmCoord_covariance_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j k : Fin 2) (s t : ℝ) :
    cov[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j t,
        bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ k s;
        P₁.prod P₂] =
      bivariateFbmCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k s t := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl
  · simpa only [bivariateFbmCoord_def, bivariateFbmCovEntry_apply, ↓reduceIte] using
      bivariateFbm_covariance_fst_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 H₂ ρ
        σ₁ σ₂ s t
  · simpa only [bivariateFbmCoord_def, bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFbm_covariance_fst_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
        ρ σ₁ σ₂ s t
  · simpa only [bivariateFbmCoord_def, bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFbm_covariance_snd_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
        ρ σ₁ σ₂ s t
  · simpa only [bivariateFbmCoord_def, bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFbm_covariance_snd_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ hH₂0 hH₂1 hρ
        σ₁ σ₂ s t

private lemma bivariateFbmCov_self_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (σ : ℝ) :
    bivariateFbmCov kind H H 1 σ σ 1 1 = σ ^ 2 := by
  have h2H : H + H ≠ 0 := by linarith
  rw [bivariateFbmCov_apply, bivariateFbmWeight_self_one hH0 hH1,
    bivariateFbmWeight_self_one hH0 hH1, bivariateFbmWeight_self_one hH0 hH1]
  simp only [abs_one, Real.one_rpow, sub_self, abs_zero, Real.zero_rpow h2H]
  ring

/-- Unit-time marginal variance normalization `Var(Z_j(1)) = σ_j²` of causal and well-balanced
bivariate fractional Brownian motion for `H₁, H₂ ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem bivariateFbmCoord_variance_one (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j : Fin 2) :
    Var[bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j 1;
        P₁.prod P₂] =
      (if j = 0 then σ₁ else σ₂) ^ 2 := by
  rw [← covariance_self (memLp_bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
      σ₁ σ₂ j 1).aemeasurable,
    bivariateFbmCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      hρ σ₁ σ₂ j j 1 1]
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFbmCovEntry_apply, ↓reduceIte] using
      bivariateFbmCov_self_one hH₁0 hH₁1 kind σ₁
  · simpa only [bivariateFbmCovEntry_apply, fin2_one_ne_zero, ↓reduceIte] using
      bivariateFbmCov_self_one hH₂0 hH₂1 kind σ₂

/-- Unit-time marginal second-moment normalization `𝔼[(Z_j(1))²] = σ_j²` of causal and
well-balanced bivariate fractional Brownian motion for `H₁, H₂ ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem bivariateFbmCoord_second_moment_one (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j : Fin 2) :
    ∫ ω, (bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j 1 ω) ^ 2
      ∂(P₁.prod P₂) = (if j = 0 then σ₁ else σ₂) ^ 2 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  have hm := memLp_bivariateFbmCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j 1
  have hv := bivariateFbmCoord_variance_one hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1
    hH₂0 hH₂1 hρ σ₁ σ₂ j
  rw [variance_eq_sub hm, bivariateFbmCoord_integral_eq_zero] at hv
  simp only [Pi.pow_apply] at hv
  linarith

/-- Continuous-time lag-`τ` increment process `b_H^τ(t) = Z(t + τ) - Z(t)` of bivariate fractional
Brownian motion. -/
noncomputable def bivariateFgnLag (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ τ t : ℝ)
    (ω : Ω₁ × Ω₂) : ℝ × ℝ :=
  bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (t + τ) ω -
    bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω

theorem bivariateFgnLag_def :
    bivariateFgnLag hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ τ t ω ↦
        bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (t + τ) ω -
          bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω := by
  rfl

@[simp, grind =]
theorem bivariateFgnLag_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ τ t : ℝ)
    (ω : Ω₁ × Ω₂) :
    bivariateFgnLag hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ τ t ω =
      bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (t + τ) ω -
        bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ t ω := by
  rfl

/-- At unit lag `τ = 1` and integer time `t = n`, `bivariateFgnLag` coincides with discrete-time
`bivariateFgn`. -/
theorem bivariateFgnLag_one_intCast (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (n : ℤ)
    (ω : Ω₁ × Ω₂) :
    bivariateFgnLag hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ 1 (n : ℝ) ω =
      bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω := by
  rw [bivariateFgnLag_apply, bivariateFgn_apply]

/-- `Fin 2`-indexed coordinate process `b_{j,H}^1(n)` of discrete-time unit-lag bivariate
fractional Gaussian noise on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
noncomputable def bivariateFgnCoord (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (n : ℤ) (ω : Ω₁ × Ω₂) : ℝ :=
  if j = 0 then
    (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1
  else
    (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2

theorem bivariateFgnCoord_def :
    bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ =
      fun kind H₁ H₂ ρ σ₁ σ₂ j (n : ℤ) ω ↦
        if j = 0 then
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1
        else
          (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2 := by
  rfl

@[simp, grind =]
theorem bivariateFgnCoord_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (n : ℤ) (ω : Ω₁ × Ω₂) :
    bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j n ω =
      if j = 0 then
        (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1
      else
        (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2 := by
  rfl

private lemma memLp_bivariateFgn_fst' (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (n : ℤ) :
    MemLp (fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1)
      2 (P₁.prod P₂) := by
  have heq :
      (fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1) =
        (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          ((n : ℝ) + 1) ω).1) -
          (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
            (n : ℝ) ω).1) := by
    ext ω
    simp [bivariateFgn_apply]
  rw [heq]
  exact (memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
    ((n : ℝ) + 1)).sub
    (memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (n : ℝ))

private lemma memLp_bivariateFgn_snd' (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (n : ℤ) :
    MemLp (fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2)
      2 (P₁.prod P₂) := by
  have heq :
      (fun ω ↦ (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2) =
        (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
          ((n : ℝ) + 1) ω).2) -
          (fun ω ↦ (bivariateFbm hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
            (n : ℝ) ω).2) := by
    ext ω
    simp [bivariateFgn_apply]
  rw [heq]
  exact (memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
    ((n : ℝ) + 1)).sub
    (memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ (n : ℝ))

/-- Every coordinate marginal `b_{j,H}^1(n)` of discrete-time bivariate fractional Gaussian noise
belongs to `L²(P₁.prod P₂)`. -/
theorem memLp_bivariateFgnCoord (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (n : ℤ) :
    MemLp (bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j n)
      2 (P₁.prod P₂) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFgnCoord_def, ↓reduceIte] using
      memLp_bivariateFgn_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n
  · simpa only [bivariateFgnCoord_def, fin2_one_ne_zero, ↓reduceIte] using
      memLp_bivariateFgn_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n

private lemma bivariateFgn_fst_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (n : ℤ) :
    ∫ ω, (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).1
      ∂(P₁.prod P₂) = 0 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFgn_apply, Prod.fst_sub]
  rw [integral_sub
    ((memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
      ((n : ℝ) + 1)).integrable one_le_two)
    ((memLp_bivariateFbm_fst' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
      (n : ℝ)).integrable one_le_two)]
  have h1 := bivariateFbmCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
    σ₁ σ₂ 0 ((n : ℝ) + 1)
  have h0 := bivariateFbmCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
    σ₁ σ₂ 0 (n : ℝ)
  simp only [bivariateFbmCoord_apply, ↓reduceIte] at h1 h0
  rw [h1, h0, sub_self]

private lemma bivariateFgn_snd_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (n : ℤ) :
    ∫ ω, (bivariateFgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n ω).2
      ∂(P₁.prod P₂) = 0 := by
  have := hpos₁.isGaussianProcess.isProbabilityMeasure
  have := hpos₂.isGaussianProcess.isProbabilityMeasure
  simp only [bivariateFgn_apply, Prod.snd_sub]
  rw [integral_sub
    ((memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
      ((n : ℝ) + 1)).integrable one_le_two)
    ((memLp_bivariateFbm_snd' hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂
      (n : ℝ)).integrable one_le_two)]
  have h1 := bivariateFbmCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
    σ₁ σ₂ 1 ((n : ℝ) + 1)
  have h0 := bivariateFbmCoord_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ
    σ₁ σ₂ 1 (n : ℝ)
  simp only [bivariateFbmCoord_apply, fin2_one_ne_zero, ↓reduceIte] at h1 h0
  rw [h1, h0, sub_self]

/-- Every coordinate marginal `b_{j,H}^1(n)` of discrete-time bivariate fractional Gaussian noise
has zero mean. -/
theorem bivariateFgnCoord_integral_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (n : ℤ) :
    ∫ ω, bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j n ω
      ∂(P₁.prod P₂) = 0 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFgnCoord_apply, ↓reduceIte] using
      bivariateFgn_fst_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n
  · simpa only [bivariateFgnCoord_apply, fin2_one_ne_zero, ↓reduceIte] using
      bivariateFgn_snd_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ n

/-- Each coordinate process `b_{j,H}^1` of discrete-time bivariate fractional Gaussian noise is
weakly stationary on `(Ω₁ × Ω₂, P₁.prod P₂)` for `H₁, H₂ ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem bivariateFgnCoord_isWeaklyStationary (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j : Fin 2) :
    IsWeaklyStationary
      (bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j)
      (P₁.prod P₂) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · simpa only [bivariateFgnCoord_def, ↓reduceIte] using
      bivariateFgn_fst_isWeaklyStationary hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 H₂ ρ
        σ₁ σ₂
  · simpa only [bivariateFgnCoord_def, fin2_one_ne_zero, ↓reduceIte] using
      bivariateFgn_snd_isWeaklyStationary hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ hH₂0 hH₂1 hρ
        σ₁ σ₂

/-- Exact lag-`(t - s)` covariance structure `Cov(b_j(t), b_k(s)) = γ_{jk}^1(t - s)` of causal and
well-balanced discrete-time bivariate fractional Gaussian noise for `H₁, H₂ ∈ (0, 1)` and
`|ρ| ≤ 1`. -/
theorem bivariateFgnCoord_covariance_sub_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j k : Fin 2) (t s : ℤ) :
    cov[bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j t,
        bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ k s;
        P₁.prod P₂] =
      bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k (t - s) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl
  · simpa only [bivariateFgnCoord_def, bivariateFgnCovEntry_apply, ↓reduceIte] using
      bivariateFgn_covariance_fst_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 H₂ ρ
        σ₁ σ₂ t s
  · simpa only [bivariateFgnCoord_def, bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFgn_covariance_fst_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
        ρ σ₁ σ₂ t s
  · simpa only [bivariateFgnCoord_def, bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFgn_covariance_snd_fst hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
        ρ σ₁ σ₂ t s
  · simpa only [bivariateFgnCoord_def, bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
      using
      bivariateFgn_covariance_snd_snd hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ hH₂0 hH₂1 hρ
        σ₁ σ₂ t s

/-- Exact lag-`h` covariance structure `Cov(b_j(n + h), b_k(n)) = γ_{jk}^1(h)` of causal and
well-balanced discrete-time bivariate fractional Gaussian noise for `H₁, H₂ ∈ (0, 1)` and
`|ρ| ≤ 1`. -/
theorem bivariateFgnCoord_covariance_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j k : Fin 2) (n h : ℤ) :
    cov[bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j (n + h),
        bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ k n;
        P₁.prod P₂] =
      bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h := by
  simpa only [add_sub_cancel_left] using
    bivariateFgnCoord_covariance_sub_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0
      hH₂1 hρ σ₁ σ₂ j k (n + h) n

end StochasticProcesses

end Papers.arxiv_2604_22813
