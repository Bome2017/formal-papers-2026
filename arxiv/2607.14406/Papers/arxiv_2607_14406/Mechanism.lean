module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_14406.Problem
public import TauCeti.Probability.Quantile

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Shifted-Log Gaussian Mechanism, Utility Calibration, and Privacy Budget

Formalization of the shifted-log Gaussian histogram mechanism, its exact pre-clipping expected
absolute multiplicative error and $-\sigma^2$ drift optimality, its closed-form all-order Rényi
divergence and count-dependent group-wise zCDP guarantee $v(n) = O(n^{-2})$, and the default shift
specialization $c = 1$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.14406».calibratedSigma`, `Papers.«arxiv-2607.14406».calibratedSigma_pos`,
  `Papers.«arxiv-2607.14406».cdf_gaussianReal_calibratedSigma`: quantile calibration of $\sigma$.
- `Papers.«arxiv-2607.14406».unprojectedLogGaussianLaw`,
  `Papers.«arxiv-2607.14406».clippedLogGaussianLaw`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianMechanism`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianBudget`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianBudget_nonneg`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianBudget_antitone`: coordinate laws, product
  histogram mechanism, and nonincreasing count-dependent zCDP budget $v(n)$.
- `Papers.«arxiv-2607.14406».expectedAbsMultError`,
  `Papers.«arxiv-2607.14406».expectedAbsMultError_eq`,
  `Papers.«arxiv-2607.14406».integral_abs_exp_sub_one_gaussianReal`,
  `Papers.«arxiv-2607.14406».hasDerivAt_expectedAbsMultError`,
  `Papers.«arxiv-2607.14406».strictAntiOn_expectedAbsMultError`,
  `Papers.«arxiv-2607.14406».strictMonoOn_expectedAbsMultError`,
  `Papers.«arxiv-2607.14406».isMinOn_expectedAbsMultError`,
  `Papers.«arxiv-2607.14406».strictMinOn_expectedAbsMultError`: expected absolute multiplicative
  error and strict global optimality of drift $a = \sigma^2$.
- `Papers.«arxiv-2607.14406».unprojectedLogGaussianLaw_utility_exact`,
  `Papers.«arxiv-2607.14406».clippedLogGaussianLaw_utility_le`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianMechanism_utility`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianMechanism_satisfiesRepairedUtility`: pre-clipping
  utility, clipping contraction, and `SatisfiesRepairedUtility` guarantee.
- `Papers.«arxiv-2607.14406».renyiDiv_unprojectedLogGaussianLaw`,
  `Papers.«arxiv-2607.14406».renyiDiv_clippedLogGaussianLaw_le`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianMechanism_isGroupZCDP`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianBudget_isBigO`,
  `Papers.«arxiv-2607.14406».tendsto_n_sq_shiftedLogGaussianBudget`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussian_default_shift_one`,
  `Papers.«arxiv-2607.14406».shiftedLogGaussianMechanism_main`: Rényi divergence, group-wise zCDP,
  $O(n^{-3})$ asymptotics, and $c = 1$ specialization.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`):
- `\label{sec:mechanism}` (`\eqref{eq:sigma}`--`\eqref{eq:vdef}`, `\label[theorem]{thm:main}`,
  `\label[corollary]{cor:c1}`): `calibratedSigma`, `unprojectedLogGaussianLaw`,
  `clippedLogGaussianLaw`, `shiftedLogGaussianMechanism`, `shiftedLogGaussianBudget`,
  `shiftedLogGaussianMechanism_utility`, `shiftedLogGaussianMechanism_isGroupZCDP`,
  `tendsto_n_sq_shiftedLogGaussianBudget`, `shiftedLogGaussianBudget_isBigO`,
  `shiftedLogGaussian_default_shift_one`, `shiftedLogGaussianMechanism_main`.
- `\label{sec:utility}` (`\label[lemma]{lem:l1}`, `\eqref{eq:l1identity}`,
  `\eqref{eq:utilityexact}`, Subsection 4.1): `integral_abs_exp_sub_one_gaussianReal`,
  `unprojectedLogGaussianLaw_utility_exact`, `clippedLogGaussianLaw_utility_le`,
  `expectedAbsMultError`, `expectedAbsMultError_eq`, `hasDerivAt_expectedAbsMultError`,
  `strictAntiOn_expectedAbsMultError`, `strictMonoOn_expectedAbsMultError`,
  `isMinOn_expectedAbsMultError`, `strictMinOn_expectedAbsMultError`.
- `\label{sec:privacy}` (`\eqref{eq:lognormal}`--`\eqref{eq:allpairrdp}`, lines 453--468):
  `renyiDiv_unprojectedLogGaussianLaw`, `renyiDiv_clippedLogGaussianLaw_le`,
  `shiftedLogGaussianMechanism_isGroupZCDP`, `shiftedLogGaussianBudget_isBigO`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped Asymptotics BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_14406

/-! ### Shifted-log Gaussian mechanism and count-dependent privacy budget -/

/-- Calibrated Gaussian noise scale $\sigma = \Phi^{-1}(1/2 + r_0 / (2(1 + c)))$. -/
noncomputable def calibratedSigma (r₀ c : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 / 2 + r₀ / (2 * (1 + c)))

/-- Definitional unfolding of `calibratedSigma`. -/
lemma calibratedSigma_def (r₀ c : ℝ) :
    calibratedSigma r₀ c = (gaussianReal 0 1).quantile (1 / 2 + r₀ / (2 * (1 + c))) := rfl

/-- Standard normal CDF evaluated at `calibratedSigma r₀ c`. -/
lemma cdf_gaussianReal_calibratedSigma {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hr₀c : r₀ < 1 + c) :
    cdf (gaussianReal 0 1) (calibratedSigma r₀ c) = 1 / 2 + r₀ / (2 * (1 + c)) := by
  have h1c : 0 < 1 + c := by linarith
  have hpos : 0 < r₀ / (2 * (1 + c)) := div_pos hr₀ (by positivity)
  have hhalf : r₀ / (2 * (1 + c)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact Measure.cdf_quantile (gaussianReal 0 1) hcont (by linarith) (by linarith)

/-- Positivity of `calibratedSigma r₀ c` for $0 < r_0 < 1 + c$ and $c > 0$. -/
lemma calibratedSigma_pos {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) (hr₀c : r₀ < 1 + c) :
    0 < calibratedSigma r₀ c := by
  have hpos : 0 < r₀ / (2 * (1 + c)) := div_pos hr₀ (by positivity)
  refine (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp ?_
  rw [cdf_gaussianReal_self 0 one_ne_zero, cdf_gaussianReal_calibratedSigma hr₀ hc hr₀c]; linarith

/-- Pre-clipping shifted log-Gaussian law $\mathcal{L}((n + c)\exp(\sigma Z - \sigma^2) - c)$. -/
noncomputable def unprojectedLogGaussianLaw (σ c : ℝ) (n : ℕ) : Measure ℝ :=
  (gaussianReal 0 1).map (fun z ↦ ((n : ℝ) + c) * Real.exp (σ * z - σ ^ 2) - c)

/-- Definitional unfolding of `unprojectedLogGaussianLaw`. -/
lemma unprojectedLogGaussianLaw_def (σ c : ℝ) (n : ℕ) :
    unprojectedLogGaussianLaw σ c n =
      (gaussianReal 0 1).map (fun z ↦ ((n : ℝ) + c) * Real.exp (σ * z - σ ^ 2) - c) := rfl

instance isProbabilityMeasure_unprojectedLogGaussianLaw (σ c : ℝ) (n : ℕ) :
    IsProbabilityMeasure (unprojectedLogGaussianLaw σ c n) := by
  rw [unprojectedLogGaussianLaw_def]; infer_instance

/-- Zero-clipped shifted log-Gaussian coordinate distribution. -/
noncomputable def clippedLogGaussianLaw (σ c : ℝ) (n : ℕ) : Measure ℝ :=
  (unprojectedLogGaussianLaw σ c n).map (fun y ↦ max y 0)

/-- Definitional unfolding of `clippedLogGaussianLaw`. -/
lemma clippedLogGaussianLaw_def (σ c : ℝ) (n : ℕ) :
    clippedLogGaussianLaw σ c n = (unprojectedLogGaussianLaw σ c n).map (fun y ↦ max y 0) := rfl

instance isProbabilityMeasure_clippedLogGaussianLaw (σ c : ℝ) (n : ℕ) :
    IsProbabilityMeasure (clippedLogGaussianLaw σ c n) := by
  rw [clippedLogGaussianLaw_def]; infer_instance

/-- Independent product shifted-log Gaussian histogram mechanism across $k$ groups. -/
noncomputable def shiftedLogGaussianMechanism (U : Type*) (k : ℕ) (groupOf : U → Fin k)
    (σ c : ℝ) (D : Multiset U) : Measure (Fin k → ℝ) :=
  Measure.pi (fun i ↦ clippedLogGaussianLaw σ c (groupCount groupOf i D))

/-- Definitional unfolding of `shiftedLogGaussianMechanism`. -/
lemma shiftedLogGaussianMechanism_def (U : Type*) (k : ℕ) (groupOf : U → Fin k)
    (σ c : ℝ) (D : Multiset U) :
    shiftedLogGaussianMechanism U k groupOf σ c D =
      Measure.pi (fun i ↦ clippedLogGaussianLaw σ c (groupCount groupOf i D)) := rfl

instance isProbabilityMeasure_shiftedLogGaussianMechanism (U : Type*) (k : ℕ)
    (groupOf : U → Fin k) (σ c : ℝ) (D : Multiset U) :
    IsProbabilityMeasure (shiftedLogGaussianMechanism U k groupOf σ c D) := by
  rw [shiftedLogGaussianMechanism_def]; infer_instance

/-- Count-dependent group-wise zCDP budget $v(n)$ of the shifted-log Gaussian mechanism. -/
noncomputable def shiftedLogGaussianBudget (σ c : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then (Real.log ((1 + c) / c)) ^ 2 / (2 * σ ^ 2)
  else (Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 / (2 * σ ^ 2)

/-- Definitional unfolding of `shiftedLogGaussianBudget`. -/
lemma shiftedLogGaussianBudget_def (σ c : ℝ) (n : ℕ) :
    shiftedLogGaussianBudget σ c n =
      if n ≤ 1 then (Real.log ((1 + c) / c)) ^ 2 / (2 * σ ^ 2)
      else (Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 / (2 * σ ^ 2) := rfl

@[simp, grind =]
lemma shiftedLogGaussianBudget_zero (σ c : ℝ) :
    shiftedLogGaussianBudget σ c 0 = (Real.log ((1 + c) / c)) ^ 2 / (2 * σ ^ 2) := by
  simp [shiftedLogGaussianBudget_def]

lemma shiftedLogGaussianBudget_one (σ c : ℝ) :
    shiftedLogGaussianBudget σ c 1 = (Real.log ((1 + c) / c)) ^ 2 / (2 * σ ^ 2) := by
  simp [shiftedLogGaussianBudget_def]

@[simp]
lemma shiftedLogGaussianBudget_of_one_le (σ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    shiftedLogGaussianBudget σ c n =
      (Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 / (2 * σ ^ 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simpa using shiftedLogGaussianBudget_one σ c
  · simp [shiftedLogGaussianBudget_def, not_le.mpr hgt]

/-- Nonnegativity of `shiftedLogGaussianBudget σ c n`. -/
lemma shiftedLogGaussianBudget_nonneg (σ c : ℝ) (n : ℕ) :
    0 ≤ shiftedLogGaussianBudget σ c n := by
  rw [shiftedLogGaussianBudget_def]; split_ifs <;> positivity

/-- For $c > 0$, `shiftedLogGaussianBudget σ c` is nonincreasing in the group count $n$. -/
lemma shiftedLogGaussianBudget_antitone (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    Antitone (shiftedLogGaussianBudget σ c) := by
  have hmono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      shiftedLogGaussianBudget σ c b ≤ shiftedLogGaussianBudget σ c a := by
    intro a b ha hab
    rw [shiftedLogGaussianBudget_of_one_le σ c ha,
      shiftedLogGaussianBudget_of_one_le σ c (ha.trans hab)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    have hda : 0 < (a : ℝ) - 1 + c := by linarith
    have hdb : 0 < (b : ℝ) - 1 + c := by linarith
    exact pow_le_pow_left₀ (Real.log_nonneg ((one_le_div hdb).mpr (by linarith)))
      (Real.log_le_log (by positivity) ((div_le_div_iff₀ hdb hda).mpr (by nlinarith))) 2
  intro n m hnm
  rcases le_or_gt m 1 with hm | hm
  · simp [shiftedLogGaussianBudget_def, hnm.trans hm, hm]
  · rcases le_or_gt n 1 with hn | hn
    · rw [shiftedLogGaussianBudget_def σ c n, ite_eq_left hn, ← shiftedLogGaussianBudget_one σ c]
      exact hmono le_rfl hm.le
    · exact hmono hn.le hnm

/-! ### Exact pre-clipping utility calibration and drift optimality -/

private lemma integrable_exp_sub_mul_gaussianReal (σ a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (σ * z - a)) (gaussianReal 0 1) := by
  have heq : (fun z : ℝ ↦ Real.exp (σ * z - a)) = fun z : ℝ ↦ Real.exp (-a) * Real.exp (σ * z) := by
    ext z; rw [show σ * z - a = -a + σ * z by ring, Real.exp_add]
  rw [heq]; exact (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).const_mul (Real.exp (-a))

/-- Integrability of $z \mapsto \lvert \exp(\sigma z - a) - 1 \rvert$ under $\mathcal{N}(0, 1)$. -/
lemma integrable_abs_exp_sub_mul_gaussianReal (σ a : ℝ) :
    Integrable (fun z : ℝ ↦ |Real.exp (σ * z - a) - 1|) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((integrable_exp_sub_mul_gaussianReal σ a).sub (integrable_const 1)).norm

/-- Expected absolute multiplicative error
$\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\lvert \exp(\sigma Z - a) - 1 \rvert$. -/
noncomputable def expectedAbsMultError (σ a : ℝ) : ℝ :=
  ∫ z : ℝ, |Real.exp (σ * z - a) - 1| ∂(gaussianReal 0 1)

/-- Definitional unfolding of `expectedAbsMultError`. -/
lemma expectedAbsMultError_def (σ a : ℝ) :
    expectedAbsMultError σ a = ∫ z : ℝ, |Real.exp (σ * z - a) - 1| ∂(gaussianReal 0 1) := rfl

private lemma gaussianPDFReal_zero_one_mul_exp (σ a z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (σ * z - a) =
      Real.exp (σ ^ 2 / 2 - a) * gaussianPDFReal σ 1 z := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add,
    show -z ^ 2 / 2 + (σ * z - a) = (σ ^ 2 / 2 - a) + -(z - σ) ^ 2 / 2 by ring, Real.exp_add]
  ring

private lemma setIntegral_exp_sub_mul_gaussianReal (σ a : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫ z in s, Real.exp (σ * z - a) ∂(gaussianReal 0 1) =
      Real.exp (σ ^ 2 / 2 - a) * ∫ z in s, gaussianPDFReal σ 1 z := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • s.indicator (fun z ↦ Real.exp (σ * z - a)) z) =
      s.indicator (fun z : ℝ ↦ Real.exp (σ ^ 2 / 2 - a) * gaussianPDFReal σ 1 z) := by
    ext z; by_cases hz : z ∈ s <;> simp [hz, smul_eq_mul, gaussianPDFReal_zero_one_mul_exp]
  rw [hind, integral_indicator hs, integral_const_mul]

/-- Closed-form evaluation of `expectedAbsMultError σ a` for $\sigma > 0$ and $a \in \mathbb{R}$. -/
theorem expectedAbsMultError_eq {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    expectedAbsMultError σ a =
      (2 * cdf (gaussianReal 0 1) (a / σ) - 1) -
        Real.exp (σ ^ 2 / 2 - a) * (2 * cdf (gaussianReal 0 1) (a / σ - σ) - 1) := by
  rw [expectedAbsMultError_def,
    ← integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (a / σ)))
      (integrable_abs_exp_sub_mul_gaussianReal σ a), Set.compl_Iic]
  have hexp := integrable_exp_sub_mul_gaussianReal σ a
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hle : ∫ z in Set.Iic (a / σ), |Real.exp (σ * z - a) - 1| ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (a / σ) -
        Real.exp (σ ^ 2 / 2 - a) * cdf (gaussianReal 0 1) (a / σ - σ) := by
    rw [setIntegral_congr_fun measurableSet_Iic fun z hz ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (by have := (le_div_iff₀' hσ).mp hz; linarith))), neg_sub],
      integral_sub h1.integrableOn hexp.integrableOn, setIntegral_const, smul_eq_mul, mul_one,
      ← cdf_eq_real, setIntegral_exp_sub_mul_gaussianReal σ a measurableSet_Iic,
      integral_Iic_gaussianPDFReal σ one_ne_zero (a / σ), cdf_gaussianReal_zero_one (a / σ - σ)]
    norm_num
  have hgt : ∫ z in Set.Ioi (a / σ), |Real.exp (σ * z - a) - 1| ∂(gaussianReal 0 1) =
      Real.exp (σ ^ 2 / 2 - a) * (1 - cdf (gaussianReal 0 1) (a / σ - σ)) -
        (1 - cdf (gaussianReal 0 1) (a / σ)) := by
    have hIoi1 : ∫ _ in Set.Ioi (a / σ), (1 : ℝ) ∂(gaussianReal 0 1) =
        1 - cdf (gaussianReal 0 1) (a / σ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one,
        measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (a / σ)]
      simp [cdf_gaussianReal_zero_one_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ abs_of_pos (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (by have := (div_lt_iff₀' hσ).mp hz; linarith))),
      integral_sub hexp.integrableOn h1.integrableOn, hIoi1,
      setIntegral_exp_sub_mul_gaussianReal σ a measurableSet_Ioi,
      integral_Ioi_gaussianPDFReal_eq_cdf σ one_ne_zero (a / σ),
      show (σ - a / σ) / √((1 : ℝ≥0) : ℝ) = -(a / σ - σ) by simp, cdf_gaussianReal_zero_one_neg]
  rw [hle, hgt]; ring

/-- **Exact absolute multiplicative error**: for $Z \sim \mathcal{N}(0, 1)$ and $\sigma > 0$,
$\mathbb{E}\lvert \exp(\sigma Z - \sigma^2) - 1 \rvert = 2\Phi(\sigma) - 1$. -/
theorem integral_abs_exp_sub_one_gaussianReal {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : ℝ, |Real.exp (σ * z - σ ^ 2) - 1| ∂(gaussianReal 0 1) =
      2 * cdf (gaussianReal 0 1) σ - 1 := by
  rw [← expectedAbsMultError_def, expectedAbsMultError_eq hσ (σ ^ 2),
    show σ ^ 2 / σ = σ by field_simp [hσ.ne'], sub_self, cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Derivative of $a \mapsto \mathbb{E}\lvert \exp(\sigma Z - a) - 1 \rvert$ for $\sigma > 0$. -/
theorem hasDerivAt_expectedAbsMultError {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    HasDerivAt (expectedAbsMultError σ)
      (Real.exp (σ ^ 2 / 2 - a) * (2 * cdf (gaussianReal 0 1) (a / σ - σ) - 1)) a := by
  have hfn : expectedAbsMultError σ = fun x ↦ (2 * cdf (gaussianReal 0 1) (x / σ) - 1) -
      Real.exp (σ ^ 2 / 2 - x) * (2 * cdf (gaussianReal 0 1) (x / σ - σ) - 1) :=
    funext fun x ↦ expectedAbsMultError_eq hσ x
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x / σ) (1 / σ) a := (hasDerivAt_id a).div_const σ
  have hA : HasDerivAt (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) (x / σ) - 1)
      (2 * (gaussianPDFReal 0 1 (a / σ) * (1 / σ))) a :=
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a / σ)).comp a hd1).const_mul 2).sub_const 1
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (σ ^ 2 / 2 - x))
      (Real.exp (σ ^ 2 / 2 - a) * (-1)) a := by
    simpa using ((hasDerivAt_id a).const_sub (σ ^ 2 / 2)).exp
  have hB : HasDerivAt (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) (x / σ - σ) - 1)
      (2 * (gaussianPDFReal 0 1 (a / σ - σ) * (1 / σ))) a :=
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a / σ - σ)).comp a
      (hd1.sub_const σ)).const_mul 2).sub_const 1
  have hcancel : Real.exp (σ ^ 2 / 2 - a) * gaussianPDFReal 0 1 (a / σ - σ) =
      gaussianPDFReal 0 1 (a / σ) := by
    have hmul := gaussianPDFReal_zero_one_mul_exp σ a (a / σ)
    have hshift : gaussianPDFReal σ 1 (a / σ) = gaussianPDFReal 0 1 (a / σ - σ) := by
      simpa using (gaussianPDFReal_sub (μ := 0) (v := 1) (a / σ) σ).symm
    rw [show σ * (a / σ) - a = 0 by field_simp [hσ.ne']; ring, Real.exp_zero, mul_one,
      hshift] at hmul
    exact hmul.symm
  convert hA.sub (hd_exp.mul hB) using 1
  rw [← hcancel]; ring

/-- For $\sigma > 0$, `expectedAbsMultError σ` is strictly decreasing on $(-\infty, \sigma^2]$. -/
theorem strictAntiOn_expectedAbsMultError {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (expectedAbsMultError σ) (Set.Iic (σ ^ 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic (σ ^ 2))
    (continuous_iff_continuousAt.mpr fun a ↦
      (hasDerivAt_expectedAbsMultError hσ a).continuousAt).continuousOn
    (fun a _ ↦ (hasDerivAt_expectedAbsMultError hσ a).hasDerivWithinAt) fun a ha ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at ha
  have hlt : a / σ - σ < 0 := by rw [sub_lt_zero, div_lt_iff₀ hσ]; simpa [sq] using ha
  have hcdf : cdf (gaussianReal 0 1) (a / σ - σ) < 1 / 2 := by
    simpa [cdf_gaussianReal_self 0 one_ne_zero] using strictMono_cdf_gaussianReal 0 one_ne_zero hlt
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

/-- For $\sigma > 0$, `expectedAbsMultError σ` is strictly increasing on $[\sigma^2, \infty)$. -/
theorem strictMonoOn_expectedAbsMultError {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (expectedAbsMultError σ) (Set.Ici (σ ^ 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (σ ^ 2))
    (continuous_iff_continuousAt.mpr fun a ↦
      (hasDerivAt_expectedAbsMultError hσ a).continuousAt).continuousOn
    (fun a _ ↦ (hasDerivAt_expectedAbsMultError hσ a).hasDerivWithinAt) fun a ha ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ha
  have hgt : 0 < a / σ - σ := by rw [sub_pos, lt_div_iff₀ hσ]; simpa [sq] using ha
  have hcdf : 1 / 2 < cdf (gaussianReal 0 1) (a / σ - σ) := by
    simpa [cdf_gaussianReal_self 0 one_ne_zero] using strictMono_cdf_gaussianReal 0 one_ne_zero hgt
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- For $\sigma > 0$, $a = \sigma^2$ is the unique strict global minimizer of
`expectedAbsMultError σ` on $\mathbb{R}$. -/
theorem strictMinOn_expectedAbsMultError {σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (expectedAbsMultError σ) Set.univ (σ ^ 2) ∧
      ∀ a : ℝ, a ≠ σ ^ 2 → expectedAbsMultError σ (σ ^ 2) < expectedAbsMultError σ a := by
  have hstrict : ∀ a : ℝ, a ≠ σ ^ 2 → expectedAbsMultError σ (σ ^ 2) < expectedAbsMultError σ a :=
    fun a ha ↦ by
      rcases lt_trichotomy a (σ ^ 2) with hlt | rfl | hgt
      · exact strictAntiOn_expectedAbsMultError hσ hlt.le Set.self_mem_Iic hlt
      · exact absurd rfl ha
      · exact strictMonoOn_expectedAbsMultError hσ Set.self_mem_Ici hgt.le hgt
  exact ⟨fun a _ ↦ (eq_or_ne a (σ ^ 2)).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict a h).le,
    hstrict⟩

/-- For $\sigma > 0$, $a = \sigma^2$ is a global minimizer of `expectedAbsMultError σ`. -/
theorem isMinOn_expectedAbsMultError {σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (expectedAbsMultError σ) Set.univ (σ ^ 2) :=
  (strictMinOn_expectedAbsMultError hσ).1

/-- Exact pre-clipping expected absolute error for arbitrary $\sigma > 0$ and $c > 0$. -/
theorem unprojectedLogGaussianLaw_utility_exact_of_pos {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y - (n : ℝ)|) (unprojectedLogGaussianLaw σ c n) ∧
      ∫ y : ℝ, |y - (n : ℝ)| ∂(unprojectedLogGaussianLaw σ c n) =
        ((n : ℝ) + c) * (2 * cdf (gaussianReal 0 1) σ - 1) := by
  have hnc : 0 < (n : ℝ) + c := by positivity
  have hcomp : ∀ z : ℝ, |(((n : ℝ) + c) * Real.exp (σ * z - σ ^ 2) - c) - (n : ℝ)| =
      ((n : ℝ) + c) * |Real.exp (σ * z - σ ^ 2) - 1| := fun z ↦ by
    rw [show (((n : ℝ) + c) * Real.exp (σ * z - σ ^ 2) - c) - (n : ℝ) =
      ((n : ℝ) + c) * (Real.exp (σ * z - σ ^ 2) - 1) by ring, abs_mul, abs_of_pos hnc]
  have hint_g : Integrable (fun z : ℝ ↦ |(((n : ℝ) + c) * Real.exp (σ * z - σ ^ 2) - c) - (n : ℝ)|)
      (gaussianReal 0 1) := by
    simp_rw [hcomp]; exact (integrable_abs_exp_sub_mul_gaussianReal σ (σ ^ 2)).const_mul _
  rw [unprojectedLogGaussianLaw_def]
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hint_g, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hcomp]
  rw [integral_const_mul, integral_abs_exp_sub_one_gaussianReal hσ]

/-- Exact pre-clipping expected absolute error under calibrated noise scale
$\sigma = \mathrm{calibratedSigma}\ r_0\ c$: $\mathbb{E}\lvert U_n - n \rvert =
\frac{r_0(n + c)}{1 + c}$. -/
theorem unprojectedLogGaussianLaw_utility_exact {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hr₀c : r₀ < 1 + c) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y - (n : ℝ)|)
        (unprojectedLogGaussianLaw (calibratedSigma r₀ c) c n) ∧
      ∫ y : ℝ, |y - (n : ℝ)| ∂(unprojectedLogGaussianLaw (calibratedSigma r₀ c) c n) =
        r₀ * ((n : ℝ) + c) / (1 + c) := by
  obtain ⟨hint, heq⟩ :=
    unprojectedLogGaussianLaw_utility_exact_of_pos (calibratedSigma_pos hr₀ hc hr₀c) hc n
  refine ⟨hint, heq.trans ?_⟩
  rw [cdf_gaussianReal_calibratedSigma hr₀ hc hr₀c]; field_simp [(by linarith : (1 + c) ≠ 0)]; ring

private lemma abs_max_zero_sub_le (y : ℝ) {x : ℝ} (hx : 0 ≤ x) : |max y 0 - x| ≤ |y - x| := by
  rcases le_total 0 y with hy | hy
  · simp [max_eq_left hy]
  · rw [max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hx, abs_of_nonpos (by linarith)]
    linarith

/-- Zero-clipping does not increase expected absolute error. -/
theorem clippedLogGaussianLaw_utility_le {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hr₀c : r₀ < 1 + c) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y - (n : ℝ)|) (clippedLogGaussianLaw (calibratedSigma r₀ c) c n) ∧
      ∫ y : ℝ, |y - (n : ℝ)| ∂(clippedLogGaussianLaw (calibratedSigma r₀ c) c n) ≤
        r₀ * ((n : ℝ) + c) / (1 + c) := by
  obtain ⟨hint_unproj, heq_unproj⟩ := unprojectedLogGaussianLaw_utility_exact hr₀ hc hr₀c n
  have hint_clip : Integrable (fun y : ℝ ↦ |max y 0 - (n : ℝ)|)
      (unprojectedLogGaussianLaw (calibratedSigma r₀ c) c n) :=
    hint_unproj.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_max_zero_sub_le y (Nat.cast_nonneg n))
  rw [clippedLogGaussianLaw_def]
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hint_clip, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop), ← heq_unproj]
  exact integral_mono hint_clip hint_unproj fun y ↦ abs_max_zero_sub_le y (Nat.cast_nonneg n)

private lemma mul_add_div_lt_mul_max {r₀ r c : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hc : 0 < c)
    (n : ℕ) :
    r₀ * ((n : ℝ) + c) / (1 + c) < r * max (n : ℝ) 1 := by
  have h1c : 0 < 1 + c := by linarith
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_add, zero_le_one, max_eq_right, mul_one]
    exact ((div_lt_iff₀ h1c).mpr (by nlinarith)).trans hr₀r
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    rw [max_eq_left hn1]
    have hfrac : ((n : ℝ) + c) / (1 + c) ≤ (n : ℝ) := by rw [div_le_iff₀ h1c]; nlinarith
    calc r₀ * ((n : ℝ) + c) / (1 + c) = r₀ * (((n : ℝ) + c) / (1 + c)) := by ring
      _ ≤ r₀ * (n : ℝ) := mul_le_mul_of_nonneg_left hfrac hr₀.le
      _ < r * (n : ℝ) := mul_lt_mul_of_pos_right hr₀r (by positivity)

/-- **Utility guarantee of the shifted-log Gaussian mechanism**: for $0 < r_0 < r \le 1$ and
$c > 0$, every group coordinate $i$ on dataset $D$ has integrable absolute error bounded by
$\frac{r_0(x_i(D) + c)}{1 + c} < r \max\{x_i(D), 1\}$. -/
theorem shiftedLogGaussianMechanism_utility {U : Type*} {k : ℕ} (groupOf : U → Fin k)
    {r₀ r c : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr : r ≤ 1) (hc : 0 < c) :
    (∀ (D : Multiset U) (i : Fin k),
      Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|)
        (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) ∧
      ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)|
        ∂(shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) ≤
        r₀ * ((groupCount groupOf i D : ℝ) + c) / (1 + c) ∧
      r₀ * ((groupCount groupOf i D : ℝ) + c) / (1 + c) <
        r * max (groupCount groupOf i D : ℝ) 1) ∧
    SatisfiesRepairedUtility groupOf
      (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c) r := by
  have hr₀c : r₀ < 1 + c := by linarith
  have hpt : ∀ (D : Multiset U) (i : Fin k),
      Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|)
        (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) ∧
      ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)|
        ∂(shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) ≤
        r₀ * ((groupCount groupOf i D : ℝ) + c) / (1 + c) ∧
      r₀ * ((groupCount groupOf i D : ℝ) + c) / (1 + c) <
        r * max (groupCount groupOf i D : ℝ) 1 := by
    intro D i; set n := groupCount groupOf i D
    obtain ⟨hint_i, hle_i⟩ := clippedLogGaussianLaw_utility_le hr₀ hc hr₀c n
    have hmp := measurePreserving_eval
      (fun j ↦ clippedLogGaussianLaw (calibratedSigma r₀ c) c (groupCount groupOf j D)) i
    have hint_pi : Integrable (fun y : Fin k → ℝ ↦ |y i - (n : ℝ)|)
        (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) := by
      rw [shiftedLogGaussianMechanism_def]; exact (hmp.integrable_comp (by fun_prop)).mpr hint_i
    have heq_pi : ∫ y : Fin k → ℝ, |y i - (n : ℝ)|
        ∂(shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c D) =
        ∫ z : ℝ, |z - (n : ℝ)| ∂(clippedLogGaussianLaw (calibratedSigma r₀ c) c n) := by
      rw [shiftedLogGaussianMechanism_def, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    exact ⟨hint_pi, heq_pi ▸ hle_i, mul_add_div_lt_mul_max hr₀ hr₀r hc n⟩
  exact ⟨hpt, (satisfiesRepairedUtility_def _ _ _).mpr
    fun D i ↦ ⟨(hpt D i).1, (hpt D i).2.1.trans_lt (hpt D i).2.2⟩⟩

/-- Re-packaging of `shiftedLogGaussianMechanism_utility` directly as `SatisfiesRepairedUtility`. -/
theorem shiftedLogGaussianMechanism_satisfiesRepairedUtility {U : Type*} {k : ℕ}
    (groupOf : U → Fin k) {r₀ r c : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr : r ≤ 1)
    (hc : 0 < c) :
    SatisfiesRepairedUtility groupOf
      (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c) r :=
  (shiftedLogGaussianMechanism_utility groupOf hr₀ hr₀r hr hc).2

/-! ### Exact Rényi divergence, group-wise zCDP, asymptotics, and default shift -/

private lemma unprojectedLogGaussianLaw_eq_map_exp {σ c : ℝ} (hc : 0 < c) (n : ℕ) :
    unprojectedLogGaussianLaw σ c n =
      (gaussianReal (Real.log ((n : ℝ) + c) - σ ^ 2) (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun w ↦ Real.exp w - c) := by
  have hnc : 0 < (n : ℝ) + c := by positivity
  have haff : (gaussianReal 0 1).map (fun z ↦ (Real.log ((n : ℝ) + c) - σ ^ 2) + σ * z) =
      gaussianReal (Real.log ((n : ℝ) + c) - σ ^ 2) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
    simp only [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  rw [← haff, Measure.map_map (by fun_prop) (by fun_prop), unprojectedLogGaussianLaw_def]
  congr 1; ext z; simp only [Function.comp_apply]
  rw [show Real.log ((n : ℝ) + c) - σ ^ 2 + σ * z =
    Real.log ((n : ℝ) + c) + (σ * z - σ ^ 2) by ring, Real.exp_add, Real.exp_log hnc]

private lemma renyiDiv_map_of_leftInverse {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ≥0∞} {g h : ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h) (hhg : h ∘ g = id) :
    renyiDiv α (μ.map g) (ν.map g) = renyiDiv α μ ν := by
  refine le_antisymm (renyiDiv_map_le α hg) ?_
  have hinv : ∀ ρ : Measure ℝ, (ρ.map g).map h = ρ := fun ρ ↦ by
    rw [Measure.map_map hh hg, hhg, Measure.map_id]
  calc renyiDiv α μ ν = renyiDiv α ((μ.map g).map h) ((ν.map g).map h) := by rw [hinv, hinv]
    _ ≤ renyiDiv α (μ.map g) (ν.map g) := renyiDiv_map_le α hh

/-- **All-pair pre-clipping Rényi divergence**: for $\sigma > 0$, $c > 0$, $\alpha > 0$, and
$n, m \in \mathbb{N}$,
$D_\alpha(U_n \Vert U_m) = \frac{\alpha}{2\sigma^2} \log^2\bigl(\frac{n + c}{m + c}\bigr)$. -/
theorem renyiDiv_unprojectedLogGaussianLaw {σ c α : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hα : 0 < α)
    (n m : ℕ) :
    renyiDiv (ENNReal.ofReal α) (unprojectedLogGaussianLaw σ c n)
        (unprojectedLogGaussianLaw σ c m) =
      ENNReal.ofReal (α * (Real.log (((n : ℝ) + c) / ((m : ℝ) + c))) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
  have hnc : (n : ℝ) + c ≠ 0 := (by positivity : (0 : ℝ) < (n : ℝ) + c).ne'
  have hmc : (m : ℝ) + c ≠ 0 := (by positivity : (0 : ℝ) < (m : ℝ) + c).ne'
  rw [unprojectedLogGaussianLaw_eq_map_exp hc n, unprojectedLogGaussianLaw_eq_map_exp hc m]
  refine (renyiDiv_map_of_leftInverse (by fun_prop)
    (Real.measurable_log.comp (measurable_id.add_const c)) (by ext w; simp)).trans ?_
  rw [renyiDiv_gaussianReal_same_var _ _ hv hα]
  congr 1
  have hdiff : (Real.log ((n : ℝ) + c) - σ ^ 2) - (Real.log ((m : ℝ) + c) - σ ^ 2) =
      Real.log (((n : ℝ) + c) / ((m : ℝ) + c)) := by rw [Real.log_div hnc hmc]; ring
  rw [hdiff]; rfl

/-- Zero-clipping post-processing bound on pairwise Rényi divergence. -/
theorem renyiDiv_clippedLogGaussianLaw_le {σ c α : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hα : 0 < α)
    (n m : ℕ) :
    renyiDiv (ENNReal.ofReal α) (clippedLogGaussianLaw σ c n) (clippedLogGaussianLaw σ c m) ≤
      ENNReal.ofReal (α * (Real.log (((n : ℝ) + c) / ((m : ℝ) + c))) ^ 2 / (2 * σ ^ 2)) := by
  rw [clippedLogGaussianLaw_def, clippedLogGaussianLaw_def,
    ← renyiDiv_unprojectedLogGaussianLaw hσ hc hα n m]
  exact renyiDiv_map_le (ENNReal.ofReal α) (by fun_prop)

private lemma log_ratio_sq_of_neighbor {a b : ℕ} {c : ℝ} (hc : 0 < c)
    (hcases : b = a + 1 ∨ a = b + 1) :
    (Real.log (((a : ℝ) + c) / ((b : ℝ) + c))) ^ 2 =
      (Real.log (((max a b : ℕ) + c) / ((max a b : ℕ) - 1 + c))) ^ 2 := by
  rcases hcases with rfl | rfl
  · have ha : (0 : ℝ) < (a : ℝ) + c := by positivity
    have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) + c := by positivity
    rw [Nat.max_eq_right (Nat.le_succ a), ← inv_div (((a + 1 : ℕ) : ℝ) + c) ((a : ℝ) + c),
      Real.log_inv, neg_sq, show (((a + 1 : ℕ) : ℝ) - 1 + c) = (a : ℝ) + c by push_cast; ring]
  · rw [Nat.max_eq_left (Nat.le_succ b),
      show (((b + 1 : ℕ) : ℝ) - 1 + c) = (b : ℝ) + c by push_cast; ring]

/-- **Count-dependent group-wise zCDP of the shifted-log Gaussian mechanism**: for $\sigma > 0$
and $c > 0$, `shiftedLogGaussianMechanism` satisfies `IsGroupZCDP` with budget
`shiftedLogGaussianBudget σ c`. -/
theorem shiftedLogGaussianMechanism_isGroupZCDP {U : Type*} {k : ℕ} (groupOf : U → Fin k)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    IsGroupZCDP groupOf (shiftedLogGaussianMechanism U k groupOf σ c)
      (shiftedLogGaussianBudget σ c) := by
  rw [isGroupZCDP_def]
  refine ⟨shiftedLogGaussianBudget_nonneg σ c, shiftedLogGaussianBudget_antitone σ hc, ?_⟩
  intro D D' i hadj α hα
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hdir : ∀ {A B : Multiset U}, NeighborInGroup groupOf i A B →
      renyiDiv (ENNReal.ofReal α) (shiftedLogGaussianMechanism U k groupOf σ c A)
        (shiftedLogGaussianMechanism U k groupOf σ c B) ≤
        ENNReal.ofReal (α * shiftedLogGaussianBudget σ c
          (max (groupCount groupOf i A) (groupCount groupOf i B))) := by
    intro A B hAB
    rw [shiftedLogGaussianMechanism_def, shiftedLogGaussianMechanism_def,
      renyiDiv_pi _ _ (ENNReal.ofReal_pos.mpr hα₀).ne']
    have hsum : (∑ j : Fin k,
        renyiDiv (ENNReal.ofReal α) (clippedLogGaussianLaw σ c (groupCount groupOf j A))
          (clippedLogGaussianLaw σ c (groupCount groupOf j B))) =
        renyiDiv (ENNReal.ofReal α) (clippedLogGaussianLaw σ c (groupCount groupOf i A))
          (clippedLogGaussianLaw σ c (groupCount groupOf i B)) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hAB.groupCount_eq_of_ne hji, renyiDiv_self]
    rw [hsum]
    refine (renyiDiv_clippedLogGaussianLaw_le hσ hc hα₀
      (groupCount groupOf i A) (groupCount groupOf i B)).trans_eq ?_
    congr 1
    rw [shiftedLogGaussianBudget_of_one_le σ c hAB.one_le_max_groupCount,
      log_ratio_sq_of_neighbor hc hAB.groupCount_cases]; ring
  exact max_le (hdir hadj) (by simpa only [max_comm] using hdir hadj.symm)

private lemma abs_log_one_add_inv_sub_inv_sq_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 3 ≤ n) :
    |(Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 - (1 / (n : ℝ)) ^ 2| ≤
      (24 + 6 * |1 - c|) * ((n : ℝ) ^ 3)⁻¹ := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden : 0 < (n : ℝ) - 1 + c := by linarith
  set u : ℝ := 1 / ((n : ℝ) - 1 + c)
  have hu_pos : 0 < u := div_pos zero_lt_one hden
  have hu_lt_half : u < 1 / 2 := by rw [div_lt_div_iff₀ hden two_pos]; linarith
  have hu_le_two_div : u ≤ 2 / (n : ℝ) := by rw [div_le_div_iff₀ hden hn_pos]; linarith
  have hlog_taylor : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    have ht := Real.abs_log_sub_add_sum_range_le
      (x := -u) (by rw [abs_neg, abs_of_pos hu_pos]; linarith) 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
      abs_neg, abs_of_pos hu_pos] at ht
    rw [show -u + Real.log (1 + u) = Real.log (1 + u) - u by ring] at ht
    calc |Real.log (1 + u) - u| ≤ u ^ (1 + 1) / (1 - u) := ht
      _ ≤ u ^ 2 / (1 / 2) := by
          norm_num; exact div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
      _ = 2 * u ^ 2 := by ring
  have hu_inv : |u - 1 / (n : ℝ)| ≤ 2 * |1 - c| / (n : ℝ) ^ 2 := by
    rw [show u - 1 / (n : ℝ) = (1 - c) / ((n : ℝ) * ((n : ℝ) - 1 + c)) by
      dsimp only [u]; field_simp [hden.ne', hn_pos.ne']; ring,
      abs_div, abs_of_pos (mul_pos hn_pos hden)]
    calc |1 - c| / ((n : ℝ) * ((n : ℝ) - 1 + c)) ≤ |1 - c| / ((n : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      _ = 2 * |1 - c| / (n : ℝ) ^ 2 := by ring
  have hdiff_le : |Real.log (1 + u) - 1 / (n : ℝ)| ≤ (8 + 2 * |1 - c|) / (n : ℝ) ^ 2 := by
    have hu_sq : 2 * u ^ 2 ≤ 8 / (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_le_two_div 2)
        zero_le_two).trans_eq (by ring)
    rw [add_div]; linarith [abs_sub_le (Real.log (1 + u)) u (1 / (n : ℝ))]
  have hsum_le : |Real.log (1 + u) + 1 / (n : ℝ)| ≤ 3 / (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hlog_le_u : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    rw [abs_of_nonneg (by positivity)]
    linarith [hlog_le_u.trans hu_le_two_div, show 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) by ring]
  rw [show ((n : ℝ) + c) / ((n : ℝ) - 1 + c) = 1 + u by
      dsimp only [u]; field_simp [hden.ne']; ring,
    show |(Real.log (1 + u)) ^ 2 - (1 / (n : ℝ)) ^ 2| =
      |Real.log (1 + u) - 1 / (n : ℝ)| * |Real.log (1 + u) + 1 / (n : ℝ)| by
      rw [← abs_mul]; congr 1; ring]
  exact (mul_le_mul hdiff_le hsum_le (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp [hn_pos.ne']; ring)

/-- **Asymptotic $O(n^{-3})$ remainder of the privacy budget**: for $\sigma > 0$ and $c > 0$,
$v(n) - \frac{1}{2\sigma^2 n^2} = O(n^{-3})$ as $n \to \infty$. -/
theorem shiftedLogGaussianBudget_isBigO {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    (fun n : ℕ ↦ shiftedLogGaussianBudget σ c n - 1 / (2 * σ ^ 2 * (n : ℝ) ^ 2))
      =O[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound ((24 + 6 * |1 - c|) / (2 * σ ^ 2)) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  rw [shiftedLogGaussianBudget_of_one_le σ c (by omega),
    show (Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 / (2 * σ ^ 2) -
        1 / (2 * σ ^ 2 * (n : ℝ) ^ 2) =
      ((Real.log (((n : ℝ) + c) / ((n : ℝ) - 1 + c))) ^ 2 - (1 / (n : ℝ)) ^ 2) / (2 * σ ^ 2) by
      field_simp [h2σ.ne']]
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos h2σ, abs_inv, abs_pow, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (abs_log_one_add_inv_sub_inv_sq_le hc hn) h2σ.le).trans_eq
    (by ring)

/-- **Leading inverse-square constant**: for $\sigma > 0$ and $c > 0$,
$\lim_{n \to \infty} n^2 v(n) = \frac{1}{2\sigma^2}$. -/
theorem tendsto_n_sq_shiftedLogGaussianBudget {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * shiftedLogGaussianBudget σ c n)
      Filter.atTop (nhds (1 / (2 * σ ^ 2))) := by
  obtain ⟨C, hC⟩ := (shiftedLogGaussianBudget_isBigO hσ hc).bound
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn_bound hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (n : ℝ) ^ 2 * shiftedLogGaussianBudget σ c n - 1 / (2 * σ ^ 2) =
      (n : ℝ) ^ 2 * (shiftedLogGaussianBudget σ c n - 1 / (2 * σ ^ 2 * (n : ℝ) ^ 2)) by
      field_simp [hn_pos.ne']]
  simp only [norm_mul, Real.norm_eq_abs, abs_abs, abs_of_pos (sq_pos_of_pos hn_pos)]
  simp only [Real.norm_eq_abs, abs_inv, abs_pow, Nat.abs_cast] at hn_bound
  exact (mul_le_mul_of_nonneg_left hn_bound (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])

/-- **Default shift specialization ($c = 1$)**: setting $c = 1$ yields
$\sigma = \Phi^{-1}(1/2 + r_0/4)$, $v(0) = v(1) = \frac{\log^2 2}{2\sigma^2}$, and
$v(n) = \frac{\log^2(1 + 1/n)}{2\sigma^2}$ for $n \ge 1$. -/
theorem shiftedLogGaussian_default_shift_one (r₀ σ : ℝ) :
    calibratedSigma r₀ 1 = (gaussianReal 0 1).quantile (1 / 2 + r₀ / 4) ∧
    shiftedLogGaussianBudget σ 1 0 = (Real.log 2) ^ 2 / (2 * σ ^ 2) ∧
    shiftedLogGaussianBudget σ 1 1 = (Real.log 2) ^ 2 / (2 * σ ^ 2) ∧
    ∀ {n : ℕ}, 1 ≤ n →
      shiftedLogGaussianBudget σ 1 n = (Real.log (1 + 1 / (n : ℝ))) ^ 2 / (2 * σ ^ 2) := by
  refine ⟨?_, ?_, ?_, fun {n} hn ↦ ?_⟩
  · rw [calibratedSigma_def]; norm_num
  · rw [shiftedLogGaussianBudget_zero]; norm_num
  · rw [shiftedLogGaussianBudget_one]; norm_num
  · rw [shiftedLogGaussianBudget_of_one_le σ 1 hn,
      show ((n : ℝ) + 1) / ((n : ℝ) - 1 + 1) = 1 + 1 / (n : ℝ) by
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]; ring]

/-- **Main mechanism guarantee**: for $0 < r_0 < r \le 1$ and $c > 0$, the shifted-log Gaussian
mechanism with $\sigma = \mathrm{calibratedSigma}\ r_0\ c$ satisfies `SatisfiesRepairedUtility`
at tolerance $r$ and `IsGroupZCDP` with nonincreasing budget $v(n) = \frac{1}{2\sigma^2 n^2} +
O(n^{-3})$. -/
theorem shiftedLogGaussianMechanism_main {U : Type*} {k : ℕ} (groupOf : U → Fin k)
    {r₀ r c : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr : r ≤ 1) (hc : 0 < c) :
    SatisfiesRepairedUtility groupOf
        (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c) r ∧
      IsGroupZCDP groupOf
        (shiftedLogGaussianMechanism U k groupOf (calibratedSigma r₀ c) c)
        (shiftedLogGaussianBudget (calibratedSigma r₀ c) c) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * shiftedLogGaussianBudget (calibratedSigma r₀ c) c n)
        Filter.atTop (nhds (1 / (2 * (calibratedSigma r₀ c) ^ 2))) ∧
      (fun n : ℕ ↦ shiftedLogGaussianBudget (calibratedSigma r₀ c) c n -
          1 / (2 * (calibratedSigma r₀ c) ^ 2 * (n : ℝ) ^ 2))
        =O[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) := by
  have hr₀c : r₀ < 1 + c := by linarith
  have hσ := calibratedSigma_pos hr₀ hc hr₀c
  exact ⟨shiftedLogGaussianMechanism_satisfiesRepairedUtility groupOf hr₀ hr₀r hr hc,
    shiftedLogGaussianMechanism_isGroupZCDP groupOf hσ hc,
    tendsto_n_sq_shiftedLogGaussianBudget hσ hc,
    shiftedLogGaussianBudget_isBigO hσ hc⟩

end Papers.arxiv_2607_14406
