module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBoyd
public import PaperLib.Probability.Distributions.LogConcaveMode
public import PaperLib.Probability.Distributions.NefChs
public import PaperLib.Probability.Distributions.PearsonIV.Arctan
public import PaperLib.Probability.Distributions.PearsonIV.Basic
public import PaperLib.Probability.Distributions.StudentTPolar
public import PaperLib.Probability.MonteCarlo.RejectionSampling

/-!
# Shared Definitions and Reparameterizations for `arXiv:2605.01586`

Provides canonical abbreviations (`public abbrev`) backing the paper's notation on `Mathlib`,
`TauCeti`, and `PaperLib` carriers, together with the paper-specific reparameterizations for
the Gaussian domination envelopes (§7), Boyd/Batir normalizing constant bounds (§8), symmetrized
acceptance ratios (§9), and Pearson IV–NEF-CHS conjugate Bayesian model (§12).
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Canonical Shared Carriers (`PaperLib`) -/

/-- Pearson IV normalizing constant `γ(a, s)` (`main.tex:243-245`). -/
public abbrev pearsonIVGamma : ℝ → ℝ → ℝ := ProbabilityTheory.pearsonIVConst

/-- Pearson IV probability density `f(x)` on `ℝ` (`main.tex:239`). -/
public abbrev pearsonIVDensity : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.pearsonIVPDFReal

/-- Pearson IV probability measure `P_{a, s}` on `ℝ` (`main.tex:248`). -/
public abbrev pearsonIVLaw : ℝ → ℝ → Measure ℝ := ProbabilityTheory.pearsonIVMeasure

/-- Arctan-mapped Pearson IV density `h(y)` supported on `[-π / 2, π / 2]` (`main.tex:420`). -/
public abbrev arctanPearsonIVPDFReal : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.pearsonIVArctanPDFReal

/-- Arctan-mapped Pearson IV probability measure on `ℝ` (`main.tex:417`). -/
public abbrev arctanPearsonIVMeasure : ℝ → ℝ → Measure ℝ :=
  ProbabilityTheory.pearsonIVArctanMeasure

/-- Skewed Cauchy quantile map `W` (`a = 1`, `main.tex:563-568`). -/
public abbrev skewedCauchyMap : ℝ → ℝ → ℝ := ProbabilityTheory.skewedCauchyQuantile

/-- Mode `m` of the arctan-mapped density `h` for `1 ≤ a` (`main.tex:435-437`). -/
public abbrev arctanMode : ℝ → ℝ → ℝ := ProbabilityTheory.pearsonIVArctanMode

/-- Markov kernel `μ ↦ NEF-CHS(μ, n)` (`main.tex:1221, 1232`). -/
public abbrev nefChsKernel : ℝ → Kernel ℝ ℝ := PaperLib.ProbabilityTheory.nefChsKernel

/-! ### 2. Paper-Specific Reparameterizations and Acceptance Ratios -/

/-- Mode slope parameter `β = s / (2 * (a - 1))` (`main.tex:437, 792`). -/
def arctanModeSlope (a s : ℝ) : ℝ := s / (2 * (a - 1))

/-- Definitional unfolding of `arctanModeSlope`. -/
theorem arctanModeSlope_def (a s : ℝ) : arctanModeSlope a s = s / (2 * (a - 1)) := by
  rw [arctanModeSlope]

/-- Gaussian domination scale `τ = √((a - 1) * (1 + β ^ 2))` (`main.tex:728, 792`). -/
def gaussianDomScale (a s : ℝ) : ℝ :=
  Real.sqrt ((a - 1) * (1 + arctanModeSlope a s ^ 2))

/-- Definitional unfolding of `gaussianDomScale`. -/
theorem gaussianDomScale_def (a s : ℝ) :
    gaussianDomScale a s = Real.sqrt ((a - 1) * (1 + arctanModeSlope a s ^ 2)) := by
  rw [gaussianDomScale]

/-- Asymptotic normalizing-constant core `γ*(a, s)` (`main.tex:953-958`). -/
def pearsonIVGammaStar (a s : ℝ) : ℝ :=
  ((a - 1 / 2) * (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) *
      Real.exp (-s * Real.arctan (s / (2 * a)))) /
    (Real.sqrt (Real.pi / Real.exp 1) * (1 + 1 / (2 * a)) ^ a * Real.sqrt a)

/-- Definitional unfolding of `pearsonIVGammaStar`. -/
theorem pearsonIVGammaStar_def (a s : ℝ) :
    pearsonIVGammaStar a s =
      ((a - 1 / 2) * (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) *
          Real.exp (-s * Real.arctan (s / (2 * a)))) /
        (Real.sqrt (Real.pi / Real.exp 1) * (1 + 1 / (2 * a)) ^ a * Real.sqrt a) := by
  rw [pearsonIVGammaStar]

/-- Upper bound `γ⁺(a, s)` on `γ(a, s)` (`main.tex:959`). -/
def pearsonIVGammaPlus (a s : ℝ) : ℝ :=
  pearsonIVGammaStar a s *
    ((1 + 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 /
      (Real.sqrt (1 + 1 / (6 * a)) * Real.sqrt (1 + 1 / (6 * (a + 1 / 2)))))

/-- Definitional unfolding of `pearsonIVGammaPlus`. -/
theorem pearsonIVGammaPlus_def (a s : ℝ) :
    pearsonIVGammaPlus a s =
      pearsonIVGammaStar a s *
        ((1 + 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 /
          (Real.sqrt (1 + 1 / (6 * a)) * Real.sqrt (1 + 1 / (6 * (a + 1 / 2))))) := by
  rw [pearsonIVGammaPlus]

/-- Lower bound `γ⁻(a, s)` on `γ(a, s)` (`main.tex:961-962`). -/
def pearsonIVGammaMinus (a s : ℝ) : ℝ :=
  pearsonIVGammaStar a s *
    ((1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 /
      (Real.sqrt (1 + 177 / 1000 / a) * Real.sqrt (1 + 177 / 1000 / (a + 1 / 2))))

/-- Definitional unfolding of `pearsonIVGammaMinus`. -/
theorem pearsonIVGammaMinus_def (a s : ℝ) :
    pearsonIVGammaMinus a s =
      pearsonIVGammaStar a s *
        ((1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 /
          (Real.sqrt (1 + 177 / 1000 / a) * Real.sqrt (1 + 177 / 1000 / (a + 1 / 2)))) := by
  rw [pearsonIVGammaMinus]

/-- Symmetrized folded density `η(z)` on `(0, π / 2)` (`main.tex:1000`). -/
def smallASymPDFReal (a s z : ℝ) : ℝ :=
  if 1 / 2 < a ∧ z ∈ Set.Ioo 0 (Real.pi / 2) then
    2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z)) * Real.sin z ^ (2 * (a - 1))
  else 0

/-- Definitional unfolding of `smallASymPDFReal`. -/
theorem smallASymPDFReal_def (a s z : ℝ) :
    smallASymPDFReal a s z =
      if 1 / 2 < a ∧ z ∈ Set.Ioo 0 (Real.pi / 2) then
        2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z)) * Real.sin z ^ (2 * (a - 1))
      else 0 := by
  rw [smallASymPDFReal]

/-- Repaired Algorithm 5 (`s ≥ 1`) acceptance ratio on `(0, π / 2)` (`main.tex:1023, 1083`). -/
def smallAAcceptRatioLargeS (a s z : ℝ) : ℝ :=
  ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
    (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a))

/-- Definitional unfolding of `smallAAcceptRatioLargeS`. -/
theorem smallAAcceptRatioLargeS_def (a s z : ℝ) :
    smallAAcceptRatioLargeS a s z =
      ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
        (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) := by
  rw [smallAAcceptRatioLargeS]

/-- Repaired Algorithm 5 (`0 ≤ s ≤ 1`) acceptance ratio on `(0, π / 2)` (`main.tex:1067, 1088`).
-/
def smallAAcceptRatioSmallS (a s z : ℝ) : ℝ :=
  Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
    (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a))

/-- Definitional unfolding of `smallAAcceptRatioSmallS`. -/
theorem smallAAcceptRatioSmallS_def (a s z : ℝ) :
    smallAAcceptRatioSmallS a s z =
      Real.exp (-s * z) * ((1 + Real.exp (-2 * s * (Real.pi / 2 - z))) / 2) *
        (2 * z / (Real.pi * Real.sin z)) ^ (2 * (1 - a)) := by
  rw [smallAAcceptRatioSmallS]

/-- Corrected Section 12 prior normalizing constant `K(μ₀, m₀)` with `Γ(m₀ + 1)`
(`main.tex:1197-1200`). -/
def bayesPriorConst (μ₀ m₀ : ℝ) : ℝ :=
  if 0 < m₀ + 1 then
    4 ^ (m₀ / 2) *
        ‖Complex.Gamma ((m₀ / 2 + 1 : ℝ) - (m₀ * μ₀ / 2 : ℝ) * Complex.I)‖ ^ 2 /
      (Real.pi * Real.Gamma (m₀ + 1))
  else 0

/-- Definitional unfolding of `bayesPriorConst`. -/
theorem bayesPriorConst_def (μ₀ m₀ : ℝ) :
    bayesPriorConst μ₀ m₀ =
      if 0 < m₀ + 1 then
        4 ^ (m₀ / 2) *
            ‖Complex.Gamma ((m₀ / 2 + 1 : ℝ) - (m₀ * μ₀ / 2 : ℝ) * Complex.I)‖ ^ 2 /
          (Real.pi * Real.Gamma (m₀ + 1))
      else 0 := by
  rw [bayesPriorConst]

/-- `Pearson IV(μ₀, m₀)` prior measure `P_{m₀ / 2 + 1, m₀ * μ₀}` (`main.tex:1203, 1236`). -/
def bayesPriorMeasure (μ₀ m₀ : ℝ) : Measure ℝ :=
  pearsonIVLaw (m₀ / 2 + 1) (m₀ * μ₀)

/-- Definitional unfolding of `bayesPriorMeasure`. -/
theorem bayesPriorMeasure_def (μ₀ m₀ : ℝ) :
    bayesPriorMeasure μ₀ m₀ = pearsonIVLaw (m₀ / 2 + 1) (m₀ * μ₀) := by
  rw [bayesPriorMeasure]

/-- Conjugate posterior location parameter `μ₁ = (m₀ * μ₀ + y) / (m₀ + n)` (`main.tex:1240`). -/
def bayesPosteriorLoc (μ₀ m₀ y n : ℝ) : ℝ := (m₀ * μ₀ + y) / (m₀ + n)

/-- Definitional unfolding of `bayesPosteriorLoc`. -/
theorem bayesPosteriorLoc_def (μ₀ m₀ y n : ℝ) :
    bayesPosteriorLoc μ₀ m₀ y n = (m₀ * μ₀ + y) / (m₀ + n) := by
  rw [bayesPosteriorLoc]

/-- Conjugate posterior sample-size parameter `m₁ = m₀ + n` (`main.tex:1240`). -/
def bayesPosteriorDf (m₀ n : ℝ) : ℝ := m₀ + n

/-- Definitional unfolding of `bayesPosteriorDf`. -/
theorem bayesPosteriorDf_def (m₀ n : ℝ) : bayesPosteriorDf m₀ n = m₀ + n := by
  rw [bayesPosteriorDf]

/-- Prior predictive density `Pearson IV--NEF-CHS(n, μ₀, m₀)` (`main.tex:1248`). -/
def pearsonIVNefChsPDFReal (n μ₀ m₀ y : ℝ) : ℝ :=
  if 0 < n ∧ 0 < m₀ + 1 then
    PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
      (bayesPriorConst μ₀ m₀ /
        bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n))
  else 0

/-- Definitional unfolding of `pearsonIVNefChsPDFReal`. -/
theorem pearsonIVNefChsPDFReal_def (n μ₀ m₀ y : ℝ) :
    pearsonIVNefChsPDFReal n μ₀ m₀ y =
      if 0 < n ∧ 0 < m₀ + 1 then
        PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          (bayesPriorConst μ₀ m₀ /
            bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n))
      else 0 := by
  rw [pearsonIVNefChsPDFReal]

/-- Prior predictive measure `Pearson IV--NEF-CHS(n, μ₀, m₀)` (`main.tex:1248, 1257`). -/
def pearsonIVNefChsMeasure (n μ₀ m₀ : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (pearsonIVNefChsPDFReal n μ₀ m₀ y))

/-- Definitional unfolding of `pearsonIVNefChsMeasure`. -/
theorem pearsonIVNefChsMeasure_def (n μ₀ m₀ : ℝ) :
    pearsonIVNefChsMeasure n μ₀ m₀ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (pearsonIVNefChsPDFReal n μ₀ m₀ y)) := by
  rw [pearsonIVNefChsMeasure]

end Papers.arxiv_2605_01586
