module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and 1D Profile Calculus for the Naito--Okuda--Ouyang Dimple

Core one-dimensional profile functions, smoothness, iterated derivatives, ODE uniqueness, and
shared two-dimensional immersion and Cartesian graph carriers for Hao Wu, *The Naito--Okuda--Ouyang
Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
Residues* (`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **1D NOO profile functions**: `nooLog`, `nooQ`, `nooCosPsi`, `nooZPrime`, `nooHeight`,
  `nooLocalCurvatureIntegral`, `nooLocalHelfrichEnergy`, `nooFlux`.
- **1D limits, derivatives, smoothness, and ODE uniqueness**: `continuous_nooQ`,
  `tendsto_nooQ_zero`, `tendsto_nooZPrime_zero`, `exists_nooRadius`, `hasDerivAt_nooLog`,
  `hasDerivAt_nooQ`, `hasDerivAt_nooQ_deriv`, `hasDerivAt_nooQ_second_deriv`,
  `iteratedDeriv_two_nooQ`, `iteratedDeriv_three_nooQ`, `contDiffOn_nooQ`, `contDiffOn_nooZPrime`,
  `hasDerivAt_nooHeight`, `hasDerivAt_nooHeight_zero`, `eq_nooHeight_of_hasDerivAt_Ico`,
  `eq_nooHeight_of_hasDerivAt`.
- **2D Euclidean immersion and Cartesian graph carriers**: `Plane2`, `Space3`, `planeBasisVec`,
  `space3Vec`, `space3Cross`, `immersionMetric`, `areaDensity`, `unitNormal`, `secondFundMatrix`,
  `shapeMatrix`, `twoMeanCurvature`, `meanCurvature`, `gaussCurvature`, `secondFundNormSq`,
  `immersionLaplaceBeltrami`, `eulerLagrangeCH`, `helfrichEnergy`, `surfaceArea`, `orientedVolume`,
  `pointForcePotential`, `forcedHelfrichEnergy`, `nooCartesianHeight`, `nooGraphImmersion`,
  `nooAreaMeasure`.

## Source correspondence

- Section 2.1 (`\label{sec:variation}`, lines 90–152): `immersionMetric`, `areaDensity`,
  `unitNormal`, `secondFundMatrix`, `twoMeanCurvature`, `gaussCurvature`, `secondFundNormSq`,
  `immersionLaplaceBeltrami`, `eulerLagrangeCH`, `helfrichEnergy`, `surfaceArea`, `orientedVolume`.
- Section 2.3 (`\label{sec:interior}`, lines 217–228): `nooLog`, `nooQ`, `hasDerivAt_nooQ`,
  `iteratedDeriv_two_nooQ`, `iteratedDeriv_three_nooQ`.
- Section 2.4–2.5 (`\label{sec:residue}`, `\label{sec:models}`, lines 268–306): `nooFlux`,
  `pointForcePotential`, `forcedHelfrichEnergy`.
- Section 3.1 (`\label{sec:regularity}`, lines 364–414): `nooZPrime`, `nooHeight`,
  `eq_nooHeight_of_hasDerivAt_Ico`, `nooCartesianHeight`, `nooGraphImmersion`,
  `nooLocalCurvatureIntegral`, `nooLocalHelfrichEnergy`.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-! ### One-dimensional NOO profile definitions -/

/-- Logarithmic radial coordinate `L(ρ) = log (ρ / ρB)` of the NOO profile. -/
noncomputable def nooLog (ρB ρ : ℝ) : ℝ :=
  Real.log (ρ / ρB)

/-- Defining equation for `nooLog`. -/
theorem nooLog_def (ρB ρ : ℝ) : nooLog ρB ρ = Real.log (ρ / ρB) := by rfl

@[simp, grind =]
theorem nooLog_neg (ρB ρ : ℝ) : nooLog ρB (-ρ) = nooLog ρB ρ := by
  rw [nooLog_def, nooLog_def, neg_div, Real.log_neg_eq_log]

@[simp, grind =]
theorem nooLog_zero (ρB : ℝ) : nooLog ρB 0 = 0 := by
  rw [nooLog_def, zero_div, Real.log_zero]

@[simp, grind =]
theorem nooLog_self {ρB : ℝ} (hρB : ρB ≠ 0) : nooLog ρB ρB = 0 := by
  rw [nooLog_def, div_self hρB, Real.log_one]

@[simp, grind =]
theorem nooLog_one (ρ : ℝ) : nooLog 1 ρ = Real.log ρ := by
  rw [nooLog_def, div_one]

/-- Decomposition `nooLog ρB ρ = log ρ - log ρB` for nonzero `ρB` and `ρ`. -/
theorem nooLog_eq_sub {ρB ρ : ℝ} (hρB : ρB ≠ 0) (hρ : ρ ≠ 0) :
    nooLog ρB ρ = Real.log ρ - Real.log ρB := by
  rw [nooLog_def, Real.log_div hρ hρB]

/-- Sine of the contour tangent angle `q(ρ) = c₀ * ρ * L(ρ)` for the NOO profile. -/
noncomputable def nooQ (c₀ ρB ρ : ℝ) : ℝ :=
  c₀ * ρ * nooLog ρB ρ

/-- Defining equation for `nooQ`. -/
theorem nooQ_def (c₀ ρB ρ : ℝ) : nooQ c₀ ρB ρ = c₀ * ρ * nooLog ρB ρ := by rfl

@[simp, grind =]
theorem nooQ_zero (c₀ ρB : ℝ) : nooQ c₀ ρB 0 = 0 := by
  rw [nooQ_def, mul_zero, zero_mul]

@[simp, grind =]
theorem nooQ_zero_left (ρB ρ : ℝ) : nooQ 0 ρB ρ = 0 := by
  rw [nooQ_def, zero_mul, zero_mul]

@[simp, grind =]
theorem nooQ_neg (c₀ ρB ρ : ℝ) : nooQ c₀ ρB (-ρ) = -nooQ c₀ ρB ρ := by
  rw [nooQ_def, nooQ_def, nooLog_neg]
  ring

/-- Positive-branch cosine `cos ψ(ρ) = √(1 - q(ρ)²)` for the NOO profile. -/
noncomputable def nooCosPsi (c₀ ρB ρ : ℝ) : ℝ :=
  Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2)

/-- Defining equation for `nooCosPsi`. -/
theorem nooCosPsi_def (c₀ ρB ρ : ℝ) :
    nooCosPsi c₀ ρB ρ = Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) := by rfl

@[simp, grind =]
theorem nooCosPsi_zero (c₀ ρB : ℝ) : nooCosPsi c₀ ρB 0 = 1 := by
  rw [nooCosPsi_def, nooQ_zero]
  norm_num

@[simp, grind =]
theorem nooCosPsi_zero_left (ρB ρ : ℝ) : nooCosPsi 0 ρB ρ = 1 := by
  rw [nooCosPsi_def, nooQ_zero_left]
  norm_num

@[simp, grind =]
theorem nooCosPsi_neg (c₀ ρB ρ : ℝ) : nooCosPsi c₀ ρB (-ρ) = nooCosPsi c₀ ρB ρ := by
  rw [nooCosPsi_def, nooCosPsi_def, nooQ_neg, neg_sq]

/-- Slope `z'(ρ) = q(ρ) / √(1 - q(ρ)²)` of the axisymmetric generating curve. -/
noncomputable def nooZPrime (c₀ ρB ρ : ℝ) : ℝ :=
  nooQ c₀ ρB ρ / nooCosPsi c₀ ρB ρ

/-- Defining equation for `nooZPrime`. -/
theorem nooZPrime_def (c₀ ρB ρ : ℝ) :
    nooZPrime c₀ ρB ρ = nooQ c₀ ρB ρ / Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) := by rfl

/-- Ratio identity `nooZPrime c₀ ρB ρ = nooQ c₀ ρB ρ / nooCosPsi c₀ ρB ρ`. -/
theorem nooZPrime_eq_div_nooCosPsi (c₀ ρB ρ : ℝ) :
    nooZPrime c₀ ρB ρ = nooQ c₀ ρB ρ / nooCosPsi c₀ ρB ρ := by rfl

@[simp, grind =]
theorem nooZPrime_zero (c₀ ρB : ℝ) : nooZPrime c₀ ρB 0 = 0 := by
  rw [nooZPrime_def, nooQ_zero, zero_div]

@[simp, grind =]
theorem nooZPrime_zero_left (ρB ρ : ℝ) : nooZPrime 0 ρB ρ = 0 := by
  rw [nooZPrime_def, nooQ_zero_left, zero_div]

@[simp, grind =]
theorem nooZPrime_neg (c₀ ρB ρ : ℝ) : nooZPrime c₀ ρB (-ρ) = -nooZPrime c₀ ρB ρ := by
  rw [nooZPrime_def, nooZPrime_def, nooQ_neg, neg_sq, neg_div]

/-- Height profile `z(r) = z₀ + ∫₀ʳ z'(t) dt` of the axisymmetric NOO surface. -/
noncomputable def nooHeight (c₀ ρB z₀ r : ℝ) : ℝ :=
  z₀ + ∫ t in (0 : ℝ)..r, nooZPrime c₀ ρB t

/-- Defining equation for `nooHeight`. -/
theorem nooHeight_def (c₀ ρB z₀ r : ℝ) :
    nooHeight c₀ ρB z₀ r = z₀ + ∫ t in (0 : ℝ)..r, nooZPrime c₀ ρB t := by rfl

@[simp, grind =]
theorem nooHeight_zero (c₀ ρB z₀ : ℝ) : nooHeight c₀ ρB z₀ 0 = z₀ := by
  rw [nooHeight_def, intervalIntegral.integral_same, add_zero]

@[simp, grind =]
theorem nooHeight_zero_left (ρB z₀ r : ℝ) : nooHeight 0 ρB z₀ r = z₀ := by
  simp [nooHeight_def]

@[simp, grind =]
theorem nooHeight_neg (c₀ ρB z₀ r : ℝ) : nooHeight c₀ ρB z₀ (-r) = nooHeight c₀ ρB z₀ r := by
  rw [nooHeight_def, nooHeight_def]
  have hint :
      (∫ t in (0 : ℝ)..(-r), nooZPrime c₀ ρB t) = ∫ t in (0 : ℝ)..r, nooZPrime c₀ ρB t := by
    have hcomp :=
      intervalIntegral.integral_comp_neg (f := nooZPrime c₀ ρB) (a := (0 : ℝ)) (b := r)
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm (-r) 0, ← hcomp]
    simp only [nooZPrime_neg, intervalIntegral.integral_neg, neg_neg]
  rw [hint]

/-- Local radial squared second fundamental form integral `2π c₀² ∫₀^ε r((L+1)² + L²)/cos ψ dr`. -/
noncomputable def nooLocalCurvatureIntegral (c₀ ρB ε : ℝ) : ℝ :=
  2 * Real.pi * c₀ ^ 2 *
    ∫ r in (0 : ℝ)..ε,
      r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2) / Real.sqrt (1 - nooQ c₀ ρB r ^ 2)

/-- Defining equation for `nooLocalCurvatureIntegral`. -/
theorem nooLocalCurvatureIntegral_def (c₀ ρB ε : ℝ) :
    nooLocalCurvatureIntegral c₀ ρB ε =
      2 * Real.pi * c₀ ^ 2 *
        ∫ r in (0 : ℝ)..ε,
          r * ((nooLog ρB r + 1) ^ 2 + nooLog ρB r ^ 2) / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) := by
  rfl

@[simp, grind =]
theorem nooLocalCurvatureIntegral_zero (c₀ ρB : ℝ) :
    nooLocalCurvatureIntegral c₀ ρB 0 = 0 := by
  rw [nooLocalCurvatureIntegral_def, intervalIntegral.integral_same, mul_zero]

@[simp, grind =]
theorem nooLocalCurvatureIntegral_zero_left (ρB ε : ℝ) :
    nooLocalCurvatureIntegral 0 ρB ε = 0 := by
  rw [nooLocalCurvatureIntegral_def]
  ring

/-- Local radial Canham--Helfrich bending energy `4π κ c₀² ∫₀^ε r L² / cos ψ dr`. -/
noncomputable def nooLocalHelfrichEnergy (κ c₀ ρB ε : ℝ) : ℝ :=
  4 * Real.pi * κ * c₀ ^ 2 *
    ∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2)

/-- Defining equation for `nooLocalHelfrichEnergy`. -/
theorem nooLocalHelfrichEnergy_def (κ c₀ ρB ε : ℝ) :
    nooLocalHelfrichEnergy κ c₀ ρB ε =
      4 * Real.pi * κ * c₀ ^ 2 *
        ∫ r in (0 : ℝ)..ε, r * nooLog ρB r ^ 2 / Real.sqrt (1 - nooQ c₀ ρB r ^ 2) := by
  rfl

@[simp, grind =]
theorem nooLocalHelfrichEnergy_zero (κ c₀ ρB : ℝ) :
    nooLocalHelfrichEnergy κ c₀ ρB 0 = 0 := by
  rw [nooLocalHelfrichEnergy_def, intervalIntegral.integral_same, mul_zero]

@[simp, grind =]
theorem nooLocalHelfrichEnergy_zero_left (κ ρB ε : ℝ) :
    nooLocalHelfrichEnergy κ 0 ρB ε = 0 := by
  rw [nooLocalHelfrichEnergy_def]
  ring

@[simp, grind =]
theorem nooLocalHelfrichEnergy_zero_kappa (c₀ ρB ε : ℝ) :
    nooLocalHelfrichEnergy 0 c₀ ρB ε = 0 := by
  rw [nooLocalHelfrichEnergy_def, mul_zero, zero_mul, zero_mul]

/-- Boundary conormal stress flux `4π c₀ √(1 - q(ε)²)` across `∂D_ε`. -/
noncomputable def nooFlux (c₀ ρB ε : ℝ) : ℝ :=
  4 * Real.pi * c₀ * Real.sqrt (1 - nooQ c₀ ρB ε ^ 2)

/-- Defining equation for `nooFlux`. -/
theorem nooFlux_def (c₀ ρB ε : ℝ) :
    nooFlux c₀ ρB ε = 4 * Real.pi * c₀ * Real.sqrt (1 - nooQ c₀ ρB ε ^ 2) := by rfl

@[simp, grind =]
theorem nooFlux_zero (c₀ ρB : ℝ) : nooFlux c₀ ρB 0 = 4 * Real.pi * c₀ := by
  rw [nooFlux_def, nooQ_zero]
  norm_num

@[simp, grind =]
theorem nooFlux_zero_left (ρB ε : ℝ) : nooFlux 0 ρB ε = 0 := by
  rw [nooFlux_def, mul_zero, zero_mul]

/-! ### Continuity, safe radius, derivatives, smoothness, and ODE uniqueness -/

private lemma nooQ_eq_formula (c₀ : ℝ) {ρB : ℝ} (hρB : ρB ≠ 0) (ρ : ℝ) :
    nooQ c₀ ρB ρ = c₀ * (ρ * Real.log ρ - Real.log ρB * ρ) := by
  rw [nooQ_def]
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · rw [nooLog_eq_sub hρB hρ]
    ring

private lemma sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

/-- For `ρB > 0`, `nooQ c₀ ρB` is continuous on all of `ℝ` (vanishing at `0`). -/
theorem continuous_nooQ (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) : Continuous (nooQ c₀ ρB) := by
  have hfn : nooQ c₀ ρB = fun ρ ↦ c₀ * (ρ * Real.log ρ - Real.log ρB * ρ) :=
    funext (nooQ_eq_formula c₀ hρB.ne')
  rw [hfn]
  exact continuous_const.mul (Real.continuous_mul_log.sub (continuous_const.mul continuous_id))

/-- For `ρB > 0`, `nooCosPsi c₀ ρB` is continuous on all of `ℝ`. -/
theorem continuous_nooCosPsi (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) : Continuous (nooCosPsi c₀ ρB) := by
  have hfn : nooCosPsi c₀ ρB = fun ρ ↦ Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) :=
    funext (nooCosPsi_def c₀ ρB)
  rw [hfn]
  exact (continuous_const.sub ((continuous_nooQ c₀ hρB).pow 2)).sqrt

/-- As `ρ → 0⁺`, `nooQ c₀ ρB ρ → 0`. -/
theorem tendsto_nooQ_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (nooQ c₀ ρB) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (nooQ c₀ ρB) (𝓝 0) (𝓝 0) := by
    simpa only [nooQ_zero] using (continuous_nooQ c₀ hρB).tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds

/-- As `ρ → 0⁺`, `nooZPrime c₀ ρB ρ → 0`. -/
theorem tendsto_nooZPrime_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (nooZPrime c₀ ρB) (𝓝[>] 0) (𝓝 0) := by
  have hfun : nooZPrime c₀ ρB = fun ρ ↦ nooQ c₀ ρB ρ / Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) :=
    funext (nooZPrime_def c₀ ρB)
  rw [hfun]
  have hq := tendsto_nooQ_zero c₀ hρB
  have hden : Tendsto (fun ρ ↦ Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ρ ↦ 1 - nooQ c₀ ρB ρ ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq.pow 2)
    simpa using h1.sqrt
  have hdiv : Tendsto (fun ρ ↦ nooQ c₀ ρB ρ / Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2))
      (𝓝[>] 0) (𝓝 (0 / 1)) := hq.div hden one_ne_zero
  simpa using hdiv

/-- For any `c₀`, `ρB > 0`, and threshold `qmax ∈ (0, 1)`, there exists `R > 0` such that
`|nooQ c₀ ρB ρ| ≤ qmax` on `(0, R]`. -/
theorem exists_nooRadius (c₀ : ℝ) {ρB qmax : ℝ} (hρB : 0 < ρB) (hqmax : qmax ∈ Ioo 0 1) :
    ∃ R > 0, ∀ ρ ∈ Ioc 0 R, |nooQ c₀ ρB ρ| ≤ qmax := by
  have hmem : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), |nooQ c₀ ρB ρ| ≤ qmax := by
    have hball : Icc (-qmax) qmax ∈ 𝓝 (0 : ℝ) :=
      Icc_mem_nhds (neg_lt_zero.mpr hqmax.1) hqmax.1
    filter_upwards [(tendsto_nooQ_zero c₀ hρB).eventually hball] with ρ hρ
    exact abs_le.mpr hρ
  rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hmem with ⟨R, hR0, hRsub⟩
  exact ⟨R, hR0, fun ρ hρ ↦ hRsub hρ⟩

/-- Positivity of `nooCosPsi c₀ ρB ρ` when `|nooQ c₀ ρB ρ| < 1`. -/
theorem nooCosPsi_pos_of_abs_lt_one {c₀ ρB ρ : ℝ} (hq : |nooQ c₀ ρB ρ| < 1) :
    0 < nooCosPsi c₀ ρB ρ := by
  rw [nooCosPsi_def]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_of_abs_lt_one hq))

private lemma sqrt_one_sub_nooQ_sq_ne_zero {c₀ ρB ε : ℝ}
    (hq : ∀ ρ ∈ Ioc 0 ε, |nooQ c₀ ρB ρ| < 1) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ε) :
    Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) ≠ 0 := by
  have hqabs : |nooQ c₀ ρB ρ| < 1 := by
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
    · simp
    · exact hq ρ ⟨hρ0, hρ.2⟩
  exact (Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_of_abs_lt_one hqabs))).ne'

/-- If `|nooQ c₀ ρB| < 1` on `(0, ε]`, then `nooZPrime c₀ ρB` is continuous on `[0, ε]`. -/
theorem continuousOn_nooZPrime {c₀ ρB ε : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioc 0 ε, |nooQ c₀ ρB ρ| < 1) :
    ContinuousOn (nooZPrime c₀ ρB) (Icc 0 ε) := by
  have hfun : nooZPrime c₀ ρB = fun ρ ↦ nooQ c₀ ρB ρ / nooCosPsi c₀ ρB ρ :=
    funext (nooZPrime_eq_div_nooCosPsi c₀ ρB)
  rw [hfun]
  exact (continuous_nooQ c₀ hρB).continuousOn.div (continuous_nooCosPsi c₀ hρB).continuousOn
    fun ρ hρ ↦ by
      rw [nooCosPsi_def]
      exact sqrt_one_sub_nooQ_sq_ne_zero hq hρ

/-- Derivative of `nooLog ρB` at `ρ > 0` for `ρB > 0`. -/
theorem hasDerivAt_nooLog {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    HasDerivAt (nooLog ρB) (1 / ρ) ρ := by
  have heq : nooLog ρB =ᶠ[𝓝 ρ] fun t ↦ Real.log t - Real.log ρB := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht
    exact nooLog_eq_sub hρB.ne' (ne_of_gt ht)
  have hd : HasDerivAt (fun t ↦ Real.log t - Real.log ρB) (1 / ρ) ρ := by
    simpa only [one_div] using (Real.hasDerivAt_log hρ.ne').sub_const (Real.log ρB)
  exact hd.congr_of_eventuallyEq heq

/-- First derivative of `nooQ c₀ ρB` at `ρ > 0`: `q'(ρ) = c₀ * (L(ρ) + 1)`. -/
theorem hasDerivAt_nooQ (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    HasDerivAt (nooQ c₀ ρB) (c₀ * (nooLog ρB ρ + 1)) ρ := by
  have hfun : nooQ c₀ ρB = fun t ↦ c₀ * t * nooLog ρB t := funext (nooQ_def c₀ ρB)
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ c₀ * t * nooLog ρB t)
      (c₀ * 1 * nooLog ρB ρ + c₀ * ρ * (1 / ρ)) ρ :=
    ((hasDerivAt_id ρ).const_mul c₀).mul (hasDerivAt_nooLog hρB hρ)
  convert hd using 1
  field_simp [hρ.ne']

/-- Pointwise evaluation of `deriv (nooQ c₀ ρB)` on `(0, ∞)`. -/
theorem deriv_nooQ (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    deriv (nooQ c₀ ρB) ρ = c₀ * (nooLog ρB ρ + 1) :=
  (hasDerivAt_nooQ c₀ hρB hρ).deriv

/-- Second derivative of `nooQ c₀ ρB` at `ρ > 0`: `q''(ρ) = c₀ / ρ`. -/
theorem hasDerivAt_nooQ_deriv (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    HasDerivAt (deriv (nooQ c₀ ρB)) (c₀ / ρ) ρ := by
  have heq : deriv (nooQ c₀ ρB) =ᶠ[𝓝 ρ] fun t ↦ c₀ * (nooLog ρB t + 1) := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht
    exact deriv_nooQ c₀ hρB ht
  have hd := ((hasDerivAt_nooLog hρB hρ).add_const 1).const_mul c₀
  have hd' : HasDerivAt (fun t ↦ c₀ * (nooLog ρB t + 1)) (c₀ / ρ) ρ := by
    convert hd using 1
    ring
  exact hd'.congr_of_eventuallyEq heq

/-- Pointwise evaluation of `deriv (deriv (nooQ c₀ ρB))` on `(0, ∞)`. -/
theorem deriv_deriv_nooQ (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    deriv (deriv (nooQ c₀ ρB)) ρ = c₀ / ρ :=
  (hasDerivAt_nooQ_deriv c₀ hρB hρ).deriv

/-- Third derivative of `nooQ c₀ ρB` at `ρ > 0`: `q'''(ρ) = -c₀ / ρ²`. -/
theorem hasDerivAt_nooQ_second_deriv (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    HasDerivAt (deriv (deriv (nooQ c₀ ρB))) (-c₀ / ρ ^ 2) ρ := by
  have heq : deriv (deriv (nooQ c₀ ρB)) =ᶠ[𝓝 ρ] fun t ↦ c₀ / t := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht
    exact deriv_deriv_nooQ c₀ hρB ht
  have hinv : HasDerivAt (fun t : ℝ ↦ c₀ * t⁻¹) (c₀ * -(ρ ^ 2)⁻¹) ρ :=
    (hasDerivAt_inv hρ.ne').const_mul c₀
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ / t) (-c₀ / ρ ^ 2) ρ := by
    convert hinv using 1
    · ext t; exact div_eq_mul_inv c₀ t
    · ring
  exact hd.congr_of_eventuallyEq heq

/-- Evaluation of `iteratedDeriv 2 (nooQ c₀ ρB)` at `ρ > 0`. -/
theorem iteratedDeriv_two_nooQ (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    iteratedDeriv 2 (nooQ c₀ ρB) ρ = c₀ / ρ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_nooQ c₀ hρB hρ

/-- Evaluation of `iteratedDeriv 3 (nooQ c₀ ρB)` at `ρ > 0`. -/
theorem iteratedDeriv_three_nooQ (c₀ : ℝ) {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    iteratedDeriv 3 (nooQ c₀ ρB) ρ = -c₀ / ρ ^ 2 := by
  have hsucc : iteratedDeriv 3 (nooQ c₀ ρB) = deriv (deriv (deriv (nooQ c₀ ρB))) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]
  rw [hsucc]
  exact (hasDerivAt_nooQ_second_deriv c₀ hρB hρ).deriv

/-- Smoothness of `nooLog ρB` on `(0, ∞)`. -/
theorem contDiffOn_nooLog {ρB : ℝ} (hρB : 0 < ρB) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (nooLog ρB) (Ioi 0) := by
  have hfun : nooLog ρB = fun ρ ↦ Real.log (ρ / ρB) := funext (nooLog_def ρB)
  rw [hfun]
  refine (contDiffOn_id.div_const ρB).log fun ρ hρ ↦ ?_
  exact div_ne_zero (ne_of_gt hρ) hρB.ne'

/-- Smoothness of `nooQ c₀ ρB` on `(0, ∞)`. -/
theorem contDiffOn_nooQ (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (nooQ c₀ ρB) (Ioi 0) := by
  have hfun : nooQ c₀ ρB = fun ρ ↦ c₀ * ρ * nooLog ρB ρ := funext (nooQ_def c₀ ρB)
  rw [hfun]
  exact (contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_nooLog hρB n)

/-- Smoothness of `nooCosPsi c₀ ρB` on `(0, R)` whenever `|nooQ c₀ ρB| < 1` on `(0, R)`. -/
theorem contDiffOn_nooCosPsi {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (nooCosPsi c₀ ρB) (Ioo 0 R) := by
  have hfun : nooCosPsi c₀ ρB = fun ρ ↦ Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) :=
    funext (nooCosPsi_def c₀ ρB)
  rw [hfun]
  have hqcd : ContDiffOn ℝ n (nooQ c₀ ρB) (Ioo 0 R) :=
    (contDiffOn_nooQ c₀ hρB n).mono Ioo_subset_Ioi_self
  refine (contDiffOn_const.sub (hqcd.pow 2)).sqrt fun ρ hρ ↦ ?_
  exact (sub_pos.mpr (sq_lt_one_of_abs_lt_one (hq ρ hρ))).ne'

/-- Smoothness of `nooZPrime c₀ ρB` on `(0, R)` whenever `|nooQ c₀ ρB| < 1` on `(0, R)`. -/
theorem contDiffOn_nooZPrime {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (nooZPrime c₀ ρB) (Ioo 0 R) := by
  have hfun : nooZPrime c₀ ρB = fun ρ ↦ nooQ c₀ ρB ρ / nooCosPsi c₀ ρB ρ :=
    funext (nooZPrime_eq_div_nooCosPsi c₀ ρB)
  rw [hfun]
  exact ((contDiffOn_nooQ c₀ hρB n).mono Ioo_subset_Ioi_self).div
    (contDiffOn_nooCosPsi hρB hq n) fun ρ hρ ↦ (nooCosPsi_pos_of_abs_lt_one (hq ρ hρ)).ne'

/-- Derivative of `nooHeight c₀ ρB z₀` at `r ∈ (0, R)` when `|nooQ c₀ ρB| < 1` on `(0, R)`. -/
theorem hasDerivAt_nooHeight {c₀ ρB z₀ R r : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (nooHeight c₀ ρB z₀) (nooZPrime c₀ ρB r) r := by
  have hfun : nooHeight c₀ ρB z₀ = fun x ↦ z₀ + ∫ t in (0 : ℝ)..x, nooZPrime c₀ ρB t :=
    funext (nooHeight_def c₀ ρB z₀)
  rw [hfun]
  have hcont_Icc : ContinuousOn (nooZPrime c₀ ρB) (Icc 0 r) :=
    continuousOn_nooZPrime hρB fun ρ hρ ↦ hq ρ ⟨hρ.1, hρ.2.trans_lt hr.2⟩
  have hint : IntervalIntegrable (nooZPrime c₀ ρB) volume 0 r :=
    hcont_Icc.intervalIntegrable_of_Icc hr.1.le
  have hcont_Ioo : ContinuousOn (nooZPrime c₀ ρB) (Ioo 0 R) :=
    (contDiffOn_nooZPrime hρB hq 0).continuousOn
  have hcontAt : ContinuousAt (nooZPrime c₀ ρB) r :=
    hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hr)
  have hmeas : StronglyMeasurableAtFilter (nooZPrime c₀ ρB) (𝓝 r) volume :=
    hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo r hr
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).const_add z₀

/-- Even radial extension derivative of `nooHeight c₀ ρB z₀` at the axis `r = 0` is `0`. -/
theorem hasDerivAt_nooHeight_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (z₀ : ℝ) :
    HasDerivAt (nooHeight c₀ ρB z₀) 0 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hcont : ContinuousOn (nooZPrime c₀ ρB) (Ioo (-R) R) := by
    have hfun : nooZPrime c₀ ρB = fun ρ ↦ nooQ c₀ ρB ρ / Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) :=
      funext (nooZPrime_def c₀ ρB)
    rw [hfun]
    refine (continuous_nooQ c₀ hρB).continuousOn.div
      ((continuous_const.sub ((continuous_nooQ c₀ hρB).pow 2)).sqrt).continuousOn
      fun ρ hρ ↦ ?_
    have hqle : |nooQ c₀ ρB ρ| ≤ 1 / 2 := by
      rcases lt_trichotomy ρ 0 with hlt | rfl | hgt
      · rw [← neg_neg ρ, nooQ_neg, abs_neg]
        exact hR (-ρ) ⟨neg_pos.mpr hlt, by linarith [hρ.1]⟩
      · simp
      · exact hR ρ ⟨hgt, hρ.2.le⟩
    have hsq : nooQ c₀ ρB ρ ^ 2 < 1 := sq_lt_one_of_abs_lt_one (by linarith)
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hsq)).ne'
  have h0mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR0, hR0⟩
  have hmeas : StronglyMeasurableAtFilter (nooZPrime c₀ ρB) (𝓝 0) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo 0 h0mem
  have hcont0 : ContinuousAt (nooZPrime c₀ ρB) 0 := hcont.continuousAt (isOpen_Ioo.mem_nhds h0mem)
  have hint : IntervalIntegrable (nooZPrime c₀ ρB) volume 0 0 := IntervalIntegrable.refl
  have hfun : nooHeight c₀ ρB z₀ = fun x ↦ z₀ + ∫ t in (0 : ℝ)..x, nooZPrime c₀ ρB t :=
    funext (nooHeight_def c₀ ρB z₀)
  rw [hfun]
  simpa using (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont0).const_add z₀

private lemma abs_nooQ_lt_one_and_tan_eq_of_sin_cos {c₀ ρB R : ℝ} {ψ : ℝ → ℝ}
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) :
    (∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) ∧
      (∀ ρ ∈ Ioo 0 R, Real.tan (ψ ρ) = nooZPrime c₀ ρB ρ) := by
  have hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1 := by
    intro ρ hρ
    have hsc := Real.sin_sq_add_cos_sq (ψ ρ)
    rw [hsin ρ hρ] at hsc
    have hc2 : 0 < Real.cos (ψ ρ) ^ 2 := sq_pos_of_pos (hcos ρ hρ)
    have hq2 : nooQ c₀ ρB ρ ^ 2 < 1 := by linarith
    rw [← sq_abs] at hq2
    nlinarith [abs_nonneg (nooQ c₀ ρB ρ)]
  refine ⟨hq, fun ρ hρ ↦ ?_⟩
  have hsc := Real.sin_sq_add_cos_sq (ψ ρ)
  rw [hsin ρ hρ] at hsc
  have hc_sq : Real.cos (ψ ρ) ^ 2 = 1 - nooQ c₀ ρB ρ ^ 2 := by linarith
  have hc : Real.cos (ψ ρ) = Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) := by
    rw [← hc_sq, Real.sqrt_sq (hcos ρ hρ).le]
  rw [Real.tan_eq_sin_div_cos, hsin ρ hρ, hc, nooZPrime_def]

/-- Uniqueness of the NOO height profile on `[0, R)` from right-continuity at `0` and
`z' = tan ψ`, `sin ψ = q`, `cos ψ > 0` on `(0, R)`. -/
theorem eq_nooHeight_of_hasDerivAt_Ico {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    {z ψ : ℝ → ℝ} (hz0 : ContinuousWithinAt z (Ici 0) 0)
    (hz' : ∀ ρ ∈ Ioo 0 R, HasDerivAt z (Real.tan (ψ ρ)) ρ)
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) :
    ∀ r ∈ Ico 0 R, z r = nooHeight c₀ ρB (z 0) r := by
  obtain ⟨hq, htan⟩ := abs_nooQ_lt_one_and_tan_eq_of_sin_cos hsin hcos
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · let d : ℝ → ℝ := fun t ↦ z t - nooHeight c₀ ρB (z 0) t
    have hconst : ∀ s ∈ Ioo 0 r, d r = d s := by
      intro s hs
      have hdiff : ∀ t ∈ Icc s r, HasDerivAt d 0 t := by
        intro t ht
        have htR : t ∈ Ioo 0 R := ⟨hs.1.trans_le ht.1, ht.2.trans_lt hr.2⟩
        have hz_t := (hz' t htR).congr_deriv (htan t htR)
        have hh_t := hasDerivAt_nooHeight (z₀ := z 0) hρB hq htR
        convert hz_t.sub hh_t using 1
        simp
      have hcont : ContinuousOn d (Icc s r) := fun t ht ↦
        (hdiff t ht).continuousAt.continuousWithinAt
      have hderiv : ∀ t ∈ Ico s r, HasDerivWithinAt d 0 (Ici t) t := fun t ht ↦
        (hdiff t (Ico_subset_Icc_self ht)).hasDerivWithinAt
      exact constant_of_has_deriv_right_zero hcont hderiv r (right_mem_Icc.mpr hs.2.le)
    have htend0 : Tendsto d (𝓝[>] 0) (𝓝 0) := by
      have hz_tend : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
        hz0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hh_tend : Tendsto (nooHeight c₀ ρB (z 0)) (𝓝[>] 0) (𝓝 (z 0)) := by
        have hc := (hasDerivAt_nooHeight_zero c₀ hρB (z 0)).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
      simpa [d] using hz_tend.sub hh_tend
    have htendr : Tendsto (fun _ : ℝ ↦ d r) (𝓝[>] 0) (𝓝 0) := by
      refine htend0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr0] with s hs
      exact (hconst s hs).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htendr)

/-- Uniqueness of the NOO height profile on `[0, R]` when `z` is continuous on `[0, R]` and
`|nooQ c₀ ρB R| < 1`. -/
theorem eq_nooHeight_of_hasDerivAt {c₀ ρB R : ℝ} (hρB : 0 < ρB) (hR : 0 < R)
    {z ψ : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 R))
    (hz' : ∀ ρ ∈ Ioo 0 R, HasDerivAt z (Real.tan (ψ ρ)) ρ)
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ))
    (hqR : |nooQ c₀ ρB R| < 1) :
    ∀ r ∈ Icc 0 R, z r = nooHeight c₀ ρB (z 0) r := by
  obtain ⟨hq, _⟩ := abs_nooQ_lt_one_and_tan_eq_of_sin_cos hsin hcos
  have hz0 : ContinuousWithinAt z (Ici 0) 0 :=
    (hz 0 (left_mem_Icc.mpr hR.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hR)
  have hIco : ∀ r ∈ Ico 0 R, z r = nooHeight c₀ ρB (z 0) r :=
    eq_nooHeight_of_hasDerivAt_Ico hρB hz0 hz' hsin hcos
  intro r hr
  rcases eq_or_lt_of_le hr.2 with hrR_eq | hrR
  · rw [hrR_eq]
    have hqIoc : ∀ ρ ∈ Ioc 0 R, |nooQ c₀ ρB ρ| < 1 := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.2 with rfl | hρR
      · exact hqR
      · exact hq ρ ⟨hρ.1, hρR⟩
    have hint_uIcc : IntegrableOn (nooZPrime c₀ ρB) (uIcc 0 R) volume := by
      rw [uIcc_of_le hR.le]
      exact (continuousOn_nooZPrime hρB hqIoc).integrableOn_Icc
    have hh_cont : ContinuousOn (nooHeight c₀ ρB (z 0)) (Icc 0 R) := by
      have hfun : nooHeight c₀ ρB (z 0) = fun x ↦ z 0 + ∫ t in (0 : ℝ)..x, nooZPrime c₀ ρB t :=
        funext (nooHeight_def c₀ ρB (z 0))
      rw [hfun, ← uIcc_of_le hR.le]
      exact continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R) hint_uIcc)
    have hz_lim : Tendsto z (𝓝[<] R) (𝓝 (z R)) :=
      (hz R (right_mem_Icc.mpr hR.le)).tendsto.mono_left
        ((nhdsWithin_mono R Iio_subset_Iic_self).trans (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hR)))
    have hh_lim : Tendsto (nooHeight c₀ ρB (z 0)) (𝓝[<] R) (𝓝 (nooHeight c₀ ρB (z 0) R)) :=
      (hh_cont R (right_mem_Icc.mpr hR.le)).tendsto.mono_left
        ((nhdsWithin_mono R Iio_subset_Iic_self).trans (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hR)))
    have hev : z =ᶠ[𝓝[<] R] nooHeight c₀ ρB (z 0) := by
      filter_upwards [Ioo_mem_nhdsLT hR] with x hx
      exact hIco x ⟨hx.1.le, hx.2⟩
    exact tendsto_nhds_unique hz_lim (hh_lim.congr' hev.symm)
  · exact hIco r ⟨hr.1, hrR⟩

/-! ### Two-dimensional Euclidean immersion and Cartesian graph carriers -/

/-- Two-dimensional Euclidean parameter plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean ambient space `ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard `i`-th coordinate basis vector of `Plane2`. -/
noncomputable def planeBasisVec (i : Fin 2) : Plane2 :=
  EuclideanSpace.single i 1

/-- Defining equation for `planeBasisVec`. -/
theorem planeBasisVec_def (i : Fin 2) : planeBasisVec i = EuclideanSpace.single i 1 := by rfl

@[simp]
theorem planeBasisVec_apply (i j : Fin 2) :
    planeBasisVec i j = if j = i then 1 else 0 := by
  simp [planeBasisVec_def]

/-- Constructor for ambient vectors `(a, b, c) ∈ Space3`. -/
noncomputable def space3Vec (a b c : ℝ) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

/-- Defining equation for `space3Vec`. -/
theorem space3Vec_def (a b c : ℝ) :
    space3Vec a b c = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c] := by rfl

@[simp]
theorem space3Vec_apply_zero (a b c : ℝ) : space3Vec a b c 0 = a := by rfl

@[simp]
theorem space3Vec_apply_one (a b c : ℝ) : space3Vec a b c 1 = b := by rfl

@[simp]
theorem space3Vec_apply_two (a b c : ℝ) : space3Vec a b c 2 = c := by rfl

/-- Euclidean cross product `u × v` on `Space3`. -/
noncomputable def space3Cross (u v : Space3) : Space3 :=
  space3Vec (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- Defining equation for `space3Cross`. -/
theorem space3Cross_def (u v : Space3) :
    space3Cross u v =
      space3Vec (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := by rfl

@[simp]
theorem space3Cross_apply_zero (u v : Space3) :
    space3Cross u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp]
theorem space3Cross_apply_one (u v : Space3) :
    space3Cross u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp]
theorem space3Cross_apply_two (u v : Space3) :
    space3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Induced first fundamental form `g_{ij}(x) = ⟨∂_i X(x), ∂_j X(x)⟩` of `X : Plane2 → Space3`. -/
noncomputable def immersionMetric (X : Plane2 → Space3) (x : Plane2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (fderiv ℝ X x (planeBasisVec i)) (fderiv ℝ X x (planeBasisVec j))

/-- Defining equation for `immersionMetric`. -/
theorem immersionMetric_def (X : Plane2 → Space3) (x : Plane2) :
    immersionMetric X x =
      Matrix.of fun i j ↦
        inner ℝ (fderiv ℝ X x (planeBasisVec i)) (fderiv ℝ X x (planeBasisVec j)) := by rfl

@[simp]
theorem immersionMetric_apply (X : Plane2 → Space3) (x : Plane2) (i j : Fin 2) :
    immersionMetric X x i j =
      inner ℝ (fderiv ℝ X x (planeBasisVec i)) (fderiv ℝ X x (planeBasisVec j)) := by rfl

/-- Induced area density `‖∂₀ X(x) × ∂₁ X(x)‖ = √(det g(x))` of `X : Plane2 → Space3`. -/
noncomputable def areaDensity (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  ‖space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))‖

/-- Defining equation for `areaDensity`. -/
theorem areaDensity_def (X : Plane2 → Space3) (x : Plane2) :
    areaDensity X x =
      ‖space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))‖ := by rfl

/-- Oriented unit normal `n(x) = (∂₀ X(x) × ∂₁ X(x)) / ‖∂₀ X(x) × ∂₁ X(x)‖`. -/
noncomputable def unitNormal (X : Plane2 → Space3) (x : Plane2) : Space3 :=
  (areaDensity X x)⁻¹ •
    space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))

/-- Defining equation for `unitNormal`. -/
theorem unitNormal_def (X : Plane2 → Space3) (x : Plane2) :
    unitNormal X x =
      (areaDensity X x)⁻¹ •
        space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) := by rfl

/-- Second fundamental form matrix `h_{ij}(x) = ⟨n(x), ∂_i ∂_j X(x)⟩`. -/
noncomputable def secondFundMatrix (X : Plane2 → Space3) (x : Plane2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (unitNormal X x) (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

/-- Defining equation for `secondFundMatrix`. -/
theorem secondFundMatrix_def (X : Plane2 → Space3) (x : Plane2) :
    secondFundMatrix X x =
      Matrix.of fun i j ↦
        inner ℝ (unitNormal X x)
          (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i)) := by rfl

@[simp]
theorem secondFundMatrix_apply (X : Plane2 → Space3) (x : Plane2) (i j : Fin 2) :
    secondFundMatrix X x i j =
      inner ℝ (unitNormal X x)
        (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i)) := by rfl

/-- Weingarten shape operator matrix `g(x)⁻¹ * h(x)` in parameter coordinates. -/
noncomputable def shapeMatrix (X : Plane2 → Space3) (x : Plane2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (immersionMetric X x)⁻¹ * secondFundMatrix X x

/-- Defining equation for `shapeMatrix`. -/
theorem shapeMatrix_def (X : Plane2 → Space3) (x : Plane2) :
    shapeMatrix X x = (immersionMetric X x)⁻¹ * secondFundMatrix X x := by rfl

/-- Twice the mean curvature `2H(x) = tr(g(x)⁻¹ h(x)) = g^{ij} h_{ij}`. -/
noncomputable def twoMeanCurvature (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  Matrix.trace (shapeMatrix X x)

/-- Defining equation for `twoMeanCurvature`. -/
theorem twoMeanCurvature_def (X : Plane2 → Space3) (x : Plane2) :
    twoMeanCurvature X x = Matrix.trace (shapeMatrix X x) := by rfl

/-- Mean curvature `H(x) = (2H(x)) / 2`. -/
noncomputable def meanCurvature (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  twoMeanCurvature X x / 2

/-- Defining equation for `meanCurvature`. -/
theorem meanCurvature_def (X : Plane2 → Space3) (x : Plane2) :
    meanCurvature X x = twoMeanCurvature X x / 2 := by rfl

/-- Gaussian curvature `K(x) = det(g(x)⁻¹ h(x))`. -/
noncomputable def gaussCurvature (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  (shapeMatrix X x).det

/-- Defining equation for `gaussCurvature`. -/
theorem gaussCurvature_def (X : Plane2 → Space3) (x : Plane2) :
    gaussCurvature X x = (shapeMatrix X x).det := by rfl

/-- Squared norm of the second fundamental form `|A|²(x) = tr((g⁻¹ h)²)`. -/
noncomputable def secondFundNormSq (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  Matrix.trace (shapeMatrix X x * shapeMatrix X x)

/-- Defining equation for `secondFundNormSq`. -/
theorem secondFundNormSq_def (X : Plane2 → Space3) (x : Plane2) :
    secondFundNormSq X x = Matrix.trace (shapeMatrix X x * shapeMatrix X x) := by rfl

/-- Coordinate Laplace--Beltrami operator
`Δ_g f(x) = (1 / √det g) ∑_i ∂_i (√det g ∑_j g^{ij} ∂_j f)`. -/
noncomputable def immersionLaplaceBeltrami (X : Plane2 → Space3) (f : Plane2 → ℝ) (x : Plane2) :
    ℝ :=
  (areaDensity X x)⁻¹ *
    ∑ i : Fin 2,
      fderiv ℝ
        (fun y ↦
          areaDensity X y *
            ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ f y (planeBasisVec j))
        x (planeBasisVec i)

/-- Defining equation for `immersionLaplaceBeltrami`. -/
theorem immersionLaplaceBeltrami_def (X : Plane2 → Space3) (f : Plane2 → ℝ) (x : Plane2) :
    immersionLaplaceBeltrami X f x =
      (areaDensity X x)⁻¹ *
        ∑ i : Fin 2,
          fderiv ℝ
            (fun y ↦
              areaDensity X y *
                ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ f y (planeBasisVec j))
            x (planeBasisVec i) := by rfl

/-- Canham--Helfrich Euler--Lagrange shape operator
`E_CH = Δ_g(2H) + (2H - c₀)(2H² - 2K + c₀ H)`. -/
noncomputable def eulerLagrangeCH (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) : ℝ :=
  immersionLaplaceBeltrami X (twoMeanCurvature X) x +
    (twoMeanCurvature X x - c₀) *
      (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x)

/-- Defining equation for `eulerLagrangeCH`. -/
theorem eulerLagrangeCH_def (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) :
    eulerLagrangeCH c₀ X x =
      immersionLaplaceBeltrami X (twoMeanCurvature X) x +
        (twoMeanCurvature X x - c₀) *
          (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x) := by rfl

/-- Canham--Helfrich bending energy `(κ / 2) ∫_{x ∈ S} (2H(x) - c₀)² dA` on `S ⊆ Plane2`. -/
noncomputable def helfrichEnergy (κ c₀ : ℝ) (S : Set Plane2) (X : Plane2 → Space3) : ℝ :=
  (κ / 2) * ∫ x in S, (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x

/-- Defining equation for `helfrichEnergy`. -/
theorem helfrichEnergy_def (κ c₀ : ℝ) (S : Set Plane2) (X : Plane2 → Space3) :
    helfrichEnergy κ c₀ S X =
      (κ / 2) * ∫ x in S, (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by rfl

/-- Induced surface area `∫_{x ∈ S} dA` of `X` over `S ⊆ Plane2`. -/
noncomputable def surfaceArea (S : Set Plane2) (X : Plane2 → Space3) : ℝ :=
  ∫ x in S, areaDensity X x

/-- Defining equation for `surfaceArea`. -/
theorem surfaceArea_def (S : Set Plane2) (X : Plane2 → Space3) :
    surfaceArea S X = ∫ x in S, areaDensity X x := by rfl

/-- Oriented enclosed volume functional `(1 / 3) ∫_{x ∈ S} ⟨X(x), ∂₀ X(x) × ∂₁ X(x)⟩ dx`. -/
noncomputable def orientedVolume (S : Set Plane2) (X : Plane2 → Space3) : ℝ :=
  (1 / 3 : ℝ) *
    ∫ x in S,
      inner ℝ (X x)
        (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)))

/-- Defining equation for `orientedVolume`. -/
theorem orientedVolume_def (S : Set Plane2) (X : Plane2 → Space3) :
    orientedVolume S X =
      (1 / 3 : ℝ) *
        ∫ x in S,
          inner ℝ (X x)
            (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))) := by
  rfl

/-- External point-force potential `F_ext[X] = -⟨F, X(0)⟩` at the dimple center `p = 0`. -/
noncomputable def pointForcePotential (F : Space3) (X : Plane2 → Space3) : ℝ :=
  -inner ℝ F (X 0)

/-- Defining equation for `pointForcePotential`. -/
theorem pointForcePotential_def (F : Space3) (X : Plane2 → Space3) :
    pointForcePotential F X = -inner ℝ F (X 0) := by rfl

/-- Total point-forced Canham--Helfrich functional `F_CH[X] - ⟨F, X(0)⟩` on `S ⊆ Plane2`. -/
noncomputable def forcedHelfrichEnergy (κ c₀ : ℝ) (F : Space3) (S : Set Plane2)
    (X : Plane2 → Space3) : ℝ :=
  helfrichEnergy κ c₀ S X + pointForcePotential F X

/-- Defining equation for `forcedHelfrichEnergy`. -/
theorem forcedHelfrichEnergy_def (κ c₀ : ℝ) (F : Space3) (S : Set Plane2) (X : Plane2 → Space3) :
    forcedHelfrichEnergy κ c₀ F S X = helfrichEnergy κ c₀ S X + pointForcePotential F X := by rfl

/-- Cartesian height function `u(x) = z(‖x‖)` of the NOO profile on `Plane2`. -/
noncomputable def nooCartesianHeight (c₀ ρB z₀ : ℝ) (x : Plane2) : ℝ :=
  nooHeight c₀ ρB z₀ ‖x‖

/-- Defining equation for `nooCartesianHeight`. -/
theorem nooCartesianHeight_def (c₀ ρB z₀ : ℝ) (x : Plane2) :
    nooCartesianHeight c₀ ρB z₀ x = nooHeight c₀ ρB z₀ ‖x‖ := by rfl

@[simp, grind =]
theorem nooCartesianHeight_zero (c₀ ρB z₀ : ℝ) :
    nooCartesianHeight c₀ ρB z₀ 0 = z₀ := by
  rw [nooCartesianHeight_def, norm_zero, nooHeight_zero]

/-- Cartesian Monge-graph immersion `X(x) = (x₀, x₁, z(‖x‖))` of the NOO profile. -/
noncomputable def nooGraphImmersion (c₀ ρB z₀ : ℝ) (x : Plane2) : Space3 :=
  space3Vec (x 0) (x 1) (nooCartesianHeight c₀ ρB z₀ x)

/-- Defining equation for `nooGraphImmersion`. -/
theorem nooGraphImmersion_def (c₀ ρB z₀ : ℝ) (x : Plane2) :
    nooGraphImmersion c₀ ρB z₀ x = space3Vec (x 0) (x 1) (nooCartesianHeight c₀ ρB z₀ x) := by rfl

@[simp]
theorem nooGraphImmersion_apply_zero (c₀ ρB z₀ : ℝ) (x : Plane2) :
    nooGraphImmersion c₀ ρB z₀ x 0 = x 0 := by rfl

@[simp]
theorem nooGraphImmersion_apply_one (c₀ ρB z₀ : ℝ) (x : Plane2) :
    nooGraphImmersion c₀ ρB z₀ x 1 = x 1 := by rfl

@[simp]
theorem nooGraphImmersion_apply_two (c₀ ρB z₀ : ℝ) (x : Plane2) :
    nooGraphImmersion c₀ ρB z₀ x 2 = nooCartesianHeight c₀ ρB z₀ x := by rfl

@[simp]
theorem nooGraphImmersion_zero (c₀ ρB z₀ : ℝ) :
    nooGraphImmersion c₀ ρB z₀ 0 = space3Vec 0 0 z₀ := by
  ext i
  fin_cases i <;> simp [nooGraphImmersion_def]

/-- Induced Riemannian area measure `dA = (1 / cos ψ(‖x‖)) dx` of the NOO graph on `S`. -/
noncomputable def nooAreaMeasure (c₀ ρB : ℝ) (S : Set Plane2) : Measure Plane2 :=
  (volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖)

/-- Defining equation for `nooAreaMeasure`. -/
theorem nooAreaMeasure_def (c₀ ρB : ℝ) (S : Set Plane2) :
    nooAreaMeasure c₀ ρB S =
      (volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖) := by
  rfl

end Papers.arxiv_2609_28278
