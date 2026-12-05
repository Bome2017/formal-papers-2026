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

public import Papers.arxiv_2604_22813.TimeDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# Cyclic Fractional Gaussian Noise: Large-Lag ACVF Asymptotics

This module formalizes Section 4, Proposition 4, and concrete
intended-domain non-vacuity witnesses at the Section 5 simulation parameters of Hubert Woszczek
and Agnieszka Wyłomańska, *Cyclic fractional Gaussian noise: time and frequency domain properties*
(`arXiv:2604.22813v1`).

Specifically, we define the asymptotic prefactor matrix `c_{jk}`, stationary and cyclic polar
amplitudes `A_stat`, `A_cyc`, and phases `φ_stat`, `φ_cyc` via `Complex.arg`, prove exact harmonic
addition identities and reduction of the phases to `Real.arctan` whenever the real component is
strictly positive, define the piecewise asymptotic ACVF `cfgnAcvfAsymptotic`, prove its
independence of `BivariateFbmKind` (causal vs. well-balanced), establish the scaled limit and
`o(h^{2 max H₁ H₂ - 2})` approximation across all `(H₁, H₂) ∈ (0, 1)²`, deduce process-level and
multiplicative `~[atTop]` corollaries, and instantiate `exists_twoSidedWienerDriver` twice to
verify Gaussianity, zero mean, unit variance, period-`10` cyclostationarity, minimal period,
and Proposition 4 convergence jointly for both models at Section 5 parameters.

## Main declarations

* `Papers.arxiv_2604_22813.cfgnAsymptoticEntry`,
  `Papers.arxiv_2604_22813.cfgnAsymptoticEntry_diag_eq`,
  `Papers.arxiv_2604_22813.cfgnAsymptoticEntry_eq_of_hurst_eq`: asymptotic prefactor `c_{jk}`
  and its agreement with `ProbabilityTheory.bivariateFgnAsymptoticConst`.
* `Papers.arxiv_2604_22813.cfgnStatAmp`, `Papers.arxiv_2604_22813.cfgnStatPhase`,
  `Papers.arxiv_2604_22813.cfgnCycAmp`, `Papers.arxiv_2604_22813.cfgnCycPhase`: stationary
  and cyclic asymptotic amplitudes and `Complex.arg` phases, with `Real.arctan` reductions and
  exact polar identities.
* `Papers.arxiv_2604_22813.cfgnAcvfAsymptotic`,
  `Papers.arxiv_2604_22813.cfgnAcvfAsymptotic_causal_eq_wellBalanced`,
  `Papers.arxiv_2604_22813.tendsto_cfgnAcvfStat_asymptotic`,
  `Papers.arxiv_2604_22813.tendsto_cfgnAcvfCyc_asymptotic`,
  `Papers.arxiv_2604_22813.tendsto_cfgnAcvf_asymptotic`,
  `Papers.arxiv_2604_22813.isLittleO_cfgnAcvf_sub_asymptotic`,
  `Papers.arxiv_2604_22813.tendsto_cfgn_covariance_asymptotic`,
  `Papers.arxiv_2604_22813.isEquivalent_cfgnAcvf_asymptotic_of_lower_bound`: Proposition 4
  large-lag ACVF asymptotics, model independence, component limits, and multiplicative equivalence.
* `Papers.arxiv_2604_22813.cfgn_variance_zero`,
  `Papers.arxiv_2604_22813.exists_cfgn_section5_witness`: concrete Gaussian probability-space
  non-vacuity witnesses for causal and well-balanced cfGn at Section 5 simulation parameters.

## Source correspondence

* `main_2.tex` (`arXiv:2604.22813v1`):
  * Section 4, model-independence remark (`main_2.tex:565`):
    `cfgnAcvfAsymptotic_causal_eq_wellBalanced`
  * Section 4, Proposition 4 (`\label{autocovasympt}`, `main_2.tex:566–617`):
    `cfgnAsymptoticEntry`, `cfgnStatAmp`, `cfgnStatPhase`, `cfgnCycAmp`, `cfgnCycPhase`,
    `cfgnAcvfAsymptotic`, `tendsto_cfgnAcvfStat_asymptotic`, `tendsto_cfgnAcvfCyc_asymptotic`,
    `tendsto_cfgnAcvf_asymptotic`, `isLittleO_cfgnAcvf_sub_asymptotic`,
    `tendsto_cfgn_covariance_asymptotic`, `isEquivalent_cfgnAcvf_asymptotic_of_lower_bound`
  * Section 5 simulation parameters (`main_2.tex:663`): `exists_cfgn_section5_witness`

## Formalization Notes

* In `arXiv:2604.22813v1` Proposition 4 (`main_2.tex:590`), `φ_stat` and `φ_cyc` are written using
  `arctan ((c₂₁ - c₁₂) / (c₁₁ + c₂₂))` and `arctan ((c₂₁ + c₁₂) / (c₁₁ - c₂₂))`. When
  `c₁₁ + c₂₂ ≤ 0` (e.g., `H ≤ 1 / 2`) or `c₁₁ - c₂₂ ≤ 0` (e.g., `|σ₁| = |σ₂|`, which occurs in
  the Section 5 simulation setup `σ₁ = σ₂ = 1`, or `H > 1 / 2` with `|σ₁| < |σ₂|`), the `arctan`
  formula either divides by zero or differs from the true quadrant angle by `π`. Defining
  `cfgnStatPhase` and `cfgnCycPhase` via `Complex.arg` is exact everywhere and agrees with
  `Real.arctan` whenever the denominator is strictly positive.
* Proposition 4 writes `γ_Y(n, h) ~ rhs(n, h)`. When `ω₀ ≠ 0` or `H = 1 / 2`, the oscillating
  leading factor can vanish or pass arbitrarily close to `0` as `h → ∞`, so we formalize the
  universal `=o(h^{2 max H₁ H₂ - 2})` limit across all parameters and derive `~[atTop]` whenever
  the normalized asymptotic coefficient remains bounded away from zero.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_22813

/-! ### 1. Asymptotic Prefactor Matrix, Polar Amplitudes, and Phases -/

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  decide

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  decide

/-- Asymptotic power-law prefactor `c_{jk} = σ_j σ_k ρ_{jk} (H_j + H_k)(H_j + H_k - 1) / 2`
governing the large-lag decay of bivariate fractional Gaussian noise covariances. -/
noncomputable def cfgnAsymptoticEntry (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) : ℝ :=
  (if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) *
    (if j = k then 1 else
      bivariateFbmRho kind (if j = 0 then H₁ else H₂) (if k = 0 then H₁ else H₂) ρ) *
    (((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)) *
      ((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) - 1) / 2)

theorem cfgnAsymptoticEntry_def :
    cfgnAsymptoticEntry = fun kind H₁ H₂ ρ σ₁ σ₂ j k ↦
      (if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) *
        (if j = k then 1 else
          bivariateFbmRho kind (if j = 0 then H₁ else H₂) (if k = 0 then H₁ else H₂) ρ) *
        (((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)) *
          ((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) - 1) / 2) := by
  rfl

@[simp, grind =]
theorem cfgnAsymptoticEntry_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) :
    cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ j k =
      (if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) *
        (if j = k then 1 else
          bivariateFbmRho kind (if j = 0 then H₁ else H₂) (if k = 0 then H₁ else H₂) ρ) *
        (((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)) *
          ((if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) - 1) / 2) := by
  rfl

/-- Diagonal entries `c_{jj}` agree with `bivariateFgnAsymptoticConst` for `0 < H_j < 1`. -/
theorem cfgnAsymptoticEntry_diag_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (ρ σ₁ σ₂ : ℝ)
    (j : Fin 2) (hHj0 : 0 < if j = 0 then H₁ else H₂)
    (hHj1 : (if j = 0 then H₁ else H₂) < 1) :
    cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ j j =
      bivariateFgnAsymptoticConst kind (if j = 0 then H₁ else H₂) (if j = 0 then H₁ else H₂)
        1 (if j = 0 then σ₁ else σ₂) (if j = 0 then σ₁ else σ₂) := by
  rw [cfgnAsymptoticEntry_apply, ite_eq_left rfl, bivariateFgnAsymptoticConst_self hHj0 hHj1]
  ring

/-- Diagonal entries `c_{jj}` are independent of `BivariateFbmKind` for all parameters. -/
theorem cfgnAsymptoticEntry_diag_causal_eq_wellBalanced (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j : Fin 2) :
    cfgnAsymptoticEntry .causal H₁ H₂ ρ σ₁ σ₂ j j =
      cfgnAsymptoticEntry .wellBalanced H₁ H₂ ρ σ₁ σ₂ j j := by
  simp only [cfgnAsymptoticEntry_apply, ↓reduceIte]

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, `c_{jk}` agrees with
`bivariateFgnAsymptoticConst` for all `j, k : Fin 2`. -/
theorem cfgnAsymptoticEntry_eq_of_hurst_eq (kind : BivariateFbmKind) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ j k =
      bivariateFgnAsymptoticConst kind H H (if j = k then 1 else ρ)
        (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂) := by
  rw [cfgnAsymptoticEntry_apply, bivariateFgnAsymptoticConst_self hH0 hH1]
  simp only [ite_self]
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    ring
  · simp only [hjk, ↓reduceIte, bivariateFbmRho_self hH0 hH1]
    ring

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, every entry `c_{jk}` is independent of
`BivariateFbmKind`. -/
theorem cfgnAsymptoticEntry_causal_eq_wellBalanced_of_hurst_eq {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    cfgnAsymptoticEntry .causal H H ρ σ₁ σ₂ j k =
      cfgnAsymptoticEntry .wellBalanced H H ρ σ₁ σ₂ j k := by
  rw [cfgnAsymptoticEntry_eq_of_hurst_eq .causal hH0 hH1,
    cfgnAsymptoticEntry_eq_of_hurst_eq .wellBalanced hH0 hH1,
    bivariateFgnAsymptoticConst_self hH0 hH1, bivariateFgnAsymptoticConst_self hH0 hH1]

/-- At equal Hurst parameters `H₁ = H₂ = H ∈ (0, 1)`, the asymptotic entry matrix is symmetric:
`c_{kj} = c_{jk}`. -/
theorem cfgnAsymptoticEntry_comm_of_hurst_eq (kind : BivariateFbmKind) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ k j = cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ j k := by
  rw [cfgnAsymptoticEntry_eq_of_hurst_eq kind hH0 hH1,
    cfgnAsymptoticEntry_eq_of_hurst_eq kind hH0 hH1,
    bivariateFgnAsymptoticConst_self hH0 hH1, bivariateFgnAsymptoticConst_self hH0 hH1]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
  · simp only [hjk, Ne.symm hjk, ↓reduceIte]
    ring

/-- Stationary asymptotic amplitude `A_stat = (1 / 2) * √((c₀₀ + c₁₁)² + (c₁₀ - c₀₁)²)`. -/
noncomputable def cfgnStatAmp (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt
    ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2)

theorem cfgnStatAmp_def :
    cfgnStatAmp = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      (1 / 2) * Real.sqrt
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2) := by
  rfl

@[simp, grind =]
theorem cfgnStatAmp_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ =
      (1 / 2) * Real.sqrt
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2) := by
  rfl

/-- Stationary asymptotic phase `φ_stat = arg ((c₀₀ + c₁₁) + (c₁₀ - c₀₁) i)`. -/
noncomputable def cfgnStatPhase (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℝ :=
  Complex.arg
    (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
      ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I)

theorem cfgnStatPhase_def :
    cfgnStatPhase = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      Complex.arg
        (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
          ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem cfgnStatPhase_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂ =
      Complex.arg
        (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
          ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Cyclic asymptotic amplitude `A_cyc = (1 / 2) * √((c₀₀ - c₁₁)² + (c₁₀ + c₀₁)²)`. -/
noncomputable def cfgnCycAmp (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt
    ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2)

theorem cfgnCycAmp_def :
    cfgnCycAmp = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      (1 / 2) * Real.sqrt
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2) := by
  rfl

@[simp, grind =]
theorem cfgnCycAmp_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ =
      (1 / 2) * Real.sqrt
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) ^ 2 +
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) ^ 2) := by
  rfl

/-- Cyclic asymptotic phase `φ_cyc = arg ((c₀₀ - c₁₁) + (c₁₀ + c₀₁) i)`. -/
noncomputable def cfgnCycPhase (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) : ℝ :=
  Complex.arg
    (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
      ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I)

theorem cfgnCycPhase_def :
    cfgnCycPhase = fun kind H₁ H₂ ρ σ₁ σ₂ ↦
      Complex.arg
        (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
          ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem cfgnCycPhase_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂ =
      Complex.arg
        (((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 : ℝ) : ℂ) +
          ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Nonnegativity of `cfgnStatAmp`. -/
theorem cfgnStatAmp_nonneg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    0 ≤ cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ := by
  rw [cfgnStatAmp_apply]
  positivity

/-- Nonnegativity of `cfgnCycAmp`. -/
theorem cfgnCycAmp_nonneg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    0 ≤ cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ := by
  rw [cfgnCycAmp_apply]
  positivity

/-- At equal Hurst parameters `H ∈ (0, 1)`, `cfgnStatAmp` is independent of `BivariateFbmKind`. -/
theorem cfgnStatAmp_causal_eq_wellBalanced {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) :
    cfgnStatAmp .causal H H ρ σ₁ σ₂ = cfgnStatAmp .wellBalanced H H ρ σ₁ σ₂ := by
  simp only [cfgnStatAmp_apply, cfgnAsymptoticEntry_causal_eq_wellBalanced_of_hurst_eq hH0 hH1]

/-- At equal Hurst parameters `H ∈ (0, 1)`, `cfgnStatPhase` is independent of
`BivariateFbmKind`. -/
theorem cfgnStatPhase_causal_eq_wellBalanced {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) :
    cfgnStatPhase .causal H H ρ σ₁ σ₂ = cfgnStatPhase .wellBalanced H H ρ σ₁ σ₂ := by
  simp only [cfgnStatPhase_apply, cfgnAsymptoticEntry_causal_eq_wellBalanced_of_hurst_eq hH0 hH1]

/-- At equal Hurst parameters `H ∈ (0, 1)`, `cfgnCycAmp` is independent of `BivariateFbmKind`. -/
theorem cfgnCycAmp_causal_eq_wellBalanced {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) :
    cfgnCycAmp .causal H H ρ σ₁ σ₂ = cfgnCycAmp .wellBalanced H H ρ σ₁ σ₂ := by
  simp only [cfgnCycAmp_apply, cfgnAsymptoticEntry_causal_eq_wellBalanced_of_hurst_eq hH0 hH1]

/-- At equal Hurst parameters `H ∈ (0, 1)`, `cfgnCycPhase` is independent of `BivariateFbmKind`. -/
theorem cfgnCycPhase_causal_eq_wellBalanced {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) :
    cfgnCycPhase .causal H H ρ σ₁ σ₂ = cfgnCycPhase .wellBalanced H H ρ σ₁ σ₂ := by
  simp only [cfgnCycPhase_apply, cfgnAsymptoticEntry_causal_eq_wellBalanced_of_hurst_eq hH0 hH1]

private lemma complex_arg_add_mul_I_eq_arctan {a b : ℝ} (ha : 0 < a) :
    Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) = Real.arctan (b / a) := by
  have hz_re : 0 < ((a : ℂ) + (b : ℂ) * Complex.I).re := by simpa using ha
  have hmem : Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))
  have htan : Real.tan (Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I)) = b / a := by
    rw [Complex.tan_arg]
    simp
  exact (Real.arctan_eq_of_tan_eq htan hmem).symm

/-- When `c₀₀ + c₁₁ > 0`, `cfgnStatPhase` reduces to `Real.arctan ((c₁₀ - c₀₁) / (c₀₀ + c₁₁))`. -/
theorem cfgnStatPhase_eq_arctan_of_pos (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (hpos : 0 < cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
      cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) :
    cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂ =
      Real.arctan
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) /
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1)) := by
  rw [cfgnStatPhase_apply]
  exact complex_arg_add_mul_I_eq_arctan hpos

/-- For `1 / 2 < H < 1` and `(σ₁, σ₂) ≠ (0, 0)`, `c₀₀ + c₁₁ > 0` holds and `cfgnStatPhase` reduces
to the paper's `Real.arctan` formula. -/
theorem cfgnStatPhase_eq_arctan_of_half_lt (kind : BivariateFbmKind) {H : ℝ}
    (hH_half : 1 / 2 < H) (hH1 : H < 1) (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    cfgnStatPhase kind H H ρ σ₁ σ₂ =
      Real.arctan
        ((cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 0 -
            cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 1) /
          (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 0 +
            cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 1)) := by
  refine cfgnStatPhase_eq_arctan_of_pos kind H H ρ σ₁ σ₂ ?_
  have hH0 : 0 < H := by linarith
  rw [cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 0 (by simp [hH0]) (by simp [hH1]),
    cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 1 (by simp [hH0]) (by simp [hH1])]
  simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFgnAsymptoticConst_self hH0 hH1, mul_one]
  have hfac : 0 < (2 * H) * (2 * H - 1) / 2 := by nlinarith
  have hsq : 0 < σ₁ * σ₁ + σ₂ * σ₂ := by
    rcases hσ with h1 | h2
    · linarith [mul_self_pos.mpr h1, mul_self_nonneg σ₂]
    · linarith [mul_self_pos.mpr h2, mul_self_nonneg σ₁]
  nlinarith

/-- When `c₀₀ - c₁₁ > 0`, `cfgnCycPhase` reduces to `Real.arctan ((c₁₀ + c₀₁) / (c₀₀ - c₁₁))`. -/
theorem cfgnCycPhase_eq_arctan_of_pos (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (hpos : 0 < cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
      cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) :
    cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂ =
      Real.arctan
        ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) /
          (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1)) := by
  rw [cfgnCycPhase_apply]
  exact complex_arg_add_mul_I_eq_arctan hpos

/-- For `1 / 2 < H < 1` and `|σ₂| < |σ₁|`, `c₀₀ - c₁₁ > 0` holds and `cfgnCycPhase` reduces to
the paper's `Real.arctan` formula. -/
theorem cfgnCycPhase_eq_arctan_of_abs_lt (kind : BivariateFbmKind) {H : ℝ}
    (hH_half : 1 / 2 < H) (hH1 : H < 1) (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ : |σ₂| < |σ₁|) :
    cfgnCycPhase kind H H ρ σ₁ σ₂ =
      Real.arctan
        ((cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 0 +
            cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 1) /
          (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 0 -
            cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 1)) := by
  refine cfgnCycPhase_eq_arctan_of_pos kind H H ρ σ₁ σ₂ ?_
  have hH0 : 0 < H := by linarith
  rw [cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 0 (by simp [hH0]) (by simp [hH1]),
    cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 1 (by simp [hH0]) (by simp [hH1])]
  simp only [fin2_one_ne_zero, ↓reduceIte, bivariateFgnAsymptoticConst_self hH0 hH1, mul_one]
  have hfac : 0 < (2 * H) * (2 * H - 1) / 2 := by nlinarith
  have hsq_lt : σ₂ ^ 2 < σ₁ ^ 2 := sq_lt_sq.mpr hσ
  have hsub : 0 < σ₁ * σ₁ - σ₂ * σ₂ := by nlinarith
  nlinarith

/-- Exact polar harmonic-addition identity for the stationary asymptotic linear combination across
all parameters. -/
theorem half_stat_linear_comb_eq_cfgnStatAmp_mul_cos (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ θ : ℝ) :
    (1 / 2) * ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) * Real.cos θ +
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) * Real.sin θ) =
      cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ * Real.cos (θ - cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂) := by
  rw [cfgnStatAmp_apply, cfgnStatPhase_apply,
    Real.mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg, Complex.norm_add_mul_I]
  ring

/-- Exact polar harmonic-addition identity for the cyclic asymptotic linear combination across all
parameters. -/
theorem half_cyc_linear_comb_eq_cfgnCycAmp_mul_cos (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ θ : ℝ) :
    (1 / 2) * ((cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 -
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) * Real.cos θ +
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 +
        cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1) * Real.sin θ) =
      cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ * Real.cos (θ - cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂) := by
  rw [cfgnCycAmp_apply, cfgnCycPhase_apply,
    Real.mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg, Complex.norm_add_mul_I]
  ring

/-! ### 2. Large-Lag ACVF Asymptotics -/

/-- Piecewise large-lag asymptotic approximation of `cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h` as
`h → ∞`, covering the three regimes `H₂ < H₁`, `H₁ < H₂`, and `H₁ = H₂`. -/
noncomputable def cfgnAcvfAsymptotic (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) : ℝ :=
  if H₂ < H₁ then
    (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 / 2) * (h : ℝ) ^ (2 * H₁ - 2) *
      (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
  else if H₁ < H₂ then
    (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 / 2) * (h : ℝ) ^ (2 * H₂ - 2) *
      (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
  else
    (h : ℝ) ^ (2 * H₁ - 2) *
      (cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ *
          Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂) +
        cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ *
          Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) - cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂))

theorem cfgnAcvfAsymptotic_def :
    cfgnAcvfAsymptotic = fun kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n h : ℤ) ↦
      if H₂ < H₁ then
        (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 / 2) * (h : ℝ) ^ (2 * H₁ - 2) *
          (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
      else if H₁ < H₂ then
        (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 / 2) * (h : ℝ) ^ (2 * H₂ - 2) *
          (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
      else
        (h : ℝ) ^ (2 * H₁ - 2) *
          (cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ *
              Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂) +
            cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ *
              Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) - cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂)) := by
  rfl

@[simp, grind =]
theorem cfgnAcvfAsymptotic_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      if H₂ < H₁ then
        (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 / 2) * (h : ℝ) ^ (2 * H₁ - 2) *
          (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
      else if H₁ < H₂ then
        (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 / 2) * (h : ℝ) ^ (2 * H₂ - 2) *
          (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
      else
        (h : ℝ) ^ (2 * H₁ - 2) *
          (cfgnStatAmp kind H₁ H₂ ρ σ₁ σ₂ *
              Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H₁ H₂ ρ σ₁ σ₂) +
            cfgnCycAmp kind H₁ H₂ ρ σ₁ σ₂ *
              Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) - cfgnCycPhase kind H₁ H₂ ρ σ₁ σ₂)) := by
  rfl

/-- Evaluation of `cfgnAcvfAsymptotic` in the dominant first-component regime `H₂ < H₁`. -/
theorem cfgnAcvfAsymptotic_of_gt (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH : H₂ < H₁)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 / 2) * (h : ℝ) ^ (2 * H₁ - 2) *
        (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) := by
  rw [cfgnAcvfAsymptotic_apply, ite_eq_left hH]

/-- Evaluation of `cfgnAcvfAsymptotic` in the dominant second-component regime `H₁ < H₂`. -/
theorem cfgnAcvfAsymptotic_of_lt (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH : H₁ < H₂)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      (cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 / 2) * (h : ℝ) ^ (2 * H₂ - 2) *
        (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) := by
  rw [cfgnAcvfAsymptotic_apply, ite_eq_right (not_lt.mpr hH.le), ite_eq_left hH]

/-- Evaluation of `cfgnAcvfAsymptotic` in the balanced Hurst regime `H₁ = H₂ = H`. -/
theorem cfgnAcvfAsymptotic_of_eq (kind : BivariateFbmKind) (H ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfAsymptotic kind H H ρ σ₁ σ₂ ω₀ n h =
      (h : ℝ) ^ (2 * H - 2) *
        (cfgnStatAmp kind H H ρ σ₁ σ₂ *
            Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H H ρ σ₁ σ₂) +
          cfgnCycAmp kind H H ρ σ₁ σ₂ *
            Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) - cfgnCycPhase kind H H ρ σ₁ σ₂)) := by
  rw [cfgnAcvfAsymptotic_apply, ite_eq_right (lt_irrefl H), ite_eq_right (lt_irrefl H)]

/-- Model independence of the large-lag ACVF asymptotics: for all `H₁, H₂ ∈ (0, 1)`, causal and
well-balanced cfGn have identical `cfgnAcvfAsymptotic`. -/
theorem cfgnAcvfAsymptotic_causal_eq_wellBalanced {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n h : ℤ) :
    cfgnAcvfAsymptotic .causal H₁ H₂ ρ σ₁ σ₂ ω₀ n h =
      cfgnAcvfAsymptotic .wellBalanced H₁ H₂ ρ σ₁ σ₂ ω₀ n h := by
  rcases lt_trichotomy H₂ H₁ with hgt | heq | hlt
  · rw [cfgnAcvfAsymptotic_of_gt .causal hgt, cfgnAcvfAsymptotic_of_gt .wellBalanced hgt,
      cfgnAsymptoticEntry_diag_causal_eq_wellBalanced]
  · subst heq
    rw [cfgnAcvfAsymptotic_of_eq .causal, cfgnAcvfAsymptotic_of_eq .wellBalanced,
      cfgnStatAmp_causal_eq_wellBalanced hH₂0 hH₂1,
      cfgnStatPhase_causal_eq_wellBalanced hH₂0 hH₂1,
      cfgnCycAmp_causal_eq_wellBalanced hH₂0 hH₂1,
      cfgnCycPhase_causal_eq_wellBalanced hH₂0 hH₂1]
  · rw [cfgnAcvfAsymptotic_of_lt .causal hlt, cfgnAcvfAsymptotic_of_lt .wellBalanced hlt,
      cfgnAsymptoticEntry_diag_causal_eq_wellBalanced]

private lemma abs_half_add_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(a + b) / 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_one two_pos]
  linarith [abs_add_le a b]

private lemma tendsto_mul_bounded_zero {f w : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hw : ∀ h : ℕ, |w h| ≤ 1) :
    Tendsto (fun h : ℕ ↦ f h * w h) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun h ↦ ?_)
    (by simpa only [Real.norm_eq_abs, abs_zero] using hf.norm)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg (f h)) (hw h)

private lemma tendsto_dominant_cov_mul_bounded (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (c : ℝ) (hc : bivariateFgnAsymptoticConst kind H₁ H₂ ρ σ₁ σ₂ = c) {w : ℕ → ℝ}
    (hw : ∀ h : ℕ, |w h| ≤ 1) :
    Tendsto
      (fun h : ℕ ↦
        (bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) - c * (h : ℝ) ^ (H₁ + H₂ - 2)) * w h /
          (h : ℝ) ^ (H₁ + H₂ - 2))
      atTop (𝓝 0) := by
  have ht := tendsto_bivariateFgnCov_asymptotic kind H₁ H₂ ρ σ₁ σ₂
  rw [hc] at ht
  refine (tendsto_mul_bounded_zero ht hw).congr fun h ↦ ?_
  ring

private lemma tendsto_subdominant_cov_mul_bounded (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    {β : ℝ} (hβ : H₁ + H₂ - 2 < β) {w : ℕ → ℝ} (hw : ∀ h : ℕ, |w h| ≤ 1) :
    Tendsto
      (fun h : ℕ ↦ bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) * w h / (h : ℝ) ^ β)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := (isBigO_bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂).exists_pos
  rw [isBigOWith_iff] at hC
  have hpow : Tendsto (fun h : ℕ ↦ C * (h : ℝ) ^ (-(β - (H₁ + H₂ - 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 1, hC] with h hh hbd
  have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hβ_pos : 0 < (h : ℝ) ^ β := Real.rpow_pos_of_pos hh0 β
  have hα_pos : 0 < (h : ℝ) ^ (H₁ + H₂ - 2) := Real.rpow_pos_of_pos hh0 (H₁ + H₂ - 2)
  simp only [Real.norm_eq_abs] at hbd ⊢
  rw [abs_div, abs_mul, abs_of_pos hβ_pos]
  calc
    |bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ)| * |w h| / (h : ℝ) ^ β
        ≤ (C * |(h : ℝ) ^ (H₁ + H₂ - 2)|) * 1 / (h : ℝ) ^ β := by gcongr; exact hw h
    _ = C * ((h : ℝ) ^ (H₁ + H₂ - 2) / (h : ℝ) ^ β) := by
          rw [abs_of_pos hα_pos, mul_one, mul_div_assoc]
    _ = C * (h : ℝ) ^ (-(β - (H₁ + H₂ - 2))) := by rw [← Real.rpow_sub hh0]; ring_nf

private lemma tendsto_half_cov_comb_asymptotic (kind : BivariateFbmKind) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ : ℝ) (s₁₁ s₁₀ s₀₁ : ℝ) {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ h : ℕ, |w₁ h| ≤ 1) (hw₂ : ∀ h : ℕ, |w₂ h| ≤ 1) :
    Tendsto
      (fun h : ℕ ↦
        (1 / 2) *
          (((bivariateFgnCov kind H H 1 σ₁ σ₁ (h : ℤ) -
                cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 0 * (h : ℝ) ^ (2 * H - 2)) * w₁ h +
              s₁₁ * ((bivariateFgnCov kind H H 1 σ₂ σ₂ (h : ℤ) -
                cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 1 * (h : ℝ) ^ (2 * H - 2)) * w₁ h)) +
            (s₁₀ * ((bivariateFgnCov kind H H ρ σ₂ σ₁ (h : ℤ) -
                cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 0 * (h : ℝ) ^ (2 * H - 2)) * w₂ h) +
              s₀₁ * ((bivariateFgnCov kind H H ρ σ₁ σ₂ (h : ℤ) -
                cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 1 * (h : ℝ) ^ (2 * H - 2)) * w₂ h))) /
          (h : ℝ) ^ (2 * H - 2))
      atTop (𝓝 0) := by
  have hH2 : H + H - 2 = 2 * H - 2 := by ring
  have h00 := tendsto_dominant_cov_mul_bounded kind H H 1 σ₁ σ₁
    (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 0)
    ((cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 0 (by simp [hH0]) (by simp [hH1])).symm) hw₁
  have h11 := tendsto_dominant_cov_mul_bounded kind H H 1 σ₂ σ₂
    (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 1)
    ((cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 1 (by simp [hH0]) (by simp [hH1])).symm) hw₁
  have h10 := tendsto_dominant_cov_mul_bounded kind H H ρ σ₂ σ₁
    (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 0)
    (by simpa only [fin2_one_ne_zero, ↓reduceIte] using
      (cfgnAsymptoticEntry_eq_of_hurst_eq kind hH0 hH1 ρ σ₁ σ₂ 1 0).symm) hw₂
  have h01 := tendsto_dominant_cov_mul_bounded kind H H ρ σ₁ σ₂
    (cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 1)
    (by simpa only [fin2_zero_ne_one, fin2_one_ne_zero, ↓reduceIte] using
      (cfgnAsymptoticEntry_eq_of_hurst_eq kind hH0 hH1 ρ σ₁ σ₂ 0 1).symm) hw₂
  have hsum :
      Tendsto
        (fun h : ℕ ↦
          (1 / 2) *
            (((bivariateFgnCov kind H H 1 σ₁ σ₁ (h : ℤ) -
                  cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 0 * (h : ℝ) ^ (H + H - 2)) * w₁ h /
                (h : ℝ) ^ (H + H - 2) +
              s₁₁ * ((bivariateFgnCov kind H H 1 σ₂ σ₂ (h : ℤ) -
                  cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 1 * (h : ℝ) ^ (H + H - 2)) * w₁ h /
                (h : ℝ) ^ (H + H - 2))) +
              (s₁₀ * ((bivariateFgnCov kind H H ρ σ₂ σ₁ (h : ℤ) -
                  cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 1 0 * (h : ℝ) ^ (H + H - 2)) * w₂ h /
                (h : ℝ) ^ (H + H - 2)) +
              s₀₁ * ((bivariateFgnCov kind H H ρ σ₁ σ₂ (h : ℤ) -
                  cfgnAsymptoticEntry kind H H ρ σ₁ σ₂ 0 1 * (h : ℝ) ^ (H + H - 2)) * w₂ h /
                (h : ℝ) ^ (H + H - 2)))))
        atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((h00.add (h11.const_mul s₁₁)).add ((h10.const_mul s₁₀).add (h01.const_mul s₀₁))).const_mul
        (1 / 2)
  refine hsum.congr fun h ↦ ?_
  rw [hH2]
  ring

/-- Stationary component `γ̇(h)` asymptotic limit at equal Hurst parameters `H₁ = H₂ = H`:
`(γ̇(h) - h^{2H - 2} A_stat cos(ω₀ h - φ_stat)) / h^{2H - 2} → 0`. -/
theorem tendsto_cfgnAcvfStat_asymptotic (kind : BivariateFbmKind) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ ω₀ : ℝ) :
    Tendsto
      (fun h : ℕ ↦
        (cfgnAcvfStat kind H H ρ σ₁ σ₂ ω₀ (h : ℤ) -
            (h : ℝ) ^ (2 * H - 2) * cfgnStatAmp kind H H ρ σ₁ σ₂ *
              Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H H ρ σ₁ σ₂)) /
          (h : ℝ) ^ (2 * H - 2))
      atTop (𝓝 0) := by
  refine (tendsto_half_cov_comb_asymptotic kind hH0 hH1 ρ σ₁ σ₂ 1 1 (-1)
    (fun h ↦ Real.abs_cos_le_one (ω₀ * (h : ℝ)))
    (fun h ↦ Real.abs_sin_le_one (ω₀ * (h : ℝ)))).congr fun h ↦ ?_
  rw [cfgnAcvfStat_apply, Int.cast_natCast, mul_assoc ((h : ℝ) ^ (2 * H - 2)),
    ← half_stat_linear_comb_eq_cfgnStatAmp_mul_cos]
  simp only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
  ring

/-- Cyclic component `γ̃(n, h)` asymptotic limit at equal Hurst parameters `H₁ = H₂ = H`:
`(γ̃(n, h) - h^{2H - 2} A_cyc cos(ω₀ (2n + h) - φ_cyc)) / h^{2H - 2} → 0`. -/
theorem tendsto_cfgnAcvfCyc_asymptotic (kind : BivariateFbmKind) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    Tendsto
      (fun h : ℕ ↦
        (cfgnAcvfCyc kind H H ρ σ₁ σ₂ ω₀ n (h : ℤ) -
            (h : ℝ) ^ (2 * H - 2) * cfgnCycAmp kind H H ρ σ₁ σ₂ *
              Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) - cfgnCycPhase kind H H ρ σ₁ σ₂)) /
          (h : ℝ) ^ (2 * H - 2))
      atTop (𝓝 0) := by
  refine (tendsto_half_cov_comb_asymptotic kind hH0 hH1 ρ σ₁ σ₂ (-1) 1 1
    (fun h ↦ Real.abs_cos_le_one (ω₀ * (2 * (n : ℝ) + (h : ℝ))))
    (fun h ↦ Real.abs_sin_le_one (ω₀ * (2 * (n : ℝ) + (h : ℝ))))).congr fun h ↦ ?_
  rw [cfgnAcvfCyc_apply, Int.cast_natCast, mul_assoc ((h : ℝ) ^ (2 * H - 2)),
    ← half_cyc_linear_comb_eq_cfgnCycAmp_mul_cos]
  simp only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte]
  ring

private lemma tendsto_cfgnAcvf_asymptotic_of_gt (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH : H₂ < H₁) (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    Tendsto
      (fun h : ℕ ↦
        (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ) -
            cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) /
          (h : ℝ) ^ (2 * H₁ - 2))
      atTop (𝓝 0) := by
  let w₁ : ℕ → ℝ := fun h ↦
    (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₂ : ℕ → ℝ := fun h ↦
    (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₃ : ℕ → ℝ := fun h ↦
    (Real.sin (ω₀ * (h : ℝ)) + Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₄ : ℕ → ℝ := fun h ↦
    (-Real.sin (ω₀ * (h : ℝ)) + Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  have hc00 : bivariateFgnAsymptoticConst kind H₁ H₁ 1 σ₁ σ₁ =
      cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 :=
    (cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 0 (by simp [hH₁0]) (by simp [hH₁1])).symm
  have h00 := tendsto_dominant_cov_mul_bounded kind H₁ H₁ 1 σ₁ σ₁ _ hc00 (w := w₁) fun h ↦
    abs_half_add_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have h11 := tendsto_subdominant_cov_mul_bounded kind H₂ H₂ 1 σ₂ σ₂ (β := 2 * H₁ - 2)
    (by linarith) (w := w₂) fun h ↦
    abs_half_add_le_one (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_cos_le_one _)
  have h10 := tendsto_subdominant_cov_mul_bounded kind H₂ H₁ ρ σ₂ σ₁ (β := 2 * H₁ - 2)
    (by linarith) (w := w₃) fun h ↦
    abs_half_add_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have h01 := tendsto_subdominant_cov_mul_bounded kind H₁ H₂ ρ σ₁ σ₂ (β := 2 * H₁ - 2)
    (by linarith) (w := w₄) fun h ↦
    abs_half_add_le_one (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hcomb :
      Tendsto
        (fun h : ℕ ↦
          (bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ (h : ℤ) -
                cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 * (h : ℝ) ^ (H₁ + H₁ - 2)) * w₁ h /
              (h : ℝ) ^ (H₁ + H₁ - 2) +
            bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ (h : ℤ) * w₂ h / (h : ℝ) ^ (2 * H₁ - 2) +
            bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ (h : ℤ) * w₃ h / (h : ℝ) ^ (2 * H₁ - 2) +
            bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) * w₄ h / (h : ℝ) ^ (2 * H₁ - 2))
        atTop (𝓝 0) := by
    simpa only [add_zero] using ((h00.add h11).add h10).add h01
  refine hcomb.congr fun h ↦ ?_
  rw [cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply, cfgnAcvfAsymptotic_of_gt kind hH,
    show H₁ + H₁ - 2 = 2 * H₁ - 2 by ring]
  simp only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, Int.cast_natCast, w₁, w₂,
    w₃, w₄]
  ring

private lemma tendsto_cfgnAcvf_asymptotic_of_lt (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (hH : H₁ < H₂) (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    Tendsto
      (fun h : ℕ ↦
        (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ) -
            cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) /
          (h : ℝ) ^ (2 * H₂ - 2))
      atTop (𝓝 0) := by
  let w₁ : ℕ → ℝ := fun h ↦
    (Real.cos (ω₀ * (h : ℝ)) + Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₂ : ℕ → ℝ := fun h ↦
    (Real.cos (ω₀ * (h : ℝ)) - Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₃ : ℕ → ℝ := fun h ↦
    (Real.sin (ω₀ * (h : ℝ)) + Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  let w₄ : ℕ → ℝ := fun h ↦
    (-Real.sin (ω₀ * (h : ℝ)) + Real.sin (ω₀ * (2 * (n : ℝ) + (h : ℝ)))) / 2
  have hc11 : bivariateFgnAsymptoticConst kind H₂ H₂ 1 σ₂ σ₂ =
      cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 :=
    (cfgnAsymptoticEntry_diag_eq kind ρ σ₁ σ₂ 1 (by simp [hH₂0]) (by simp [hH₂1])).symm
  have h11 := tendsto_dominant_cov_mul_bounded kind H₂ H₂ 1 σ₂ σ₂ _ hc11 (w := w₂) fun h ↦
    abs_half_add_le_one (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_cos_le_one _)
  have h00 := tendsto_subdominant_cov_mul_bounded kind H₁ H₁ 1 σ₁ σ₁ (β := 2 * H₂ - 2)
    (by linarith) (w := w₁) fun h ↦
    abs_half_add_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have h10 := tendsto_subdominant_cov_mul_bounded kind H₂ H₁ ρ σ₂ σ₁ (β := 2 * H₂ - 2)
    (by linarith) (w := w₃) fun h ↦
    abs_half_add_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have h01 := tendsto_subdominant_cov_mul_bounded kind H₁ H₂ ρ σ₁ σ₂ (β := 2 * H₂ - 2)
    (by linarith) (w := w₄) fun h ↦
    abs_half_add_le_one (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hcomb :
      Tendsto
        (fun h : ℕ ↦
          (bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ (h : ℤ) -
                cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 * (h : ℝ) ^ (H₂ + H₂ - 2)) * w₂ h /
              (h : ℝ) ^ (H₂ + H₂ - 2) +
            bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ (h : ℤ) * w₁ h / (h : ℝ) ^ (2 * H₂ - 2) +
            bivariateFgnCov kind H₂ H₁ ρ σ₂ σ₁ (h : ℤ) * w₃ h / (h : ℝ) ^ (2 * H₂ - 2) +
            bivariateFgnCov kind H₁ H₂ ρ σ₁ σ₂ (h : ℤ) * w₄ h / (h : ℝ) ^ (2 * H₂ - 2))
        atTop (𝓝 0) := by
    simpa only [add_zero] using ((h11.add h00).add h10).add h01
  refine hcomb.congr fun h ↦ ?_
  rw [cfgnAcvf_apply, cfgnAcvfStat_apply, cfgnAcvfCyc_apply, cfgnAcvfAsymptotic_of_lt kind hH,
    show H₂ + H₂ - 2 = 2 * H₂ - 2 by ring]
  simp only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, Int.cast_natCast, w₁, w₂,
    w₃, w₄]
  ring

/-- For all `H₁, H₂ ∈ (0, 1)`, `ρ, σ₁, σ₂, ω₀ ∈ ℝ`, and `n ∈ ℤ`, the normalized approximation
error `(γ_Y(n, h) - cfgnAcvfAsymptotic ... n h) / h ^ (2 * max H₁ H₂ - 2)` converges to `0` as
`h → ∞` in `ℕ`. -/
theorem tendsto_cfgnAcvf_asymptotic (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    Tendsto
      (fun h : ℕ ↦
        (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ) -
            cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) /
          (h : ℝ) ^ (2 * max H₁ H₂ - 2))
      atTop (𝓝 0) := by
  rcases lt_trichotomy H₂ H₁ with hgt | heq | hlt
  · rw [max_eq_left hgt.le]
    exact tendsto_cfgnAcvf_asymptotic_of_gt kind hH₁0 hH₁1 hgt ρ σ₁ σ₂ ω₀ n
  · subst heq
    rw [max_self]
    have hstat := tendsto_cfgnAcvfStat_asymptotic kind hH₂0 hH₂1 ρ σ₁ σ₂ ω₀
    have hcyc := tendsto_cfgnAcvfCyc_asymptotic kind hH₂0 hH₂1 ρ σ₁ σ₂ ω₀ n
    have hadd :
        Tendsto
          (fun h : ℕ ↦
            (cfgnAcvfStat kind H₂ H₂ ρ σ₁ σ₂ ω₀ (h : ℤ) -
                (h : ℝ) ^ (2 * H₂ - 2) * cfgnStatAmp kind H₂ H₂ ρ σ₁ σ₂ *
                  Real.cos (ω₀ * (h : ℝ) - cfgnStatPhase kind H₂ H₂ ρ σ₁ σ₂)) /
                (h : ℝ) ^ (2 * H₂ - 2) +
              (cfgnAcvfCyc kind H₂ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ) -
                  (h : ℝ) ^ (2 * H₂ - 2) * cfgnCycAmp kind H₂ H₂ ρ σ₁ σ₂ *
                    Real.cos (ω₀ * (2 * (n : ℝ) + (h : ℝ)) -
                      cfgnCycPhase kind H₂ H₂ ρ σ₁ σ₂)) /
                (h : ℝ) ^ (2 * H₂ - 2))
          atTop (𝓝 0) := by
      simpa only [add_zero] using hstat.add hcyc
    refine hadd.congr fun h ↦ ?_
    rw [cfgnAcvf_apply, cfgnAcvfAsymptotic_of_eq, Int.cast_natCast]
    ring
  · rw [max_eq_right hlt.le]
    exact tendsto_cfgnAcvf_asymptotic_of_lt kind hH₂0 hH₂1 hlt ρ σ₁ σ₂ ω₀ n

/-- Little-o large-lag ACVF asymptotic error:
`γ_Y(n, h) - cfgnAcvfAsymptotic ... n h = o(h ^ (2 * max H₁ H₂ - 2))` as `h → ∞` in `ℕ`. -/
theorem isLittleO_cfgnAcvf_sub_asymptotic (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    (fun h : ℕ ↦
        cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ) -
          cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) =o[atTop]
      (fun h : ℕ ↦ (h : ℝ) ^ (2 * max H₁ H₂ - 2)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_cfgnAcvf_asymptotic kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ ω₀ n
  · filter_upwards [eventually_ge_atTop 1] with h hh hgh
    exact absurd hgh (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _).ne'

/-- Process-level large-lag ACVF convergence directly on the covariance of `cfgn` over
`(P₁.prod P₂)` for `H₁, H₂ ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem tendsto_cfgn_covariance_asymptotic {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
    (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
    (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
    (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
    (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) (n : ℤ) :
    Tendsto
      (fun h : ℕ ↦
        (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n + (h : ℤ)),
              cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ n;
              P₁.prod P₂] -
            cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) /
          (h : ℝ) ^ (2 * max H₁ H₂ - 2))
      atTop (𝓝 0) := by
  simpa only [cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0
    hH₂1 hρ σ₁ σ₂ ω₀ n] using
    tendsto_cfgnAcvf_asymptotic kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ ω₀ n

/-- Whenever `|cfgnAcvfAsymptotic ... h| ≥ δ * h ^ (2 * max H₁ H₂ - 2)` eventually for some
`δ > 0`, `cfgnAcvf` is multiplicatively asymptotically equivalent (`~[atTop]`) to
`cfgnAcvfAsymptotic`. -/
theorem isEquivalent_cfgnAcvf_asymptotic_of_lower_bound (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ ω₀ : ℝ) (n : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ᶠ h : ℕ in atTop,
      δ * (h : ℝ) ^ (2 * max H₁ H₂ - 2) ≤
        |cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)|) :
    (fun h : ℕ ↦ cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) ~[atTop]
      (fun h : ℕ ↦ cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) := by
  have hbig :
      (fun h : ℕ ↦ (h : ℝ) ^ (2 * max H₁ H₂ - 2)) =O[atTop]
        (fun h : ℕ ↦ cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ ω₀ n (h : ℤ)) := by
    refine IsBigO.of_bound (δ⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1, hlow] with h hh hbd
    have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hpow_pos : 0 < (h : ℝ) ^ (2 * max H₁ H₂ - 2) := Real.rpow_pos_of_pos hh0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow_pos, ← div_eq_inv_mul,
      le_div_iff₀' hδ]
    exact hbd
  exact ((isLittleO_cfgnAcvf_sub_asymptotic kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ ω₀
    n).trans_isBigO hbig).isEquivalent

/-- At zero modulation frequency `ω₀ = 0` with `H₂ < H₁`, `H₁ ≠ 1 / 2`, and `σ₁ ≠ 0`,
`cfgnAcvf` is multiplicatively asymptotically equivalent (`~[atTop]`) to `cfgnAcvfAsymptotic`. -/
theorem isEquivalent_cfgnAcvf_asymptotic_zero_freq_of_gt (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (hH : H₂ < H₁) (hH₁_half : H₁ ≠ 1 / 2) (ρ : ℝ) {σ₁ : ℝ} (hσ₁ : σ₁ ≠ 0) (σ₂ : ℝ) (n : ℤ) :
    (fun h : ℕ ↦ cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ 0 n (h : ℤ)) ~[atTop]
      (fun h : ℕ ↦ cfgnAcvfAsymptotic kind H₁ H₂ ρ σ₁ σ₂ 0 n (h : ℤ)) := by
  let c : ℝ := cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    rw [cfgnAsymptoticEntry_apply, ite_eq_left rfl, ite_eq_left rfl]
    have h2H₁ : H₁ + H₁ ≠ 0 := by linarith
    have h2H₁_1 : H₁ + H₁ - 1 ≠ 0 := fun h ↦ hH₁_half (by linarith)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ₁ hσ₁) one_ne_zero)
      (div_ne_zero (mul_ne_zero h2H₁ h2H₁_1) two_ne_zero)
  refine isEquivalent_cfgnAcvf_asymptotic_of_lower_bound kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ 0 n
    (abs_pos.mpr hc_ne) ?_
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hpow_pos : 0 ≤ (h : ℝ) ^ (2 * H₁ - 2) :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hh) _).le
  rw [cfgnAcvfAsymptotic_of_gt kind hH, max_eq_left hH.le]
  simp only [Int.cast_natCast, zero_mul, Real.cos_zero, show (1 : ℝ) + 1 = 2 by norm_num]
  rw [show cfgnAsymptoticEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 / 2 * (h : ℝ) ^ (2 * H₁ - 2) * 2 =
      c * (h : ℝ) ^ (2 * H₁ - 2) by dsimp [c]; ring,
    abs_mul, abs_of_nonneg hpow_pos]

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Exact variance of unit-amplitude `cfgn` at time `0`: `Var[Y(0)] = σ₁²` for all
`H₁, H₂ ∈ (0, 1)` and `|ρ| ≤ 1`. -/
theorem cfgn_variance_zero {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
    (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
    (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
    (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
    (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) :
    Var[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ 0; P₁.prod P₂] =
      σ₁ ^ 2 := by
  have hm := memLp_cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ 0
  have hcov := cfgn_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0
    hH₂1 hρ σ₁ σ₂ ω₀ 0 0
  rw [add_zero] at hcov
  rw [← covariance_self hm.aemeasurable, hcov, cfgnAcvf_apply, cfgnAcvfStat_apply,
    cfgnAcvfCyc_apply]
  simp only [Int.cast_zero, mul_zero, add_zero, Real.cos_zero, Real.sin_zero,
    bivariateFgnCovEntry_apply, ↓reduceIte, bivariateFgnCov_apply,
    bivariateFbmWeight_self_one hH₁0 hH₁1]
  have hH1_ne : H₁ + H₁ ≠ 0 := by linarith
  simp only [zero_add, abs_one, Real.one_rpow, zero_sub, abs_neg, abs_zero,
    Real.zero_rpow hH1_ne]
  ring

/-- **Concrete intended-domain non-vacuity witness for time-domain cfGn properties.**
Instantiates `exists_twoSidedWienerDriver` twice to construct a genuine Gaussian product
probability space `(Ω₁ × Ω₂, P₁.prod P₂)` and verifies jointly for BOTH `.causal` and
`.wellBalanced` cfGn at `ω₀ = 0.1 π`, `ρ = 0.15`, `σ₁ = σ₂ = 1`, and `(H₁, H₂) ∈ {(0.85, 0.4),
(0.4, 0.85), (0.75, 0.75)}` that the resulting discrete-time process is a centered Gaussian
process with `Var[Y(0)] = 1`, admits cyclostationary period `10` and a unique minimal period,
and satisfies large-lag ACVF convergence to `cfgnAcvfAsymptotic`. -/
theorem exists_cfgn_section5_witness :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      ∀ (kind : BivariateFbmKind) {H₁ H₂ : ℝ},
        ((H₁, H₂) = ((0.85 : ℝ), (0.4 : ℝ)) ∨
          (H₁, H₂) = ((0.4 : ℝ), (0.85 : ℝ)) ∨
          (H₁, H₂) = ((0.75 : ℝ), (0.75 : ℝ))) →
        IsGaussianProcess
            (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
              (0.1 * Real.pi) (n : ℤ))
            (P₁.prod P₂) ∧
          (∀ n : ℕ, ∫ ω, cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
              (0.1 * Real.pi) (n : ℤ) ω ∂(P₁.prod P₂) = 0) ∧
          Var[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
              (0.1 * Real.pi) 0; P₁.prod P₂] = 1 ∧
          IsCyclostationaryPeriodNat
            (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
              (0.1 * Real.pi) (n : ℤ))
            (P₁.prod P₂) 10 ∧
          (∃! T : ℕ, IsSecondOrderCyclostationaryNat
            (fun n : ℕ ↦ cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
              (0.1 * Real.pi) (n : ℤ))
            (P₁.prod P₂) T) ∧
          (∀ n : ℤ, Tendsto
            (fun h : ℕ ↦
              (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
                    (0.1 * Real.pi) (n + (h : ℤ)),
                  cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
                    (0.1 * Real.pi) n; P₁.prod P₂] -
                cfgnAcvfAsymptotic kind H₁ H₂ 0.15 1 1 (0.1 * Real.pi) n (h : ℤ)) /
              (h : ℝ) ^ (2 * max H₁ H₂ - 2))
            atTop (𝓝 0)) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg,
    hpos₁, hneg₁, hind₁, hpos₂, hneg₂, hind₂, fun kind H₁ H₂ hH ↦ ?_⟩
  have hH_bounds : (0 < H₁ ∧ H₁ < 1) ∧ (0 < H₂ ∧ H₂ < 1) := by
    rcases hH with h1 | h2 | h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; constructor <;> constructor <;> norm_num
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; constructor <;> constructor <;> norm_num
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; constructor <;> constructor <;> norm_num
  obtain ⟨⟨hH₁0, hH₁1⟩, ⟨hH₂0, hH₂1⟩⟩ := hH_bounds
  have hρ : |(0.15 : ℝ)| ≤ 1 := by norm_num
  have hper : ∃ k : ℤ, 2 * (0.1 * Real.pi) * ((10 : ℕ) : ℝ) = 2 * Real.pi * (k : ℝ) :=
    ⟨1, by push_cast; ring⟩
  refine ⟨cfgn_nat_isGaussianProcess hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
      (0.1 * Real.pi),
    fun n ↦ cfgn_integral_eq_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1
      (0.1 * Real.pi) (n : ℤ),
    ?_,
    cfgn_isCyclostationaryPeriodNat hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
      hρ 1 1 (0.1 * Real.pi) (by decide) hper,
    exists_cfgn_isSecondOrderCyclostationaryNat hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1
      hH₂0 hH₂1 hρ 1 1 (0.1 * Real.pi) (by decide) hper,
    fun n ↦ tendsto_cfgn_covariance_asymptotic hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1
      hH₂0 hH₂1 hρ 1 1 (0.1 * Real.pi) n⟩
  simpa using cfgn_variance_zero hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1
    hρ 1 1 (0.1 * Real.pi)

end Papers.arxiv_2604_22813
