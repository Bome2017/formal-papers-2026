module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.CaputoDifference
public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial

/-!
# Core Definitions for Fractional-Difference State-Space Trend Estimation

This module defines the canonical finite-sequence fractional summation and differencing operators,
the penalized least-squares and weighted least-squares estimators, the short-range-dependent
fractional trend state-space model assumptions, spectral density and asymptotic risk constants,
and the auxiliary Toeplitz, Hankel, discrete sine quadrature, and Mallows selection objects,
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.fracKernel`, `fracOp`, `fracMatrix`, `Smat`, `Sbar`: finite-sequence
  fractional summation/difference operators and the truncated difference matrix `S^{(r-1)}`.
- `Papers.arxiv_2609_06727.hatMatrix`, `penalizedObj`, `mu1Term`, `wlsObj`, `wlsEstimator`:
  penalized least-squares smoother, initial-condition trend component, and WLS estimator.
- `Papers.arxiv_2609_06727.gridPoint`, `symbolS`, `constC1`, `constC2`, `refinedApprox`,
  `hVar`, `hBias`, `scaleLower`, `scaleUpper`, `psiScale`: frequency grid, trigonometric symbol,
  beta-function asymptotic constants, boundary approximation, and scaling kernels.
- `Papers.arxiv_2609_06727.sigmaGammaSq`, `spectralDensity`, `AssumptionMain`, `trendVec`,
  `obsVec`, `trendEst`, `condMeanEst`, `mseAvg`, `biasSqAvg`, `varAvg`, `snr`: stochastic model,
  standing assumptions, and bias-variance risk decomposition.
- `Papers.arxiv_2609_06727.hankelSymbolMatrix`, `sineQuadMatrix`, `mallowsCriterion`,
  `mallowsZeroFreqCriterion`, `localLinearWindow`, `localLinearObj`: matrix decomposition objects,
  Mallows-type parameter selection criteria, and local-linear regression window/objective.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 2: `\label{eq_definitionoperator}`, `\label{eq_sigmaform}`.
- Section 3: `\label{eq_spectraldensity}`, `\label{eq_biasandvariancedefinition}`.
- Section 4: `\label{eq_selectioncriterion}`,
  `\label{eq_selectioncriterionzero}`.
- Appendices A--B: `\label{eq_someimportantnotations}`, `\label{lem_aux_toeplitz}`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for source statement notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open ComplexConjugate Finset MeasureTheory Matrix ProbabilityTheory
open scoped Real

/-! ### 1. Fractional Summation and Differencing Operators -/

/-- The fractional binomial kernel `(-1)^k * C(-d, k)` for order `d : ℝ` and lag `k : ℕ`. -/
def fracKernel (d : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (-d) k

lemma fracKernel_def (d : ℝ) :
    fracKernel d = fun k ↦ (-1 : ℝ) ^ k * Ring.choose (-d) k := by
  rfl

@[simp]
lemma fracKernel_apply (d : ℝ) (k : ℕ) :
    fracKernel d k = (-1 : ℝ) ^ k * Ring.choose (-d) k := by
  rfl

/-- The finite-sequence fractional operator `S_d : ℝⁿ → ℝⁿ` given by
`(S_d z)(t) = ∑ j ≤ t, (-1)^(t - j) C(-d, t - j) z(j)`. -/
def fracOp {n : ℕ} (d : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun t ↦ ∑ j : Fin n, if j ≤ t then fracKernel d (t.1 - j.1) * z j else 0

lemma fracOp_def {n : ℕ} (d : ℝ) (z : Fin n → ℝ) :
    fracOp d z = fun t ↦ ∑ j : Fin n, if j ≤ t then fracKernel d (t.1 - j.1) * z j else 0 := by
  rfl

@[simp]
lemma fracOp_apply {n : ℕ} (d : ℝ) (z : Fin n → ℝ) (t : Fin n) :
    fracOp d z t = ∑ j : Fin n, if j ≤ t then fracKernel d (t.1 - j.1) * z j else 0 := by
  rfl

/-- The lower-triangular `n × n` matrix representation of `S_d`. -/
def fracMatrix (n : ℕ) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun t j ↦ if j ≤ t then fracKernel d (t.1 - j.1) else 0

lemma fracMatrix_def (n : ℕ) (d : ℝ) :
    fracMatrix n d = Matrix.of fun t j ↦ if j ≤ t then fracKernel d (t.1 - j.1) else 0 := by
  rfl

@[simp]
lemma fracMatrix_apply (n : ℕ) (d : ℝ) (t j : Fin n) :
    fracMatrix n d t j = if j ≤ t then fracKernel d (t.1 - j.1) else 0 := by
  rfl

/-- The integer penalty cutoff `r(d) = ⌈d⌉₊ + 1` used in the penalized objective. -/
def diffOrderCeil (d : ℝ) : ℕ :=
  Nat.ceil d + 1

lemma diffOrderCeil_def (d : ℝ) : diffOrderCeil d = Nat.ceil d + 1 := by
  rfl

/-- The fractional difference matrix `S = S_{-d}` in `ℝ^{n × n}` with `(t, j)` entry
`(-1)^(t - j) C(d, t - j)` for `j ≤ t` and `0` for `j > t`. -/
def Smat (n : ℕ) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fracMatrix n (-d)

lemma Smat_def (n : ℕ) (d : ℝ) : Smat n d = fracMatrix n (-d) := by
  rfl

@[simp]
lemma Smat_apply (n : ℕ) (d : ℝ) (t j : Fin n) :
    Smat n d t j = if j ≤ t then fracKernel (-d) (t.1 - j.1) else 0 := by
  rfl

/-- The truncated difference matrix `S^{(r-1)}` obtained from `S` by deleting the first
`r - 1 = ⌈d⌉₊` rows. -/
def Sbar (n : ℕ) (d : ℝ) : Matrix (Fin (n - Nat.ceil d)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Smat n d ⟨i.1 + Nat.ceil d, by omega⟩ j

lemma Sbar_def (n : ℕ) (d : ℝ) :
    Sbar n d = Matrix.of fun i j ↦ Smat n d ⟨i.1 + Nat.ceil d, by omega⟩ j := by
  rfl

@[simp]
lemma Sbar_apply (n : ℕ) (d : ℝ) (i : Fin (n - Nat.ceil d)) (j : Fin n) :
    Sbar n d i j = Smat n d ⟨i.1 + Nat.ceil d, by omega⟩ j := by
  rfl

/-- The smoother matrix `H_{ν, d} = (I + ν (S^{(r-1)})ᵀ S^{(r-1)})⁻¹`. -/
def hatMatrix (n : ℕ) (ν d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + ν • ((Sbar n d)ᵀ * Sbar n d))⁻¹

lemma hatMatrix_def (n : ℕ) (ν d : ℝ) :
    hatMatrix n ν d = (1 + ν • ((Sbar n d)ᵀ * Sbar n d))⁻¹ := by
  rfl

/-- The penalized least-squares objective `‖y - μ‖₂² + ν ∑_{t ≥ r} ((S_{-d} μ)(t))²`. -/
def penalizedObj {n : ℕ} (ν d : ℝ) (y μ : Fin n → ℝ) : ℝ :=
  (∑ t : Fin n, (y t - μ t) ^ 2) + ν * ∑ t : Fin (n - Nat.ceil d), (Sbar n d *ᵥ μ) t ^ 2

lemma penalizedObj_def {n : ℕ} (ν d : ℝ) (y μ : Fin n → ℝ) :
    penalizedObj ν d y μ =
      (∑ t : Fin n, (y t - μ t) ^ 2) +
        ν * ∑ t : Fin (n - Nat.ceil d), (Sbar n d *ᵥ μ) t ^ 2 := by
  rfl

/-- The initial-condition trend component `μ₁(t) = ∑_{j=0}^{r-2} β_{r-2-j} (S_{d-1-j} 1)(t)`. -/
def mu1Term (n : ℕ) (d : ℝ) (β : Fin (Nat.ceil d) → ℝ) : Fin n → ℝ :=
  fun t ↦ ∑ j : Fin (Nat.ceil d), β (Fin.rev j) * fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t

lemma mu1Term_def (n : ℕ) (d : ℝ) (β : Fin (Nat.ceil d) → ℝ) :
    mu1Term n d β =
      fun t ↦ ∑ j : Fin (Nat.ceil d), β (Fin.rev j) * fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t := by
  rfl

@[simp]
lemma mu1Term_apply (n : ℕ) (d : ℝ) (β : Fin (Nat.ceil d) → ℝ) (t : Fin n) :
    mu1Term n d β t =
      ∑ j : Fin (Nat.ceil d), β (Fin.rev j) * fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t := by
  rfl

/-- The weighted least-squares objective
`(y - μ)ᵀ R_ε⁻¹ (y - μ) + ν μᵀ (S^{(r-1)})ᵀ S^{(r-1)} μ`. -/
def wlsObj {n : ℕ} (Rε : Matrix (Fin n) (Fin n) ℝ) (ν d : ℝ) (y μ : Fin n → ℝ) : ℝ :=
  dotProduct (y - μ) (Rε⁻¹ *ᵥ (y - μ)) + ν * dotProduct μ (((Sbar n d)ᵀ * Sbar n d) *ᵥ μ)

lemma wlsObj_def {n : ℕ} (Rε : Matrix (Fin n) (Fin n) ℝ) (ν d : ℝ) (y μ : Fin n → ℝ) :
    wlsObj Rε ν d y μ =
      dotProduct (y - μ) (Rε⁻¹ *ᵥ (y - μ)) +
        ν * dotProduct μ (((Sbar n d)ᵀ * Sbar n d) *ᵥ μ) := by
  rfl

/-- The weighted least-squares estimator `(R_ε⁻¹ + ν (S^{(r-1)})ᵀ S^{(r-1)})⁻¹ R_ε⁻¹ y`. -/
def wlsEstimator {n : ℕ} (Rε : Matrix (Fin n) (Fin n) ℝ) (ν d : ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  (Rε⁻¹ + ν • ((Sbar n d)ᵀ * Sbar n d))⁻¹ *ᵥ (Rε⁻¹ *ᵥ y)

lemma wlsEstimator_def {n : ℕ} (Rε : Matrix (Fin n) (Fin n) ℝ) (ν d : ℝ) (y : Fin n → ℝ) :
    wlsEstimator Rε ν d y = (Rε⁻¹ + ν • ((Sbar n d)ᵀ * Sbar n d))⁻¹ *ᵥ (Rε⁻¹ *ᵥ y) := by
  rfl

/-! ### 2. Frequency Grid, Trigonometric Symbol, Constants, and Scaling Kernels -/

/-- The grid points `x_j = π (n + 1 - j) / (n + 1)` indexed by 0-based `j : Fin n`. -/
def gridPoint (n : ℕ) (j : Fin n) : ℝ :=
  Real.pi * ((n : ℝ) - (j : ℝ)) / ((n : ℝ) + 1)

lemma gridPoint_def (n : ℕ) (j : Fin n) :
    gridPoint n j = Real.pi * ((n : ℝ) - (j : ℝ)) / ((n : ℝ) + 1) := by
  rfl

/-- The trigonometric difference symbol `s(u) = 2 (1 - cos u)`. -/
def symbolS (u : ℝ) : ℝ :=
  2 * (1 - Real.cos u)

lemma symbolS_def (u : ℝ) : symbolS u = 2 * (1 - Real.cos u) := by
  rfl

/-- The leading variance constant `c₁ = f(0) / (2 d π) * B(1/(2d), 2 - 1/(2d))`. -/
def constC1 (f₀ d : ℝ) : ℝ :=
  f₀ / (2 * d * Real.pi) * ProbabilityTheory.beta (1 / (2 * d)) (2 - 1 / (2 * d))

lemma constC1_def (f₀ d : ℝ) :
    constC1 f₀ d =
      f₀ / (2 * d * Real.pi) * ProbabilityTheory.beta (1 / (2 * d)) (2 - 1 / (2 * d)) := by
  rfl

/-- The leading bias constant `c₂ = τ² (2d - 1) / (2 d π) * B(1 - 1/(2d), 1 + 1/(2d))`. -/
def constC2 (τ d : ℝ) : ℝ :=
  τ ^ 2 * (2 * d - 1) / (2 * d * Real.pi) *
    ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d))

lemma constC2_def (τ d : ℝ) :
    constC2 τ d =
      τ ^ 2 * (2 * d - 1) / (2 * d * Real.pi) *
        ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d)) := by
  rfl

/-- The refined finite-sample boundary approximation `R_n^{ref}(ν)` for `d = 1/2`. -/
def refinedApprox (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) (ν : ℝ) : ℝ :=
  τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
      ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
        (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 +
    (1 / (n : ℝ)) *
      ∑ j : Fin n, f (gridPoint n j) / (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2

lemma refinedApprox_def (f : ℝ → ℝ) (τ : ℝ) (n : ℕ) (ν : ℝ) :
    refinedApprox f τ n ν =
      τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
          ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
            (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 +
        (1 / (n : ℝ)) *
          ∑ j : Fin n, f (gridPoint n j) / (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 := by
  rfl

/-- The variance scaling kernel `h_V(z) = (1 + z)⁻²`. -/
def hVar (z : ℝ) : ℝ :=
  1 / (1 + z) ^ 2

lemma hVar_def (z : ℝ) : hVar z = 1 / (1 + z) ^ 2 := by
  rfl

/-- The bias scaling kernel `h_B(z) = z (1 + z)⁻²`. -/
def hBias (z : ℝ) : ℝ :=
  z / (1 + z) ^ 2

lemma hBias_def (z : ℝ) : hBias z = z / (1 + z) ^ 2 := by
  rfl

/-- Lower integration limit `a_n = π ν^{1/(2d)} / (n + 1)`. -/
def scaleLower (d : ℝ) (n : ℕ) (ν : ℝ) : ℝ :=
  Real.pi * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1)

lemma scaleLower_def (d : ℝ) (n : ℕ) (ν : ℝ) :
    scaleLower d n ν = Real.pi * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1) := by
  rfl

/-- Upper integration limit `b_n = π n ν^{1/(2d)} / (n + 1)`. -/
def scaleUpper (d : ℝ) (n : ℕ) (ν : ℝ) : ℝ :=
  Real.pi * (n : ℝ) * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1)

lemma scaleUpper_def (d : ℝ) (n : ℕ) (ν : ℝ) :
    scaleUpper d n ν = Real.pi * (n : ℝ) * ν ^ (1 / (2 * d)) / ((n : ℝ) + 1) := by
  rfl

/-- The sinc-power factor `ψ(x) = (sin(x/2) / (x/2))^{2d}` extended continuously by `ψ(0) = 1`. -/
def psiScale (d u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.sin (u / 2) / (u / 2)) ^ (2 * d)

lemma psiScale_def (d u : ℝ) :
    psiScale d u = if u = 0 then 1 else (Real.sin (u / 2) / (u / 2)) ^ (2 * d) := by
  rfl

/-! ### 3. State-Space Model, Spectral Density, Standing Assumptions, and Risk Decomposition -/

/-- The Box-Cox scaled innovation variance `σ_γ²(d, n)` with the `d = 1/2` limit `τ² / log n`. -/
def sigmaGammaSq (d τ : ℝ) (n : ℕ) : ℝ :=
  if d = 1 / 2 then τ ^ 2 / Real.log n else τ ^ 2 / (((n : ℝ) ^ (2 * d - 1) - 1) / (2 * d - 1))

lemma sigmaGammaSq_def (d τ : ℝ) (n : ℕ) :
    sigmaGammaSq d τ n =
      if d = 1 / 2 then τ ^ 2 / Real.log n
      else τ ^ 2 / (((n : ℝ) ^ (2 * d - 1) - 1) / (2 * d - 1)) := by
  rfl

/-- The spectral density `f(ω) = Re(∑'_{h ∈ ℤ} ρ(h) exp(i h ω))` of a weakly stationary
process `ε` under `P`. -/
def spectralDensity {Ω : Type*} [MeasurableSpace Ω] (ε : ℤ → Ω → ℝ) (P : Measure Ω) (ω : ℝ) :
    ℝ :=
  (∑' h : ℤ, (autocovariance ε P h : ℂ) * Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))).re

lemma spectralDensity_def {Ω : Type*} [MeasurableSpace Ω] (ε : ℤ → Ω → ℝ) (P : Measure Ω)
    (ω : ℝ) :
    spectralDensity ε P ω =
      (∑' h : ℤ,
        (autocovariance ε P h : ℂ) * Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))).re := by
  rfl

/-- Standing model assumptions: short-range-dependent zero-mean stationary errors `ε` with
positive variance and autocovariance decay `O(|h|^{-2-δ})`, independent of i.i.d. zero-mean
innovations `γ` of variance `sigmaGammaSq d τ n` and bounded initial trend `μ₁`. -/
def AssumptionMain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ) (d τ : ℝ)
    (γ : (n : ℕ) → Fin n → Ω → ℝ) (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ) : Prop :=
  0 < d ∧ 0 < τ ∧
    IsWeaklyStationary ε P ∧
    (∀ t : ℤ, Measurable (ε t)) ∧
    (∀ t : ℤ, ∫ ω, ε t ω ∂P = 0) ∧
    0 < autocovariance ε P 0 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ t : Fin n, Measurable (γ n t)) ∧
      (∀ t : Fin n, MemLp (γ n t) 2 P) ∧
      (∀ t : Fin n, ∫ ω, γ n t ω ∂P = 0) ∧
      (∀ t : Fin n, Var[γ n t; P] = sigmaGammaSq d τ n) ∧
      iIndepFun (γ n) P ∧
      (∀ s t : Fin n, Measure.map (γ n s) P = Measure.map (γ n t) P) ∧
      (∀ j : Fin (Nat.ceil d), Measurable (β n j)) ∧
      (∀ j : Fin (Nat.ceil d), MemLp (β n j) 2 P) ∧
      IndepFun (fun ω ↦ (fun j ↦ β n j ω, fun t ↦ γ n t ω)) (fun ω (t : ℤ) ↦ ε t ω) P) ∧
    (∃ C₁ : ℝ, ∀ n : ℕ, 2 ≤ n →
      (∫ ω, ∑ t : Fin n, (mu1Term n d (fun j ↦ β n j ω) t) ^ 2 ∂P) / (n : ℝ) ≤ C₁)

lemma assumptionMain_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ)
    (d τ : ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ) (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ) :
    AssumptionMain P ε d τ γ β =
      (0 < d ∧ 0 < τ ∧
        IsWeaklyStationary ε P ∧
        (∀ t : ℤ, Measurable (ε t)) ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂P = 0) ∧
        0 < autocovariance ε P 0 ∧
        (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
          ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ)) ∧
        (∀ n : ℕ, 2 ≤ n →
          (∀ t : Fin n, Measurable (γ n t)) ∧
          (∀ t : Fin n, MemLp (γ n t) 2 P) ∧
          (∀ t : Fin n, ∫ ω, γ n t ω ∂P = 0) ∧
          (∀ t : Fin n, Var[γ n t; P] = sigmaGammaSq d τ n) ∧
          iIndepFun (γ n) P ∧
          (∀ s t : Fin n, Measure.map (γ n s) P = Measure.map (γ n t) P) ∧
          (∀ j : Fin (Nat.ceil d), Measurable (β n j)) ∧
          (∀ j : Fin (Nat.ceil d), MemLp (β n j) 2 P) ∧
          IndepFun (fun ω ↦ (fun j ↦ β n j ω, fun t ↦ γ n t ω)) (fun ω (t : ℤ) ↦ ε t ω) P) ∧
        (∃ C₁ : ℝ, ∀ n : ℕ, 2 ≤ n →
          (∫ ω, ∑ t : Fin n, (mu1Term n d (fun j ↦ β n j ω) t) ^ 2 ∂P) / (n : ℝ) ≤ C₁)) := by
  rfl

@[simp, grind =]
lemma assumptionMain_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℤ → Ω → ℝ}
    {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} :
    AssumptionMain P ε d τ γ β ↔
      0 < d ∧ 0 < τ ∧
        IsWeaklyStationary ε P ∧
        (∀ t : ℤ, Measurable (ε t)) ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂P = 0) ∧
        0 < autocovariance ε P 0 ∧
        (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
          ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ)) ∧
        (∀ n : ℕ, 2 ≤ n →
          (∀ t : Fin n, Measurable (γ n t)) ∧
          (∀ t : Fin n, MemLp (γ n t) 2 P) ∧
          (∀ t : Fin n, ∫ ω, γ n t ω ∂P = 0) ∧
          (∀ t : Fin n, Var[γ n t; P] = sigmaGammaSq d τ n) ∧
          iIndepFun (γ n) P ∧
          (∀ s t : Fin n, Measure.map (γ n s) P = Measure.map (γ n t) P) ∧
          (∀ j : Fin (Nat.ceil d), Measurable (β n j)) ∧
          (∀ j : Fin (Nat.ceil d), MemLp (β n j) 2 P) ∧
          IndepFun (fun ω ↦ (fun j ↦ β n j ω, fun t ↦ γ n t ω)) (fun ω (t : ℤ) ↦ ε t ω) P) ∧
        (∃ C₁ : ℝ, ∀ n : ℕ, 2 ≤ n →
          (∫ ω, ∑ t : Fin n, (mu1Term n d (fun j ↦ β n j ω) t) ^ 2 ∂P) / (n : ℝ) ≤ C₁) := by
  rfl

/-- The stochastic trend vector `μ = μ₁ + S_d γ` in `EuclideanSpace ℝ (Fin n)`. -/
def trendVec (d : ℝ) {Ω : Type*} (γ : (n : ℕ) → Fin n → Ω → ℝ)
    (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (mu1Term n d (fun j ↦ β n j ω) + fracOp d (fun t ↦ γ n t ω))

lemma trendVec_def (d : ℝ) {Ω : Type*} (γ : (n : ℕ) → Fin n → Ω → ℝ)
    (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    trendVec d γ β n ω =
      WithLp.toLp 2 (mu1Term n d (fun j ↦ β n j ω) + fracOp d (fun t ↦ γ n t ω)) := by
  rfl

@[simp]
lemma trendVec_ofLp (d : ℝ) {Ω : Type*} (γ : (n : ℕ) → Fin n → Ω → ℝ)
    (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (trendVec d γ β n ω).ofLp =
      mu1Term n d (fun j ↦ β n j ω) + fracOp d (fun t ↦ γ n t ω) := by
  rfl

/-- The observation vector `Y = μ + ε` in `EuclideanSpace ℝ (Fin n)` (indexing `ε₁, …, εₙ`). -/
def obsVec {Ω : Type*} (ε : ℤ → Ω → ℝ) (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  μ n ω + WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)

lemma obsVec_def {Ω : Type*} (ε : ℤ → Ω → ℝ) (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    (n : ℕ) (ω : Ω) :
    obsVec ε μ n ω = μ n ω + WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω) := by
  rfl

@[simp]
lemma obsVec_ofLp {Ω : Type*} (ε : ℤ → Ω → ℝ) (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    (n : ℕ) (ω : Ω) :
    (obsVec ε μ n ω).ofLp = (μ n ω).ofLp + fun t : Fin n ↦ ε ((t : ℤ) + 1) ω := by
  rfl

/-- The penalized least-squares trend estimator `μ̂ = H_{ν, d} y` in `EuclideanSpace ℝ (Fin n)`. -/
def trendEst (n : ℕ) (ν d : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (hatMatrix n ν d *ᵥ y.ofLp)

lemma trendEst_def (n : ℕ) (ν d : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    trendEst n ν d y = WithLp.toLp 2 (hatMatrix n ν d *ᵥ y.ofLp) := by
  rfl

@[simp]
lemma trendEst_ofLp (n : ℕ) (ν d : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (trendEst n ν d y).ofLp = hatMatrix n ν d *ᵥ y.ofLp := by
  rfl

/-- The conditional expectation `μ̄ = E[μ̂ | μ]` of the trend estimator given `μ`. -/
def condMeanEst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  P[fun ω ↦ trendEst n ν d (y n ω) | MeasurableSpace.comap (μ n) inferInstance]

lemma condMeanEst_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) :
    condMeanEst P μ y n ν d =
      P[fun ω ↦ trendEst n ν d (y n ω) | MeasurableSpace.comap (μ n) inferInstance] := by
  rfl

/-- Normalized mean squared error `E‖μ̂ - μ‖₂² / n`. -/
def mseAvg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) : ℝ :=
  (∫ ω, ‖trendEst n ν d (y n ω) - μ n ω‖ ^ 2 ∂P) / (n : ℝ)

lemma mseAvg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) :
    mseAvg P μ y n ν d = (∫ ω, ‖trendEst n ν d (y n ω) - μ n ω‖ ^ 2 ∂P) / (n : ℝ) := by
  rfl

/-- Normalized squared bias `B = E‖μ̄ - μ‖₂² / n`. -/
def biasSqAvg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) : ℝ :=
  (∫ ω, ‖condMeanEst P μ y n ν d ω - μ n ω‖ ^ 2 ∂P) / (n : ℝ)

lemma biasSqAvg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) :
    biasSqAvg P μ y n ν d =
      (∫ ω, ‖condMeanEst P μ y n ν d ω - μ n ω‖ ^ 2 ∂P) / (n : ℝ) := by
  rfl

/-- Normalized variance `V = E‖μ̂ - μ̄‖₂² / n`. -/
def varAvg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) : ℝ :=
  (∫ ω, ‖trendEst n ν d (y n ω) - condMeanEst P μ y n ν d ω‖ ^ 2 ∂P) / (n : ℝ)

lemma varAvg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (n : ℕ) (ν d : ℝ) :
    varAvg P μ y n ν d =
      (∫ ω, ‖trendEst n ν d (y n ω) - condMeanEst P μ y n ν d ω‖ ^ 2 ∂P) / (n : ℝ) := by
  rfl

/-- Signal-to-noise ratio `SNR = E‖μ‖₂² / E‖ε‖₂²`. -/
def snr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (ε : ℤ → Ω → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, ‖μ n ω‖ ^ 2 ∂P) /
    (∫ ω, ‖WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)‖ ^ 2 ∂P)

lemma snr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (ε : ℤ → Ω → ℝ) (n : ℕ) :
    snr P μ ε n =
      (∫ ω, ‖μ n ω‖ ^ 2 ∂P) /
        (∫ ω, ‖WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)‖ ^ 2 ∂P) := by
  rfl

/-! ### 4. Hankel, Discrete Sine Matrices, and Parameter Selection Criteria -/

/-- The `n × n` Hankel matrix `H_n(g)` with `(j, k)` entry `b_{j+k+2}` (0-indexed). -/
def hankelSymbolMatrix (n : ℕ) (g : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re

lemma hankelSymbolMatrix_def (n : ℕ) (g : ℝ → ℝ) :
    hankelSymbolMatrix n g =
      Matrix.of fun j k ↦
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re := by
  rfl

@[simp]
lemma hankelSymbolMatrix_apply (n : ℕ) (g : ℝ → ℝ) (j k : Fin n) :
    hankelSymbolMatrix n g j k =
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re := by
  rfl

/-- The discrete sine quadrature matrix `R_n(g)` with `(j, k)` entry
`(2 / (n + 1)) ∑_t g(x_t) sin((j + 1) x_t) sin((k + 1) x_t)`. -/
def sineQuadMatrix (n : ℕ) (g : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    (2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
      g (gridPoint n t) * Real.sin ((j.1 + 1 : ℝ) * gridPoint n t) *
        Real.sin ((k.1 + 1 : ℝ) * gridPoint n t)

lemma sineQuadMatrix_def (n : ℕ) (g : ℝ → ℝ) :
    sineQuadMatrix n g =
      Matrix.of fun j k ↦
        (2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
          g (gridPoint n t) * Real.sin ((j.1 + 1 : ℝ) * gridPoint n t) *
            Real.sin ((k.1 + 1 : ℝ) * gridPoint n t) := by
  rfl

@[simp]
lemma sineQuadMatrix_apply (n : ℕ) (g : ℝ → ℝ) (j k : Fin n) :
    sineQuadMatrix n g j k =
      (2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
        g (gridPoint n t) * Real.sin ((j.1 + 1 : ℝ) * gridPoint n t) *
          Real.sin ((k.1 + 1 : ℝ) * gridPoint n t) := by
  rfl

/-- The full-spectrum Mallows selection criterion `φ_n(ν, d)`. -/
def mallowsCriterion {n : ℕ} (fHat : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν d : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ‖y - trendEst n ν d y‖ ^ 2 +
    (2 / (n : ℝ)) * ∑ j : Fin n, fHat (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d)

lemma mallowsCriterion_def {n : ℕ} (fHat : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν d : ℝ) :
    mallowsCriterion fHat y ν d =
      (1 / (n : ℝ)) * ‖y - trendEst n ν d y‖ ^ 2 +
        (2 / (n : ℝ)) *
          ∑ j : Fin n, fHat (gridPoint n j) / (1 + ν * symbolS (gridPoint n j) ^ d) := by
  rfl

/-- The zero-frequency Mallows criterion approximation `φ_n^{(0)}(ν, d)`. -/
def mallowsZeroFreqCriterion {n : ℕ} (fHat0 : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν d : ℝ) :
    ℝ :=
  (1 / (n : ℝ)) * ‖y - trendEst n ν d y‖ ^ 2 +
    (2 * fHat0 / (n : ℝ)) * ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹

lemma mallowsZeroFreqCriterion_def {n : ℕ} (fHat0 : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ν d : ℝ) :
    mallowsZeroFreqCriterion fHat0 y ν d =
      (1 / (n : ℝ)) * ‖y - trendEst n ν d y‖ ^ 2 +
        (2 * fHat0 / (n : ℝ)) * ∑ j : Fin n, (1 + ν * symbolS (gridPoint n j) ^ d)⁻¹ := by
  rfl

/-- The local-linear regression window `I_t = {j : Fin n | max 0 (t - k) ≤ j ≤ min (n-1) (t + k)}`
with half-width `k = ⌈n^{1/2}⌉₊`. -/
def localLinearWindow (n : ℕ) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    t.1 ≤ j.1 + Nat.ceil (Real.sqrt n) ∧ j.1 ≤ t.1 + Nat.ceil (Real.sqrt n)

lemma localLinearWindow_def (n : ℕ) (t : Fin n) :
    localLinearWindow n t =
      Finset.univ.filter fun j : Fin n ↦
        t.1 ≤ j.1 + Nat.ceil (Real.sqrt n) ∧ j.1 ≤ t.1 + Nat.ceil (Real.sqrt n) := by
  rfl

@[simp]
lemma mem_localLinearWindow_iff {n : ℕ} {t j : Fin n} :
    j ∈ localLinearWindow n t ↔
      t.1 ≤ j.1 + Nat.ceil (Real.sqrt n) ∧ j.1 ≤ t.1 + Nat.ceil (Real.sqrt n) := by
  simp [localLinearWindow_def]

/-- The local linear regression objective at index `t` over window `I_t`. -/
def localLinearObj {n : ℕ} (y : Fin n → ℝ) (t : Fin n) (a b : ℝ) : ℝ :=
  ∑ j ∈ localLinearWindow n t, (y j - a - b * ((j.1 : ℝ) - (t.1 : ℝ))) ^ 2

lemma localLinearObj_def {n : ℕ} (y : Fin n → ℝ) (t : Fin n) (a b : ℝ) :
    localLinearObj y t a b =
      ∑ j ∈ localLinearWindow n t, (y j - a - b * ((j.1 : ℝ) - (t.1 : ℝ))) ^ 2 := by
  rfl

end Papers.arxiv_2609_06727

end

end
