module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe S. Abril-Bermúdez, David N. Fisher,
   Jean-Baptiste Gramain, Francisco J. Pérez-Reche, "Environment-Driven Emergence of
   Higher-Order Collective Behavior", arXiv:2602.15256 (v1), https://arxiv.org/abs/2602.15256v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Environment-Driven Higher-Order Collective Behavior

This module defines the stochastic dynamical model, diffusion and covariance matrices,
information-theoretic O-information functionals, and correlation-space boundary polynomials
studied in Felipe S. Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain, and
Francisco J. Pérez-Reche, *Environment-Driven Emergence of Higher-Order Collective Behavior*
(`arXiv:2602.15256v1`, `main.tex` and companion Supplemental Material Appendices A–C).

## Main declarations

* `Papers.arxiv_2602_15256.elemSymm3₁`, `elemSymm3₂`, `elemSymm3₃`, `detInteraction`:
  elementary symmetric polynomials and deterministic interaction mechanism `m(z)` (`main.tex`
  Eq. (4)).
* `Papers.arxiv_2602_15256.driftVec`, `noiseMatrix`, `diffusionMatrix`: matrix SDE drift,
  noise matrix `F(t)`, and diffusion matrix `D(t) = F(t) F(t)ᵀ` (`SM` Eqs. (B1)–(B3)).
* `Papers.arxiv_2602_15256.gaussianMean`, `gaussianCov`, `normCovIntegral`, `corrCoeff`,
  `corrMatrix`, `cumulantGenFn`, `expPowerCoupling`: non-interacting Fokker–Planck mean vector,
  covariance matrix, normalized integrals, pairwise correlations, cumulant-generating function,
  and exponential-power environmental coupling profile (`main.tex` Eqs. (5)–(6), `SM` Eqs.
  (B6)–(B11)).
* `Papers.arxiv_2602_15256.shannonEntropyBits`, `totalCorrelation`, `dualTotalCorrelation`,
  `oInformation`, `gaussianOInfoCov`, `gaussianOInfoCorr`: `N`-variable and 3-variable Gaussian
  O-information (`main.tex` Eq. (6), `SM` Eqs. (A1)–(A6)).
* `Papers.arxiv_2602_15256.corrPosDefFunctional`, `zeroOInfoFunctional`: correlation-space
  positive-definiteness and zero-O-information functionals `g*` and `g` (`main.tex` Eq. (7),
  `SM` Eq. (A7)).

## Source correspondence

* `main.tex` Eqs. (1)–(4) (`Eq. Toy Model 1`–`Eq. Toy Model 4`): `elemSymm3₁`, `elemSymm3₂`,
  `elemSymm3₃`, `detInteraction`, `driftVec`, `noiseMatrix`.
* `main.tex` Eqs. (5)–(7) (`Eq. Fokker-Planck 2 MT`, `Eq. Gaussian O-info 5 MT`,
  `Eq. Fokker-Planck 1`): `gaussianMean`, `gaussianCov`, `gaussianOInfoCorr`,
  `zeroOInfoFunctional`, `corrPosDefFunctional`.
* `SM` Appendices A–B Eqs. (A1)–(A8), (B1)–(B11): `oInformation`, `gaussianOInfoCov`,
  `corrMatrix`, `driftVec`, `noiseMatrix`, `diffusionMatrix`, `cumulantGenFn`, `normCovIntegral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15256

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal

/-! ### Elementary Symmetric Polynomials and Deterministic Interactions -/

/-- First elementary symmetric polynomial `e₁(z) = z₁ + z₂ + z₃` in three real variables
(`main.tex` Eq. (4)). -/
def elemSymm3₁ (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  z 0 + z 1 + z 2

theorem elemSymm3₁_def (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₁ z = z 0 + z 1 + z 2 := by
  unfold elemSymm3₁; rfl

@[simp]
theorem elemSymm3₁_apply (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₁ z = z 0 + z 1 + z 2 := by
  unfold elemSymm3₁; rfl

/-- Second elementary symmetric polynomial `e₂(z) = z₁ z₂ + z₁ z₃ + z₂ z₃` in three real
variables (`main.tex` Eq. (4)). -/
def elemSymm3₂ (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  z 0 * z 1 + z 0 * z 2 + z 1 * z 2

theorem elemSymm3₂_def (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₂ z = z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
  unfold elemSymm3₂; rfl

@[simp]
theorem elemSymm3₂_apply (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₂ z = z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
  unfold elemSymm3₂; rfl

/-- Third elementary symmetric polynomial `e₃(z) = z₁ z₂ z₃` in three real variables
(`main.tex` Eq. (4)). -/
def elemSymm3₃ (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  z 0 * z 1 * z 2

theorem elemSymm3₃_def (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₃ z = z 0 * z 1 * z 2 := by
  unfold elemSymm3₃; rfl

@[simp]
theorem elemSymm3₃_apply (z : EuclideanSpace ℝ (Fin 3)) :
    elemSymm3₃ z = z 0 * z 1 * z 2 := by
  unfold elemSymm3₃; rfl

/-- Evaluation of `MvPolynomial.esymm (Fin 3) ℝ 1` agrees with `elemSymm3₁`. -/
theorem mvPolynomial_esymm_one_eval (z : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (fun i : Fin 3 ↦ z i) (MvPolynomial.esymm (Fin 3) ℝ 1) = elemSymm3₁ z := by
  rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_three]
  simp [add_assoc]

/-- Evaluation of `MvPolynomial.esymm (Fin 3) ℝ 2` agrees with `elemSymm3₂`. -/
theorem mvPolynomial_esymm_two_eval (z : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (fun i : Fin 3 ↦ z i) (MvPolynomial.esymm (Fin 3) ℝ 2) = elemSymm3₂ z := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  rw [MvPolynomial.esymm, h2, map_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Finset.prod_insert]
  ring

/-- Evaluation of `MvPolynomial.esymm (Fin 3) ℝ 3` agrees with `elemSymm3₃`. -/
theorem mvPolynomial_esymm_three_eval (z : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (fun i : Fin 3 ↦ z i) (MvPolynomial.esymm (Fin 3) ℝ 3) = elemSymm3₃ z := by
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by
    decide
  rw [MvPolynomial.esymm, h3]
  simp [Finset.prod_insert, mul_assoc]

/-- Deterministic interaction mechanism `m(z) = m₁ e₁(z) + m₂ e₂(z) + m₃ e₃(z)` acting on the
first degree of freedom (`main.tex` Eq. (4)). -/
def detInteraction (m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  m 0 * elemSymm3₁ z + m 1 * elemSymm3₂ z + m 2 * elemSymm3₃ z

theorem detInteraction_def (m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    detInteraction m z = m 0 * elemSymm3₁ z + m 1 * elemSymm3₂ z + m 2 * elemSymm3₃ z := by
  unfold detInteraction; rfl

@[simp]
theorem detInteraction_apply (m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    detInteraction m z = m 0 * elemSymm3₁ z + m 1 * elemSymm3₂ z + m 2 * elemSymm3₃ z := by
  unfold detInteraction; rfl

/-- Non-interacting regime `m(z) = 0` (`SM` Appendix B, p. 4). -/
def IsNonInteracting (m : Fin 3 → ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin 3), detInteraction m z = 0

theorem isNonInteracting_def (m : Fin 3 → ℝ) :
    IsNonInteracting m = ∀ z : EuclideanSpace ℝ (Fin 3), detInteraction m z = 0 := by
  unfold IsNonInteracting; rfl

@[simp]
theorem isNonInteracting_iff {m : Fin 3 → ℝ} :
    IsNonInteracting m ↔ ∀ z : EuclideanSpace ℝ (Fin 3), detInteraction m z = 0 := by
  unfold IsNonInteracting; exact Iff.rfl

/-- Direct interaction regime `mₖ > 0` for all `k ∈ {0, 1, 2}` (`SM` Appendix B, p. 4). -/
def IsDirectInteraction (m : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 3, 0 < m k

theorem isDirectInteraction_def (m : Fin 3 → ℝ) :
    IsDirectInteraction m = ∀ k : Fin 3, 0 < m k := by
  unfold IsDirectInteraction; rfl

@[simp]
theorem isDirectInteraction_iff {m : Fin 3 → ℝ} :
    IsDirectInteraction m ↔ ∀ k : Fin 3, 0 < m k := by
  unfold IsDirectInteraction; exact Iff.rfl

/-- Mean-reversed interaction regime `mₖ < 0` for all `k ∈ {0, 1, 2}` (`SM` Appendix B, p. 4). -/
def IsMeanReversedInteraction (m : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 3, m k < 0

theorem isMeanReversedInteraction_def (m : Fin 3 → ℝ) :
    IsMeanReversedInteraction m = ∀ k : Fin 3, m k < 0 := by
  unfold IsMeanReversedInteraction; rfl

@[simp]
theorem isMeanReversedInteraction_iff {m : Fin 3 → ℝ} :
    IsMeanReversedInteraction m ↔ ∀ k : Fin 3, m k < 0 := by
  unfold IsMeanReversedInteraction; exact Iff.rfl

/-! ### Stochastic Differential Equation, Drift, Noise, and Diffusion Matrices -/

/-- Matrix-form drift vector `M(z) = (μ₁ + m(z), μ₂, μ₃)ᵀ` (`SM` Eq. (B2)). -/
def driftVec (μ m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ 0 + detInteraction m z, μ 1, μ 2]

theorem driftVec_def (μ m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    driftVec μ m z = WithLp.toLp 2 ![μ 0 + detInteraction m z, μ 1, μ 2] := by
  unfold driftVec; rfl

@[simp]
theorem driftVec_apply_zero (μ m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    driftVec μ m z 0 = μ 0 + detInteraction m z := by
  unfold driftVec; rfl

@[simp]
theorem driftVec_apply_one (μ m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    driftVec μ m z 1 = μ 1 := by
  unfold driftVec; rfl

@[simp]
theorem driftVec_apply_two (μ m : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    driftVec μ m z 2 = μ 2 := by
  unfold driftVec; rfl

/-- `3 × 4` noise coupling matrix `F(t)` combining the shared global environment column `f(t)`
and diagonal local noise strengths `θ` (`SM` Eq. (B2)). -/
def noiseMatrix (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (k : Fin 3) (j : Fin 4) ↦
    match j with
    | 0 => f k t
    | 1 => if k = 0 then θ 0 else 0
    | 2 => if k = 1 then θ 1 else 0
    | 3 => if k = 2 then θ 2 else 0

theorem noiseMatrix_def (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) :
    noiseMatrix θ f t = Matrix.of fun (k : Fin 3) (j : Fin 4) ↦
      match j with
      | 0 => f k t
      | 1 => if k = 0 then θ 0 else 0
      | 2 => if k = 1 then θ 1 else 0
      | 3 => if k = 2 then θ 2 else 0 := by
  unfold noiseMatrix; rfl

@[simp]
theorem noiseMatrix_apply_zero (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) (k : Fin 3) :
    noiseMatrix θ f t k 0 = f k t := by
  unfold noiseMatrix; rfl

@[simp]
theorem noiseMatrix_apply_succ (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) (k l : Fin 3) :
    noiseMatrix θ f t k l.succ = if k = l then θ l else 0 := by
  unfold noiseMatrix
  fin_cases l <;> rfl

/-- Diffusion matrix `D(t) = F(t) F(t)ᵀ` of the 3-variable Langevin system (`SM` Eq. (B3)). -/
def diffusionMatrix (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  noiseMatrix θ f t * (noiseMatrix θ f t)ᵀ

theorem diffusionMatrix_def (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) :
    diffusionMatrix θ f t = noiseMatrix θ f t * (noiseMatrix θ f t)ᵀ := by
  unfold diffusionMatrix; rfl

/-! ### Gaussian Moments, Covariance, Normalized Integrals, and Correlations -/

/-- Mean vector `M(t)` with components `z₀ₖ + μₖ (t - t₀)` (`main.tex` Eq. (5), `SM` Eq. (B8)). -/
def gaussianMean (z₀ μ : Fin 3 → ℝ) (t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦ z₀ k + μ k * (t - t₀)

theorem gaussianMean_def (z₀ μ : Fin 3 → ℝ) (t₀ t : ℝ) :
    gaussianMean z₀ μ t₀ t = WithLp.toLp 2 fun k : Fin 3 ↦ z₀ k + μ k * (t - t₀) := by
  unfold gaussianMean; rfl

@[simp]
theorem gaussianMean_apply (z₀ μ : Fin 3 → ℝ) (t₀ t : ℝ) (k : Fin 3) :
    gaussianMean z₀ μ t₀ t k = z₀ k + μ k * (t - t₀) := by
  unfold gaussianMean; rfl

/-- Time-dependent covariance matrix
`C_{kl}(t) = δ_{kl} θ_k θ_l (t - t₀) + ∫_{t₀}^t f_k(τ) f_l(τ) dτ` (`main.tex` Eq. (5),
`SM` Eq. (B9)). -/
noncomputable def gaussianCov (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l : Fin 3 ↦
    (if k = l then θ k * θ l * (t - t₀) else 0) + ∫ τ in t₀..t, f k τ * f l τ

theorem gaussianCov_def (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) :
    gaussianCov θ f t₀ t = Matrix.of fun k l : Fin 3 ↦
      (if k = l then θ k * θ l * (t - t₀) else 0) + ∫ τ in t₀..t, f k τ * f l τ := by
  unfold gaussianCov; rfl

@[simp]
theorem gaussianCov_apply (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) (k l : Fin 3) :
    gaussianCov θ f t₀ t k l =
      (if k = l then θ k * θ l * (t - t₀) else 0) + ∫ τ in t₀..t, f k τ * f l τ := by
  unfold gaussianCov; rfl

/-- Dimensionless normalized integral `h_{kl}(t) = δ_{kl} + (θ_k θ_l (t - t₀))⁻¹ ∫_{t₀}^t f_k f_l`
(`SM` Eq. (B10)). -/
noncomputable def normCovIntegral (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) (k l : Fin 3) :
    ℝ :=
  (if k = l then 1 else 0) +
    (∫ τ in t₀..t, f k τ * f l τ) / (θ k * θ l * (t - t₀))

theorem normCovIntegral_def (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (k l : Fin 3) :
    normCovIntegral θ f t₀ t k l =
      (if k = l then 1 else 0) +
        (∫ τ in t₀..t, f k τ * f l τ) / (θ k * θ l * (t - t₀)) := by
  unfold normCovIntegral; rfl

/-- Pairwise Pearson correlation coefficient `ρ_{kl}(t) = C_{kl}(t) / √(C_{kk}(t) C_{ll}(t))`
(`main.tex` Eq. (6), `SM` Eq. (B11)). -/
noncomputable def corrCoeff (C : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) : ℝ :=
  C k l / Real.sqrt (C k k * C l l)

theorem corrCoeff_def (C : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    corrCoeff C k l = C k l / Real.sqrt (C k k * C l l) := by
  unfold corrCoeff; rfl

@[simp]
theorem corrCoeff_apply (C : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    corrCoeff C k l = C k l / Real.sqrt (C k k * C l l) := by
  unfold corrCoeff; rfl

/-- `3 × 3` symmetric unit-diagonal correlation matrix parameterized by `(ρ₁₂, ρ₁₃, ρ₂₃)`
(`SM` Eq. (A8)). -/
def corrMatrix (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, ρ₁₂, ρ₁₃], ![ρ₁₂, 1, ρ₂₃], ![ρ₁₃, ρ₂₃, 1]]

theorem corrMatrix_def (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrMatrix ρ₁₂ ρ₁₃ ρ₂₃ = Matrix.of ![![1, ρ₁₂, ρ₁₃], ![ρ₁₂, 1, ρ₂₃], ![ρ₁₃, ρ₂₃, 1]] := by
  unfold corrMatrix; rfl

@[simp]
theorem corrMatrix_apply (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) (i j : Fin 3) :
    corrMatrix ρ₁₂ ρ₁₃ ρ₂₃ i j = ![![1, ρ₁₂, ρ₁₃], ![ρ₁₂, 1, ρ₂₃], ![ρ₁₃, ρ₂₃, 1]] i j := by
  unfold corrMatrix; rfl

/-- Cumulant-generating function `K(p, t) = -i (pᵀ μ)(t - t₀) - ½ ∫_{t₀}^t pᵀ D(τ) p dτ`
of the non-interacting Fokker–Planck equation in Fourier space (`SM` Eq. (B6)). -/
noncomputable def cumulantGenFn (μ θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (p : Fin 3 → ℝ) : ℂ :=
  -(Complex.I * ((∑ k : Fin 3, p k * μ k) * (t - t₀) : ℝ)) -
    ((1 / 2 : ℝ) *
      ∫ τ in t₀..t, ∑ k : Fin 3, ∑ l : Fin 3, p k * diffusionMatrix θ f τ k l * p l : ℝ)

theorem cumulantGenFn_def (μ θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) (p : Fin 3 → ℝ) :
    cumulantGenFn μ θ f t₀ t p =
      -(Complex.I * ((∑ k : Fin 3, p k * μ k) * (t - t₀) : ℝ)) -
        ((1 / 2 : ℝ) *
          ∫ τ in t₀..t,
            ∑ k : Fin 3, ∑ l : Fin 3, p k * diffusionMatrix θ f τ k l * p l : ℝ) := by
  unfold cumulantGenFn; rfl

/-- Time-dependent exponential-power coupling profile `f_k(t) = φ_k t^{α_k} exp(-β_k t)`
(`main.tex` p. 4). -/
noncomputable def expPowerCoupling (φ α β t : ℝ) : ℝ :=
  φ * (t ^ α) * Real.exp (-β * t)

theorem expPowerCoupling_def (φ α β t : ℝ) :
    expPowerCoupling φ α β t = φ * (t ^ α) * Real.exp (-β * t) := by
  unfold expPowerCoupling; rfl

@[simp]
theorem expPowerCoupling_apply (φ α β t : ℝ) :
    expPowerCoupling φ α β t = φ * (t ^ α) * Real.exp (-β * t) := by
  unfold expPowerCoupling; rfl

/-! ### Shannon Differential Entropy (in Bits) and O-Information -/

/-- Differential Shannon entropy measured in bits (`log₂`), obtained by dividing
`InformationTheory.shannonDiffEntropy` (in nats) by `Real.log 2` (`SM` Eq. (A3)). -/
noncomputable def shannonEntropyBits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) : ℝ :=
  InformationTheory.shannonDiffEntropy f / Real.log 2

theorem shannonEntropyBits_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) :
    shannonEntropyBits f = InformationTheory.shannonDiffEntropy f / Real.log 2 := by
  unfold shannonEntropyBits; rfl

/-- Total correlation `TC(z) = ∑_{k=1}^N H(z_k) - H(z)` (`SM` Eq. (A1)). -/
def totalCorrelation {N : ℕ} (hJoint : ℝ) (hMarg : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, hMarg k) - hJoint

theorem totalCorrelation_def {N : ℕ} (hJoint : ℝ) (hMarg : Fin N → ℝ) :
    totalCorrelation hJoint hMarg = (∑ k : Fin N, hMarg k) - hJoint := by
  unfold totalCorrelation; rfl

/-- Dual total correlation `DTC(z) = ∑_{k=1}^N H(z_{-k}) - (N - 1) H(z)` (`SM` Eq. (A1)). -/
def dualTotalCorrelation {N : ℕ} (hJoint : ℝ) (hLeaveOneOut : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, hLeaveOneOut k) - ((N : ℝ) - 1) * hJoint

theorem dualTotalCorrelation_def {N : ℕ} (hJoint : ℝ) (hLeaveOneOut : Fin N → ℝ) :
    dualTotalCorrelation hJoint hLeaveOneOut =
      (∑ k : Fin N, hLeaveOneOut k) - ((N : ℝ) - 1) * hJoint := by
  unfold dualTotalCorrelation; rfl

/-- O-information `Ω(z) = (N - 2) H(z) + ∑_{k=1}^N (H(z_k) - H(z_{-k}))` (`SM` Eq. (A1)). -/
def oInformation {N : ℕ} (hJoint : ℝ) (hMarg hLeaveOneOut : Fin N → ℝ) : ℝ :=
  ((N : ℝ) - 2) * hJoint + ∑ k : Fin N, (hMarg k - hLeaveOneOut k)

theorem oInformation_def {N : ℕ} (hJoint : ℝ) (hMarg hLeaveOneOut : Fin N → ℝ) :
    oInformation hJoint hMarg hLeaveOneOut =
      ((N : ℝ) - 2) * hJoint + ∑ k : Fin N, (hMarg k - hLeaveOneOut k) := by
  unfold oInformation; rfl

/-- Closed-form O-information of a 3-variable Gaussian distribution in terms of its covariance
matrix `C` (`SM` Eq. (A4)). -/
noncomputable def gaussianOInfoCov (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    ((C.det * C 0 0 * C 1 1 * C 2 2) /
      ((C 0 0 * C 1 1 - C 0 1 ^ 2) * (C 0 0 * C 2 2 - C 0 2 ^ 2) *
        (C 1 1 * C 2 2 - C 1 2 ^ 2)))

theorem gaussianOInfoCov_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    gaussianOInfoCov C =
      (1 / 2 : ℝ) * Real.logb 2
        ((C.det * C 0 0 * C 1 1 * C 2 2) /
          ((C 0 0 * C 1 1 - C 0 1 ^ 2) * (C 0 0 * C 2 2 - C 0 2 ^ 2) *
            (C 1 1 * C 2 2 - C 1 2 ^ 2))) := by
  unfold gaussianOInfoCov; rfl

/-- Closed-form O-information of a 3-variable Gaussian distribution in terms of its pairwise
correlation coefficients `(ρ₁₂, ρ₁₃, ρ₂₃)` (`main.tex` Eq. (6), `SM` Eq. (A6)). -/
noncomputable def gaussianOInfoCorr (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    ((1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2) /
      ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2)))

theorem gaussianOInfoCorr_def (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    gaussianOInfoCorr ρ₁₂ ρ₁₃ ρ₂₃ =
      (1 / 2 : ℝ) * Real.logb 2
        ((1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2) /
          ((1 - ρ₁₂ ^ 2) * (1 - ρ₁₃ ^ 2) * (1 - ρ₂₃ ^ 2))) := by
  unfold gaussianOInfoCorr; rfl

/-! ### Correlation-Space Boundary Functionals `g*` and `g` -/

/-- Positive-definiteness domain functional
`g*(ρ₁₂, ρ₁₃, ρ₂₃) = 1 + 2 ρ₁₂ ρ₁₃ ρ₂₃ - ρ₁₂² - ρ₁₃² - ρ₂₃²` on correlation space
(`main.tex` p. 3, `SM` Eq. (A7)). -/
def corrPosDefFunctional (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : ℝ :=
  1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2

theorem corrPosDefFunctional_def (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ =
      1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2 := by
  unfold corrPosDefFunctional; rfl

@[simp]
theorem corrPosDefFunctional_apply (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    corrPosDefFunctional ρ₁₂ ρ₁₃ ρ₂₃ =
      1 + 2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 - ρ₁₃ ^ 2 - ρ₂₃ ^ 2 := by
  unfold corrPosDefFunctional; rfl

/-- Zero-O-information manifold functional
`g[ρ₁₂, ρ₁₃, ρ₂₃] = 2 ρ₁₂ ρ₁₃ ρ₂₃ - ρ₁₂² ρ₁₃² - ρ₁₂² ρ₂₃² - ρ₁₃² ρ₂₃² + ρ₁₂² ρ₁₃² ρ₂₃²`
separating redundant (`g > 0`) and synergistic (`g < 0`) regions (`main.tex` Eq. (7),
`SM` Eq. (A7)). -/
def zeroOInfoFunctional (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) : ℝ :=
  2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 * ρ₁₃ ^ 2 - ρ₁₂ ^ 2 * ρ₂₃ ^ 2 -
    ρ₁₃ ^ 2 * ρ₂₃ ^ 2 + ρ₁₂ ^ 2 * ρ₁₃ ^ 2 * ρ₂₃ ^ 2

theorem zeroOInfoFunctional_def (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ =
      2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 * ρ₁₃ ^ 2 - ρ₁₂ ^ 2 * ρ₂₃ ^ 2 -
        ρ₁₃ ^ 2 * ρ₂₃ ^ 2 + ρ₁₂ ^ 2 * ρ₁₃ ^ 2 * ρ₂₃ ^ 2 := by
  unfold zeroOInfoFunctional; rfl

@[simp]
theorem zeroOInfoFunctional_apply (ρ₁₂ ρ₁₃ ρ₂₃ : ℝ) :
    zeroOInfoFunctional ρ₁₂ ρ₁₃ ρ₂₃ =
      2 * ρ₁₂ * ρ₁₃ * ρ₂₃ - ρ₁₂ ^ 2 * ρ₁₃ ^ 2 - ρ₁₂ ^ 2 * ρ₂₃ ^ 2 -
        ρ₁₃ ^ 2 * ρ₂₃ ^ 2 + ρ₁₂ ^ 2 * ρ₁₃ ^ 2 * ρ₂₃ ^ 2 := by
  unfold zeroOInfoFunctional; rfl

end Papers.arxiv_2602_15256
