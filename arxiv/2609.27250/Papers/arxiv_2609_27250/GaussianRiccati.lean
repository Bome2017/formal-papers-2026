module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Behjoo, "The Risk-Sensitive
   Schrödinger Bridge: Is Not a KL Projection", arXiv:2609.27250 (v1),
   https://arxiv.org/abs/2609.27250v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27250.Defs
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Gaussian Riccati Reduction and Point-Mass Value

This module formalizes Section V (`\label{sec:gaussian}`, `\eqref{eq:riccati-A}`,
`\eqref{eq:riccati-D}`, `\eqref{eq:riccati-Lambda}`, `\eqref{eq:cov-ode}`, `\eqref{eq:scalar}`,
`\eqref{eq:shoot}`), Remark 2, the factor-language terminal precision
defect (`letter.tex:693-702`), and Section IV-B Lemma 2 (`\label{lem:value-pm}`,
`\eqref{eq:value-pm}`, `\eqref{eq:shoot-pm}`) of Hamidreza Behjoo, *The Risk-Sensitive
Schrödinger Bridge Is Not a KL Projection* (`arXiv:2609.27250v1`).
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2609_27250

/-! ### Section V: Matrix Riccati reduction (`\eqref{eq:riccati-A}`–`\eqref{eq:cov-ode}`) -/

section MatrixRiccati

/-- Backward Riccati matrix right-hand side $\kappa A^2 - \alpha k I$
(`letter.tex:635-636`, `\eqref{eq:riccati-A}`). -/
def backwardRiccatiMatrixRHS {n : Type*} [Fintype n] [DecidableEq n]
    (κ α k : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  κ • (A * A) - (α * k) • (1 : Matrix n n ℝ)

/-- Definitional equality for `backwardRiccatiMatrixRHS`. -/
lemma backwardRiccatiMatrixRHS_def {n : Type*} [Fintype n] [DecidableEq n]
    (κ α k : ℝ) (A : Matrix n n ℝ) :
    backwardRiccatiMatrixRHS κ α k A = κ • (A * A) - (α * k) • (1 : Matrix n n ℝ) := by rfl

/-- Pointwise evaluation of `backwardRiccatiMatrixRHS`. -/
@[simp]
lemma backwardRiccatiMatrixRHS_apply {n : Type*} [Fintype n] [DecidableEq n]
    (κ α k : ℝ) (A : Matrix n n ℝ) :
    backwardRiccatiMatrixRHS κ α k A = κ • (A * A) - (α * k) • (1 : Matrix n n ℝ) := by rfl

/-- Backward Riccati vector right-hand side $\kappa A b$
(`letter.tex:636-637`, `\eqref{eq:riccati-A}`). -/
def backwardRiccatiVectorRHS {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) : n → ℝ :=
  κ • A.mulVec b

/-- Definitional equality for `backwardRiccatiVectorRHS`. -/
lemma backwardRiccatiVectorRHS_def {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) :
    backwardRiccatiVectorRHS κ A b = κ • A.mulVec b := by rfl

/-- Pointwise evaluation of `backwardRiccatiVectorRHS`. -/
@[simp]
lemma backwardRiccatiVectorRHS_apply {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) :
    backwardRiccatiVectorRHS κ A b = κ • A.mulVec b := by rfl

/-- Backward Riccati scalar right-hand side $\frac{\kappa}{2}(\mathrm{tr} A - \|b\|^2)$
(`letter.tex:639`). -/
noncomputable def backwardRiccatiScalarRHS {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) : ℝ :=
  (κ / 2) * (Matrix.trace A - dotProduct b b)

/-- Definitional equality for `backwardRiccatiScalarRHS`. -/
lemma backwardRiccatiScalarRHS_def {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) :
    backwardRiccatiScalarRHS κ A b = (κ / 2) * (Matrix.trace A - dotProduct b b) := by rfl

/-- Pointwise evaluation of `backwardRiccatiScalarRHS`. -/
@[simp]
lemma backwardRiccatiScalarRHS_apply {n : Type*} [Fintype n]
    (κ : ℝ) (A : Matrix n n ℝ) (b : n → ℝ) :
    backwardRiccatiScalarRHS κ A b = (κ / 2) * (Matrix.trace A - dotProduct b b) := by rfl

/-- Forward Riccati matrix right-hand side
$-\kappa D^2 + k I + \frac{\kappa\theta}{(1-\theta)^2}A^2$ under the quadratic effective potential
(`letter.tex:644-646`, `\eqref{eq:riccati-D}`). -/
noncomputable def forwardRiccatiMatrixRHS {n : Type*} [Fintype n] [DecidableEq n]
    (κ θ k : ℝ) (A D : Matrix n n ℝ) : Matrix n n ℝ :=
  (-κ) • (D * D) + k • (1 : Matrix n n ℝ) + (κ * θ / (1 - θ) ^ 2) • (A * A)

/-- Definitional equality for `forwardRiccatiMatrixRHS`. -/
lemma forwardRiccatiMatrixRHS_def {n : Type*} [Fintype n] [DecidableEq n]
    (κ θ k : ℝ) (A D : Matrix n n ℝ) :
    forwardRiccatiMatrixRHS κ θ k A D =
      (-κ) • (D * D) + k • (1 : Matrix n n ℝ) + (κ * θ / (1 - θ) ^ 2) • (A * A) := by rfl

/-- Pointwise evaluation of `forwardRiccatiMatrixRHS`. -/
@[simp]
lemma forwardRiccatiMatrixRHS_apply {n : Type*} [Fintype n] [DecidableEq n]
    (κ θ k : ℝ) (A D : Matrix n n ℝ) :
    forwardRiccatiMatrixRHS κ θ k A D =
      (-κ) • (D * D) + k • (1 : Matrix n n ℝ) + (κ * θ / (1 - θ) ^ 2) • (A * A) := by rfl

/-- Forward Riccati vector right-hand side $-\kappa D E + \frac{\kappa\theta}{(1-\theta)^2} A b$
(`letter.tex:645-646`, `\eqref{eq:riccati-D}`). -/
noncomputable def forwardRiccatiVectorRHS {n : Type*} [Fintype n]
    (κ θ : ℝ) (A D : Matrix n n ℝ) (b E : n → ℝ) : n → ℝ :=
  (-κ) • D.mulVec E + (κ * θ / (1 - θ) ^ 2) • A.mulVec b

/-- Definitional equality for `forwardRiccatiVectorRHS`. -/
lemma forwardRiccatiVectorRHS_def {n : Type*} [Fintype n]
    (κ θ : ℝ) (A D : Matrix n n ℝ) (b E : n → ℝ) :
    forwardRiccatiVectorRHS κ θ A D b E =
      (-κ) • D.mulVec E + (κ * θ / (1 - θ) ^ 2) • A.mulVec b := by rfl

/-- Pointwise evaluation of `forwardRiccatiVectorRHS`. -/
@[simp]
lemma forwardRiccatiVectorRHS_apply {n : Type*} [Fintype n]
    (κ θ : ℝ) (A D : Matrix n n ℝ) (b E : n → ℝ) :
    forwardRiccatiVectorRHS κ θ A D b E =
      (-κ) • D.mulVec E + (κ * θ / (1 - θ) ^ 2) • A.mulVec b := by rfl

/-- Total Gaussian marginal precision matrix $\Sigma(t)^{-1} = D(t) + (1-\theta)^{-1} A(t)$
(`letter.tex:631`). -/
noncomputable def totalPrecisionMatrix {n : Type*}
    (θ : ℝ) (A D : Matrix n n ℝ) : Matrix n n ℝ :=
  D + (1 - θ)⁻¹ • A

/-- Definitional equality for `totalPrecisionMatrix`. -/
lemma totalPrecisionMatrix_def {n : Type*} (θ : ℝ) (A D : Matrix n n ℝ) :
    totalPrecisionMatrix θ A D = D + (1 - θ)⁻¹ • A := by rfl

/-- Pointwise evaluation of `totalPrecisionMatrix`. -/
@[simp]
lemma totalPrecisionMatrix_apply {n : Type*} (θ : ℝ) (A D : Matrix n n ℝ) :
    totalPrecisionMatrix θ A D = D + (1 - θ)⁻¹ • A := by rfl

lemma totalPrecisionMatrix_zero {n : Type*} (A D : Matrix n n ℝ) :
    totalPrecisionMatrix 0 A D = D + A := by simp

/-- **Cancellation of the harmonic potential term $k I$ in the total precision evolution**
(`letter.tex:648-652`, `\eqref{eq:riccati-Lambda}`):
combining `\eqref{eq:riccati-D}` and $(1-\theta)^{-1}` times `\eqref{eq:riccati-A}` eliminates
$k I$ and combines the $A^2$ coefficients
$\frac{\kappa\theta}{(1-\theta)^2} + \frac{\kappa}{1-\theta}$ into $\frac{\kappa}{(1-\theta)^2}$. -/
theorem totalPrecision_riccati_cancellation {n : Type*} [Fintype n] [DecidableEq n]
    {θ : ℝ} (hθ : θ ≠ 1) (κ k : ℝ) (A D : Matrix n n ℝ) :
    forwardRiccatiMatrixRHS κ θ k A D +
        (1 - θ)⁻¹ • backwardRiccatiMatrixRHS κ (1 - θ) k A =
      (-κ) • (D * D) + (κ / (1 - θ) ^ 2) • (A * A) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  ext i j
  simp only [forwardRiccatiMatrixRHS_apply, backwardRiccatiMatrixRHS_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [h1]
  ring

/-- Time derivative of the total precision matrix $\Sigma(t)^{-1} = D(t) + (1-\theta)^{-1} A(t)$
along solutions of the backward and forward Riccati equations
(`letter.tex:648-652`, `\eqref{eq:riccati-Lambda}`). -/
theorem hasDerivAt_totalPrecisionMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {θ : ℝ} (hθ : θ ≠ 1) {κ k t : ℝ} {A D : ℝ → Matrix n n ℝ}
    (hA : HasDerivAt A (backwardRiccatiMatrixRHS κ (1 - θ) k (A t)) t)
    (hD : HasDerivAt D (forwardRiccatiMatrixRHS κ θ k (A t) (D t)) t) :
    HasDerivAt (fun s ↦ totalPrecisionMatrix θ (A s) (D s))
      ((-κ) • (D t * D t) + (κ / (1 - θ) ^ 2) • (A t * A t)) t := by
  rw [← totalPrecision_riccati_cancellation hθ κ k (A t) (D t)]
  exact hD.add (hA.const_smul (1 - θ)⁻¹)

/-- **Algebraic reduction from the precision ODE `\eqref{eq:riccati-Lambda}` to the covariance
ODE `\eqref{eq:cov-ode}`** (`letter.tex:653-660`):
if $\Lambda = D + \alpha^{-1} A$ is the precision matrix inverse to $\Sigma$ ($\Sigma \Lambda = I$
and $\Lambda \Sigma = I$), then
$-\Sigma \bigl(-\kappa D^2 + \frac{\kappa}{\alpha^2} A^2\bigr) \Sigma =
\kappa I - \frac{\kappa}{\alpha}(A \Sigma + \Sigma A)$. -/
theorem covariance_riccati_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {κ α : ℝ} (hα : α ≠ 0) (A D Sig : Matrix n n ℝ)
    (hSigΛ : Sig * (D + α⁻¹ • A) = 1) (hΛSig : (D + α⁻¹ • A) * Sig = 1) :
    -(Sig * ((-κ) • (D * D) + (κ / α ^ 2) • (A * A)) * Sig) =
      κ • (1 : Matrix n n ℝ) - (κ / α) • (A * Sig + Sig * A) := by
  set Λ : Matrix n n ℝ := D + α⁻¹ • A
  have hD : D = Λ - α⁻¹ • A := eq_sub_of_add_eq rfl
  have hquad : (-κ) • (D * D) + (κ / α ^ 2) • (A * A) =
      (-κ) • (Λ * Λ) + (κ / α) • (Λ * A + A * Λ) := by
    rw [hD]; ext i j
    simp only [sub_mul, mul_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    field_simp [hα]; ring
  have h1 : Sig * (Λ * Λ) * Sig = 1 := by
    calc Sig * (Λ * Λ) * Sig = (Sig * Λ) * (Λ * Sig) := by noncomm_ring
      _ = 1 * 1 := by rw [hSigΛ, hΛSig]
      _ = 1 := Matrix.mul_one 1
  have h2 : Sig * (Λ * A + A * Λ) * Sig = A * Sig + Sig * A := by
    calc Sig * (Λ * A + A * Λ) * Sig = (Sig * Λ) * A * Sig + Sig * A * (Λ * Sig) := by noncomm_ring
      _ = 1 * A * Sig + Sig * A * 1 := by rw [hSigΛ, hΛSig]
      _ = A * Sig + Sig * A := by simp
  rw [hquad]; ext i j
  have h1ij := congrFun (congrFun h1 i) j
  have h2ij := congrFun (congrFun h2 i) j
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at h1ij h2ij ⊢
  rw [h1ij, h2ij]; ring

end MatrixRiccati

/-! ### Section V: Scalar Riccati system and hyperbolic shooting -/

/-- Scalar backward Riccati right-hand side $\kappa a^2 - \alpha k$
(`letter.tex:666`, `\eqref{eq:scalar}`). -/
def scalarBackwardRiccatiRHS (κ α k a : ℝ) : ℝ := κ * a ^ 2 - α * k

/-- Definitional equality for `scalarBackwardRiccatiRHS`. -/
lemma scalarBackwardRiccatiRHS_def (κ α k a : ℝ) :
    scalarBackwardRiccatiRHS κ α k a = κ * a ^ 2 - α * k := by rfl

/-- Pointwise evaluation of `scalarBackwardRiccatiRHS`. -/
@[simp]
lemma scalarBackwardRiccatiRHS_apply (κ α k a : ℝ) :
    scalarBackwardRiccatiRHS κ α k a = κ * a ^ 2 - α * k := by rfl

/-- Scalar covariance ODE right-hand side $\kappa - \frac{2\kappa}{\alpha} a \sigma$
(`letter.tex:667`, `\eqref{eq:scalar}`). -/
noncomputable def scalarCovarianceRHS (κ α a σ : ℝ) : ℝ := κ - 2 * κ / α * a * σ

/-- Definitional equality for `scalarCovarianceRHS`. -/
lemma scalarCovarianceRHS_def (κ α a σ : ℝ) :
    scalarCovarianceRHS κ α a σ = κ - 2 * κ / α * a * σ := by rfl

/-- Pointwise evaluation of `scalarCovarianceRHS`. -/
@[simp]
lemma scalarCovarianceRHS_apply (κ α a σ : ℝ) :
    scalarCovarianceRHS κ α a σ = κ - 2 * κ / α * a * σ := by rfl

/-- Hyperbolic shooting profile $g(\tau) := \gamma \cosh(\omega \tau) + a_1 \sinh(\omega \tau)$
(`letter.tex:677`). -/
noncomputable def hyperbolicProfile (γ ω a₁ τ : ℝ) : ℝ :=
  γ * Real.cosh (ω * τ) + a₁ * Real.sinh (ω * τ)

/-- Definitional equality for `hyperbolicProfile`. -/
lemma hyperbolicProfile_def (γ ω a₁ τ : ℝ) :
    hyperbolicProfile γ ω a₁ τ = γ * Real.cosh (ω * τ) + a₁ * Real.sinh (ω * τ) := by rfl

/-- Pointwise evaluation of `hyperbolicProfile`. -/
@[simp]
lemma hyperbolicProfile_apply (γ ω a₁ τ : ℝ) :
    hyperbolicProfile γ ω a₁ τ = γ * Real.cosh (ω * τ) + a₁ * Real.sinh (ω * τ) := by rfl

lemma hyperbolicProfile_zero (γ ω a₁ : ℝ) : hyperbolicProfile γ ω a₁ 0 = γ := by simp

/-- Closed-form hyperbolic solution
$a(t) = \gamma \frac{\gamma \sinh(\omega(1-t)) + a_1 \cosh(\omega(1-t))}{g(1-t)}$
of the backward scalar Riccati equation `\eqref{eq:scalar}` (`letter.tex:669-678`). -/
noncomputable def hyperbolicRiccatiSol (γ ω a₁ t : ℝ) : ℝ :=
  γ * (γ * Real.sinh (ω * (1 - t)) + a₁ * Real.cosh (ω * (1 - t))) /
    hyperbolicProfile γ ω a₁ (1 - t)

/-- Definitional equality for `hyperbolicRiccatiSol`. -/
lemma hyperbolicRiccatiSol_def (γ ω a₁ t : ℝ) :
    hyperbolicRiccatiSol γ ω a₁ t =
      γ * (γ * Real.sinh (ω * (1 - t)) + a₁ * Real.cosh (ω * (1 - t))) /
        hyperbolicProfile γ ω a₁ (1 - t) := by rfl

/-- Pointwise evaluation of `hyperbolicRiccatiSol`. -/
@[simp]
lemma hyperbolicRiccatiSol_apply (γ ω a₁ t : ℝ) :
    hyperbolicRiccatiSol γ ω a₁ t =
      γ * (γ * Real.sinh (ω * (1 - t)) + a₁ * Real.cosh (ω * (1 - t))) /
        hyperbolicProfile γ ω a₁ (1 - t) := by rfl

/-- Terminal boundary condition $a(1) = a_1$ for `hyperbolicRiccatiSol` (`letter.tex:678`). -/
theorem hyperbolicRiccatiSol_one {γ : ℝ} (hγ : γ ≠ 0) (ω a₁ : ℝ) :
    hyperbolicRiccatiSol γ ω a₁ 1 = a₁ := by simp [hγ]

/-- **Verification of the hyperbolic backward Riccati solution** (`letter.tex:665-678`,
`\eqref{eq:scalar}`): for $\omega = \kappa \gamma$ and $\gamma^2 = \alpha k / \kappa$
($\kappa \neq 0$), `hyperbolicRiccatiSol γ ω a₁` satisfies $\dot a(t) = \kappa a(t)^2 - \alpha k$
wherever $g(1-t) \neq 0$. -/
theorem hasDerivAt_hyperbolicRiccatiSol {κ α k γ ω a₁ t : ℝ}
    (hκ : κ ≠ 0) (hω : ω = κ * γ) (hγ : γ ^ 2 = α * k / κ)
    (hg : hyperbolicProfile γ ω a₁ (1 - t) ≠ 0) :
    HasDerivAt (hyperbolicRiccatiSol γ ω a₁)
      (scalarBackwardRiccatiRHS κ α k (hyperbolicRiccatiSol γ ω a₁ t)) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ ω * (1 - s)) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul ω
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (ω * (1 - s)))
      (Real.cosh (ω * (1 - t)) * (-ω)) t := hu.sinh
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (ω * (1 - s)))
      (Real.sinh (ω * (1 - t)) * (-ω)) t := hu.cosh
  set S : ℝ := Real.sinh (ω * (1 - t))
  set C : ℝ := Real.cosh (ω * (1 - t))
  have hN : HasDerivAt (fun s : ℝ ↦ γ * (γ * Real.sinh (ω * (1 - s)) +
        a₁ * Real.cosh (ω * (1 - s))))
      (γ * (γ * (C * (-ω)) + a₁ * (S * (-ω)))) t :=
    ((hsinh.const_mul γ).add (hcosh.const_mul a₁)).const_mul γ
  have hD : HasDerivAt (fun s : ℝ ↦ hyperbolicProfile γ ω a₁ (1 - s))
      (γ * (S * (-ω)) + a₁ * (C * (-ω))) t := by
    simp only [hyperbolicProfile_apply]; exact (hcosh.const_mul γ).add (hsinh.const_mul a₁)
  refine (hN.div hD hg).congr_deriv ?_
  have hγk : κ * γ ^ 2 = α * k := by rw [hγ, mul_div_cancel₀ _ hκ]
  have hg' : γ * C + a₁ * S ≠ 0 := hg
  simp only [scalarBackwardRiccatiRHS_apply, hyperbolicRiccatiSol_apply, hyperbolicProfile_apply]
  change (γ * (γ * (C * -ω) + a₁ * (S * -ω)) * (γ * C + a₁ * S) -
      γ * (γ * S + a₁ * C) * (γ * (S * -ω) + a₁ * (C * -ω))) / (γ * C + a₁ * S) ^ 2 =
    κ * (γ * (γ * S + a₁ * C) / (γ * C + a₁ * S)) ^ 2 - α * k
  rw [div_pow, hω, ← hγk]; field_simp [hg']; ring

/-- Scalar Gaussian shooting map
$\ell(a_1) := \gamma^{2/\alpha}\bigl(g(1)^{-2/\alpha} +
\kappa \int_0^1 g(\tau)^{-2/\alpha}\,d\tau\bigr)$
(`letter.tex:673-677`, `\eqref{eq:shoot}`). -/
noncomputable def gaussianShootingMap (α κ γ ω a₁ : ℝ) : ℝ :=
  γ ^ (2 / α) *
    ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
      κ * ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α)))

/-- Definitional equality for `gaussianShootingMap`. -/
lemma gaussianShootingMap_def (α κ γ ω a₁ : ℝ) :
    gaussianShootingMap α κ γ ω a₁ =
      γ ^ (2 / α) * ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
        κ * ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α))) := by rfl

/-- Pointwise evaluation of `gaussianShootingMap`. -/
@[simp]
lemma gaussianShootingMap_apply (α κ γ ω a₁ : ℝ) :
    gaussianShootingMap α κ γ ω a₁ =
      γ ^ (2 / α) * ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
        κ * ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α))) := by rfl

/-- Closed-form covariance evolution $\sigma(t) = g(1-t)^{2/\alpha}\bigl(g(1)^{-2/\alpha} +
\kappa \int_0^t g(1-s)^{-2/\alpha}\,ds\bigr)$ solving `\eqref{eq:scalar}` with $\sigma(0) = 1$
and $\sigma(1) = \ell(a_1)$ (`letter.tex:667-677`). -/
noncomputable def hyperbolicCovarianceSol (α κ γ ω a₁ t : ℝ) : ℝ :=
  (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
    ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
      κ * ∫ s in (0 : ℝ)..t, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α)))

/-- Definitional equality for `hyperbolicCovarianceSol`. -/
lemma hyperbolicCovarianceSol_def (α κ γ ω a₁ t : ℝ) :
    hyperbolicCovarianceSol α κ γ ω a₁ t =
      (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
        ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
          κ * ∫ s in (0 : ℝ)..t, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α))) := by rfl

/-- Initial variance condition $\sigma(0) = 1$ (`letter.tex:669`). -/
theorem hyperbolicCovarianceSol_zero {α κ γ ω a₁ : ℝ}
    (hg1 : 0 < hyperbolicProfile γ ω a₁ 1) :
    hyperbolicCovarianceSol α κ γ ω a₁ 0 = 1 := by
  rw [hyperbolicCovarianceSol_def, sub_zero, intervalIntegral.integral_same, mul_zero, add_zero,
    ← Real.rpow_add hg1, add_neg_cancel, Real.rpow_zero]

/-- Terminal variance shooting identity $\sigma(1) = \ell(a_1)$ (`letter.tex:669-676`,
`\eqref{eq:shoot}`). -/
theorem hyperbolicCovarianceSol_one (α κ γ ω a₁ : ℝ) :
    hyperbolicCovarianceSol α κ γ ω a₁ 1 = gaussianShootingMap α κ γ ω a₁ := by
  have hint : (∫ s in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α))) =
      ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α)) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α))) (1 : ℝ) (a := 0) (b := 1)
  rw [hyperbolicCovarianceSol_def, gaussianShootingMap_apply, sub_self,
    hyperbolicProfile_zero, hint]

/-- **Verification of the scalar covariance ODE `\eqref{eq:scalar}`** (`letter.tex:667-677`):
for $\omega = \kappa \gamma$ and $g(1-s) > 0$ on $[0, 1]$, `hyperbolicCovarianceSol`
satisfies $\dot\sigma(t) = \kappa - \frac{2\kappa}{\alpha} a(t) \sigma(t)$ at every
$t \in [0, 1]$. -/
theorem hasDerivAt_hyperbolicCovarianceSol {α κ γ ω a₁ t : ℝ}
    (hω : ω = κ * γ)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₁ τ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hyperbolicCovarianceSol α κ γ ω a₁)
      (scalarCovarianceRHS κ α (hyperbolicRiccatiSol γ ω a₁ t)
        (hyperbolicCovarianceSol α κ γ ω a₁ t)) t := by
  have hg_cont : Continuous (fun s : ℝ ↦ hyperbolicProfile γ ω a₁ (1 - s)) := by
    simp only [hyperbolicProfile_apply]
    have h1 : Continuous (fun s : ℝ ↦ Real.cosh (ω * (1 - s))) :=
      Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have h2 : Continuous (fun s : ℝ ↦ Real.sinh (ω * (1 - s))) :=
      Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  have hpos_s : ∀ s ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₁ (1 - s) := fun s hs ↦
    hpos (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgt : 0 < hyperbolicProfile γ ω a₁ (1 - t) := hpos_s t ht
  have hu : HasDerivAt (fun s : ℝ ↦ ω * (1 - s)) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul ω
  have hg_deriv : HasDerivAt (fun s : ℝ ↦ hyperbolicProfile γ ω a₁ (1 - s))
      (-(κ * hyperbolicRiccatiSol γ ω a₁ t * hyperbolicProfile γ ω a₁ (1 - t))) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ hyperbolicProfile γ ω a₁ (1 - s))
        (γ * (Real.sinh (ω * (1 - t)) * (-ω)) + a₁ * (Real.cosh (ω * (1 - t)) * (-ω))) t := by
      simp only [hyperbolicProfile_apply]
      exact (hu.cosh.const_mul γ).add (hu.sinh.const_mul a₁)
    refine hd.congr_deriv ?_
    have hgt' : γ * Real.cosh (ω * (1 - t)) + a₁ * Real.sinh (ω * (1 - t)) ≠ 0 := hgt.ne'
    simp only [hyperbolicRiccatiSol_apply, hyperbolicProfile_apply]
    rw [mul_assoc κ, div_mul_cancel₀ _ hgt', hω]; ring
  have hpow1 := hg_deriv.rpow_const (p := 2 / α) (Or.inl hgt.ne')
  set S : Set ℝ := {s : ℝ | 0 < hyperbolicProfile γ ω a₁ (1 - s)}
  have hS_open : IsOpen S := isOpen_lt continuous_const hg_cont
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hS_open hpos_s
  have hmem_thick : ∀ s ∈ Ioo (-δ) (1 + δ), s ∈ S := fun s hs ↦ by
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hs0 : s < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith [hs.1]
    · push Not at hs0
      by_cases hs1 : 1 < s
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2]
      · push Not at hs1
        exact ⟨s, ⟨hs0, hs1⟩, by simpa using hδ⟩
  let f : ℝ → ℝ := fun s ↦ (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α))
  have hf_cont : ContinuousOn f (Ioo (-δ) (1 + δ)) :=
    hg_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (hmem_thick s hs).ne'
  have hnhds : Ioo (-δ) (1 + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hint_deriv : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hf_cont.continuousAt hnhds)
    refine (hf_cont.mono fun s hs ↦ ?_).intervalIntegrable
    rw [uIcc_of_le ht.1] at hs
    exact ⟨by linarith [hs.1, hδ], by linarith [hs.2, ht.2, hδ]⟩
  have hsec : HasDerivAt
      (fun x : ℝ ↦ (hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) + κ * ∫ s in (0 : ℝ)..x, f s)
      (κ * f t) t := by
    simpa using (hint_deriv.const_mul κ).const_add ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)))
  have hprod := hpow1.mul hsec
  refine hprod.congr_deriv ?_
  rw [hyperbolicCovarianceSol_def, scalarCovarianceRHS_apply]
  dsimp only [f]
  have hrpow_id : (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α - 1) *
      hyperbolicProfile γ ω a₁ (1 - t) =
      (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) := by
    rw [← Real.rpow_add_one hgt.ne', sub_add_cancel]
  have hrpow_cancel : (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
      (hyperbolicProfile γ ω a₁ (1 - t)) ^ (-(2 / α)) = 1 := by
    rw [← Real.rpow_add hgt, add_neg_cancel, Real.rpow_zero]
  calc -(κ * hyperbolicRiccatiSol γ ω a₁ t * hyperbolicProfile γ ω a₁ (1 - t)) * (2 / α) *
        (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α - 1) *
        ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
          κ * ∫ s in (0 : ℝ)..t, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α))) +
      (hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
        (κ * (hyperbolicProfile γ ω a₁ (1 - t)) ^ (-(2 / α)))
      = -(2 * κ / α * hyperbolicRiccatiSol γ ω a₁ t) *
          (((hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α - 1) *
            hyperbolicProfile γ ω a₁ (1 - t)) *
            ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
              κ * ∫ s in (0 : ℝ)..t, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α)))) +
          κ * ((hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
            (hyperbolicProfile γ ω a₁ (1 - t)) ^ (-(2 / α))) := by ring
    _ = κ - 2 * κ / α * hyperbolicRiccatiSol γ ω a₁ t *
          ((hyperbolicProfile γ ω a₁ (1 - t)) ^ (2 / α) *
            ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
              κ * ∫ s in (0 : ℝ)..t, (hyperbolicProfile γ ω a₁ (1 - s)) ^ (-(2 / α)))) := by
          rw [hrpow_id, hrpow_cancel]; ring

/-- For $\omega > 0$ and $\tau > 0$, the hyperbolic profile $g(\tau)$ is strictly increasing in the
terminal multiplier parameter $a_1$ (`letter.tex:684`, Remark 2). -/
theorem hyperbolicProfile_strictMono_left (γ : ℝ) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    StrictMono (fun a₁ : ℝ ↦ hyperbolicProfile γ ω a₁ τ) := by
  intro a₁ a₂ ha; simp only [hyperbolicProfile_apply]
  linarith [mul_lt_mul_of_pos_right ha (Real.sinh_pos_iff.mpr (mul_pos hω hτ))]

lemma hyperbolicProfile_le_of_le (γ : ℝ) {ω τ a₁ a₂ : ℝ}
    (hω : 0 ≤ ω) (hτ : 0 ≤ τ) (ha : a₁ ≤ a₂) :
    hyperbolicProfile γ ω a₁ τ ≤ hyperbolicProfile γ ω a₂ τ := by
  simp only [hyperbolicProfile_apply]
  linarith [mul_le_mul_of_nonneg_right ha (Real.sinh_nonneg_iff.mpr (mul_nonneg hω hτ))]

private lemma continuousOn_hyperbolicProfile_rpow {γ ω a₁ : ℝ} (p : ℝ)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₁ τ) :
    ContinuousOn (fun τ : ℝ ↦ (hyperbolicProfile γ ω a₁ τ) ^ p) (Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun τ : ℝ ↦ hyperbolicProfile γ ω a₁ τ) := by
    simp only [hyperbolicProfile_apply]
    have h1 : Continuous (fun τ : ℝ ↦ Real.cosh (ω * τ)) :=
      Real.continuous_cosh.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun τ : ℝ ↦ Real.sinh (ω * τ)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  exact hc.continuousOn.rpow_const fun τ hτ ↦ Or.inl (hpos τ hτ).ne'

/-- **Remark 2 (`\label{rem:shoot-wp}` — Strict monotonicity of the Gaussian shooting map,
`letter.tex:682-687`)**:
for $\alpha, \kappa, \gamma, \omega > 0$, the shooting map $a_1 \mapsto \ell(a_1)$ in
`\eqref{eq:shoot}` is strictly decreasing across the positive-profile domain where $g(\tau) > 0$
on $[0, 1]$. -/
theorem gaussianShootingMap_lt_of_lt {α κ γ ω a₁ a₂ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hγ : 0 < γ) (hω : 0 < ω) (ha : a₁ < a₂)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₁ τ) :
    gaussianShootingMap α κ γ ω a₂ < gaussianShootingMap α κ γ ω a₁ := by
  have hneg : -(2 / α) < 0 := neg_neg_of_pos (div_pos two_pos hα)
  have hpos₂ : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₂ τ := fun τ hτ ↦
    (hpos τ hτ).trans_le (hyperbolicProfile_le_of_le γ hω.le hτ.1 ha.le)
  have h1_lt : (hyperbolicProfile γ ω a₂ 1) ^ (-(2 / α)) <
      (hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) :=
    Real.rpow_lt_rpow_of_neg (hpos 1 ⟨zero_le_one, le_rfl⟩)
      (hyperbolicProfile_strictMono_left γ hω zero_lt_one ha) hneg
  have hint_le : (∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₂ τ) ^ (-(2 / α))) ≤
      ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_hyperbolicProfile_rpow _ hpos₂).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_hyperbolicProfile_rpow _ hpos).intervalIntegrable_of_Icc zero_le_one)
      fun τ hτ ↦ Real.rpow_le_rpow_of_nonpos (hpos τ hτ)
        (hyperbolicProfile_le_of_le γ hω.le hτ.1 ha.le) hneg.le
  rw [gaussianShootingMap_apply, gaussianShootingMap_apply]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hγ _)
  linarith [mul_le_mul_of_nonneg_left hint_le hκ.le]

/-- Brownian rational backward Riccati solution $a(t) = \frac{a_1}{1 + a_1(1 - t)}$ for $k = 0$
and $\kappa = 1$ (`letter.tex:457-458,687-690`, Remark 2). -/
noncomputable def brownianRiccatiSol (a₁ t : ℝ) : ℝ := a₁ / (1 + a₁ * (1 - t))

/-- Definitional equality for `brownianRiccatiSol`. -/
lemma brownianRiccatiSol_def (a₁ t : ℝ) :
    brownianRiccatiSol a₁ t = a₁ / (1 + a₁ * (1 - t)) := by rfl

/-- Pointwise evaluation of `brownianRiccatiSol`. -/
@[simp]
lemma brownianRiccatiSol_apply (a₁ t : ℝ) :
    brownianRiccatiSol a₁ t = a₁ / (1 + a₁ * (1 - t)) := by rfl

theorem brownianRiccatiSol_one (a₁ : ℝ) : brownianRiccatiSol a₁ 1 = a₁ := by simp

/-- The Brownian rational profile `brownianRiccatiSol a₁` satisfies the driftless backward
Riccati equation $\dot a(t) = a(t)^2$ (`letter.tex:458,687-690`). -/
theorem hasDerivAt_brownianRiccatiSol {a₁ t : ℝ} (hden : 1 + a₁ * (1 - t) ≠ 0) :
    HasDerivAt (brownianRiccatiSol a₁) ((brownianRiccatiSol a₁ t) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + a₁ * (1 - s)) (-a₁) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).const_mul a₁).const_add 1
  refine ((hasDerivAt_const t a₁).div hd hden).congr_deriv ?_
  simp only [brownianRiccatiSol_apply, div_pow]; ring

/-! ### Section IV-B: Lemma 2 (`\label{lem:value-pm}` — Point-mass Gaussian value) -/

/-- Point-mass shooting map $s^2(a_1) := \int_0^1 (1 + a_1 \tau)^{-2/\alpha} \, d\tau$
(`letter.tex:445-448`, `\eqref{eq:shoot-pm}`). -/
noncomputable def pmShootingMap (α a₁ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(2 / α))

/-- Definitional equality for `pmShootingMap`. -/
lemma pmShootingMap_def (α a₁ : ℝ) :
    pmShootingMap α a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(2 / α)) := by rfl

/-- Pointwise evaluation of `pmShootingMap`. -/
@[simp]
lemma pmShootingMap_apply (α a₁ : ℝ) :
    pmShootingMap α a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(2 / α)) := by rfl

/-- Point-mass mean integral $M(a_1) := \int_0^1 (1 + a_1 \tau)^{-1/\alpha - 1} \, d\tau$
(`letter.tex:449`, Lemma 2). -/
noncomputable def pmMeanIntegral (α a₁ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(1 / α) - 1)

/-- Definitional equality for `pmMeanIntegral`. -/
lemma pmMeanIntegral_def (α a₁ : ℝ) :
    pmMeanIntegral α a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(1 / α) - 1) := by rfl

/-- Pointwise evaluation of `pmMeanIntegral`. -/
@[simp]
lemma pmMeanIntegral_apply (α a₁ : ℝ) :
    pmMeanIntegral α a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(1 / α) - 1) := by rfl

/-- Point-mass quadratic integral $B(a_1) := \int_0^1 (1 + a_1 \tau)^{-2} \, d\tau$
(`letter.tex:450`, Lemma 2). -/
noncomputable def pmQuadIntegral (a₁ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-2 : ℝ)

/-- Definitional equality for `pmQuadIntegral`. -/
lemma pmQuadIntegral_def (a₁ : ℝ) :
    pmQuadIntegral a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-2 : ℝ) := by rfl

/-- Pointwise evaluation of `pmQuadIntegral`. -/
@[simp]
lemma pmQuadIntegral_apply (a₁ : ℝ) :
    pmQuadIntegral a₁ = ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-2 : ℝ) := by rfl

/-- Point-mass Gaussian bridge value $v_\theta(m, s^2) = J_\theta(\delta_0 \to \mathcal{N}(m, s^2))$
expressed in terms of the shooting root $a_1$ (`letter.tex:436-443`, `\eqref{eq:value-pm}`). -/
noncomputable def pmValueFromRoot (θ m sSq a₁ : ℝ) : ℝ :=
  (2 * (1 - θ))⁻¹ * Real.log (1 + a₁) -
    a₁ / (2 * (1 - θ)) * (m ^ 2 + sSq) +
    m ^ 2 / pmMeanIntegral (1 - θ) a₁ -
    (1 - θ) * pmQuadIntegral a₁ / (2 * (pmMeanIntegral (1 - θ) a₁) ^ 2) * m ^ 2

/-- Definitional equality for `pmValueFromRoot`. -/
lemma pmValueFromRoot_def (θ m sSq a₁ : ℝ) :
    pmValueFromRoot θ m sSq a₁ =
      (2 * (1 - θ))⁻¹ * Real.log (1 + a₁) - a₁ / (2 * (1 - θ)) * (m ^ 2 + sSq) +
        m ^ 2 / pmMeanIntegral (1 - θ) a₁ -
        (1 - θ) * pmQuadIntegral a₁ / (2 * (pmMeanIntegral (1 - θ) a₁) ^ 2) * m ^ 2 := by rfl

/-- Pointwise evaluation of `pmValueFromRoot`. -/
@[simp]
lemma pmValueFromRoot_apply (θ m sSq a₁ : ℝ) :
    pmValueFromRoot θ m sSq a₁ =
      (2 * (1 - θ))⁻¹ * Real.log (1 + a₁) - a₁ / (2 * (1 - θ)) * (m ^ 2 + sSq) +
        m ^ 2 / pmMeanIntegral (1 - θ) a₁ -
        (1 - θ) * pmQuadIntegral a₁ / (2 * (pmMeanIntegral (1 - θ) a₁) ^ 2) * m ^ 2 := by rfl

private lemma one_add_mul_pos_of_mem_Icc {a₁ τ : ℝ} (ha₁ : -1 < a₁) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < 1 + a₁ * τ := by
  rcases le_or_gt 0 a₁ with ha | ha
  · linarith [mul_nonneg ha hτ.1]
  · linarith [mul_le_mul_of_nonpos_left hτ.2 ha.le]

private lemma continuousOn_one_add_mul_rpow {a₁ : ℝ} (ha₁ : -1 < a₁) (p : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ (1 + a₁ * τ) ^ p) (Icc (0 : ℝ) 1) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const fun _ hτ ↦
    Or.inl (one_add_mul_pos_of_mem_Icc ha₁ hτ).ne'

private lemma integral_one_add_mul_rpow_pos {a₁ : ℝ} (ha₁ : -1 < a₁) (p : ℝ) :
    0 < ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p :=
  intervalIntegral.integral_pos zero_lt_one (continuousOn_one_add_mul_rpow ha₁ p)
    (fun _ hτ ↦ (Real.rpow_pos_of_pos (one_add_mul_pos_of_mem_Icc ha₁
      (Ioc_subset_Icc_self hτ)) p).le) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma integral_one_add_mul_rpow {a₁ p : ℝ} (ha₁ : -1 < a₁) (ha₀ : a₁ ≠ 0)
    (hp : p + 1 ≠ 0) :
    (∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p) =
      ((1 + a₁) ^ (p + 1) - 1) / (a₁ * (p + 1)) := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ((1 + a₁ * x) ^ (p + 1) - 1) / (a₁ * (p + 1)))
        ((1 + a₁ * τ) ^ p) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hpos : 0 < 1 + a₁ * τ := one_add_mul_pos_of_mem_Icc ha₁ hτ
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + a₁ * x) a₁ τ := by
      simpa using ((hasDerivAt_id τ).const_mul a₁).const_add 1
    have hr1 : HasDerivAt (fun x : ℝ ↦ (1 + a₁ * x) ^ (p + 1))
        (a₁ * (p + 1) * (1 + a₁ * τ) ^ (p + 1 - 1)) τ :=
      hlin.rpow_const (p := p + 1) (Or.inl hpos.ne')
    refine ((hr1.sub_const 1).div_const (a₁ * (p + 1))).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [ha₀, hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_one_add_mul_rpow ha₁ p).intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem pmShootingMap_zero_right (α : ℝ) : pmShootingMap α 0 = 1 := by simp

theorem pmMeanIntegral_zero_right (α : ℝ) : pmMeanIntegral α 0 = 1 := by simp

theorem pmQuadIntegral_zero : pmQuadIntegral 0 = 1 := by simp

theorem pmShootingMap_pos (α : ℝ) {a₁ : ℝ} (ha₁ : -1 < a₁) : 0 < pmShootingMap α a₁ :=
  integral_one_add_mul_rpow_pos ha₁ _

theorem pmMeanIntegral_pos (α : ℝ) {a₁ : ℝ} (ha₁ : -1 < a₁) : 0 < pmMeanIntegral α a₁ :=
  integral_one_add_mul_rpow_pos ha₁ _

theorem pmQuadIntegral_pos {a₁ : ℝ} (ha₁ : -1 < a₁) : 0 < pmQuadIntegral a₁ :=
  integral_one_add_mul_rpow_pos ha₁ _

/-- Closed-form evaluation $B(a_1) = \int_0^1 (1 + a_1 \tau)^{-2} \, d\tau = (1 + a_1)^{-1}$
for $a_1 > -1$ (`letter.tex:450`, Lemma 2). -/
theorem pmQuadIntegral_eq_inv {a₁ : ℝ} (ha₁ : -1 < a₁) :
    pmQuadIntegral a₁ = (1 + a₁)⁻¹ := by
  rcases eq_or_ne a₁ 0 with rfl | ha₀
  · simp
  · rw [pmQuadIntegral_apply, integral_one_add_mul_rpow ha₁ ha₀ (by norm_num)]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    have hpos : 0 < 1 + a₁ := by linarith
    rw [h1, Real.rpow_neg_one]; field_simp [ha₀, hpos.ne']; ring

/-- Closed-form evaluation of the mean integral
$M(a_1) = \frac{\alpha(1 - (1+a_1)^{-1/\alpha})}{a_1}$
for $\alpha \neq 0$, $a_1 > -1$, and $a_1 \neq 0$ (`letter.tex:449`). -/
theorem pmMeanIntegral_eq_div {α a₁ : ℝ} (hα : α ≠ 0) (ha₁ : -1 < a₁) (ha₀ : a₁ ≠ 0) :
    pmMeanIntegral α a₁ = α * (1 - (1 + a₁) ^ (-(1 / α))) / a₁ := by
  have hp : -(1 / α) - 1 + 1 ≠ 0 := by
    rw [sub_add_cancel]; exact neg_ne_zero.mpr (one_div_ne_zero hα)
  rw [pmMeanIntegral_apply, integral_one_add_mul_rpow ha₁ ha₀ hp, sub_add_cancel]
  field_simp [hα, ha₀]; ring

/-- Closed-form evaluation of the point-mass shooting integral for $\alpha \notin \{0, 2\}$,
$a_1 > -1$, and $a_1 \neq 0$ (`letter.tex:447`, `\eqref{eq:shoot-pm}`). -/
theorem pmShootingMap_eq_div {α a₁ : ℝ} (hα₀ : α ≠ 0) (hα₂ : α ≠ 2)
    (ha₁ : -1 < a₁) (ha₀ : a₁ ≠ 0) :
    pmShootingMap α a₁ = ((1 + a₁) ^ (1 - 2 / α) - 1) / (a₁ * (1 - 2 / α)) := by
  have hp : -(2 / α) + 1 ≠ 0 := fun h ↦
    hα₂ ((div_eq_one_iff_eq hα₀).mp (by linarith : 2 / α = 1)).symm
  rw [pmShootingMap_apply, integral_one_add_mul_rpow ha₁ ha₀ hp]; ring_nf

/-- **Strict monotonicity of the point-mass shooting map on $(-1, \infty)$**
(`letter.tex:450-452`, Lemma 2): for $\alpha > 0$,
$a_1 \mapsto \int_0^1 (1 + a_1 \tau)^{-2/\alpha} \, d\tau$ is strictly decreasing on
$(-1, \infty)$. -/
theorem strictAntiOn_pmShootingMap {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (pmShootingMap α) (Ioi (-1 : ℝ)) := by
  intro a₁ ha₁ a₂ ha₂ ha
  simp only [mem_Ioi] at ha₁ ha₂
  simp only [pmShootingMap_apply]
  have hneg : -(2 / α) < 0 := neg_neg_of_pos (div_pos two_pos hα)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_one_add_mul_rpow ha₂ _) (continuousOn_one_add_mul_rpow ha₁ _)
    (fun τ hτ ↦ Real.rpow_le_rpow_of_nonpos
      (one_add_mul_pos_of_mem_Icc ha₁ (Ioc_subset_Icc_self hτ))
      (by linarith [mul_le_mul_of_nonneg_right ha.le hτ.1.le]) hneg.le)
    ⟨1, ⟨zero_le_one, le_rfl⟩, Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) hneg⟩

/-- For $\alpha > 0$ and $a_1 > -1$, the shooting map equals $1$ if and only if $a_1 = 0$
(`letter.tex:452`, Lemma 2: $s^2 = 1 \iff a_1 = 0$). -/
theorem pmShootingMap_eq_one_iff {α a₁ : ℝ} (hα : 0 < α) (ha₁ : -1 < a₁) :
    pmShootingMap α a₁ = 1 ↔ a₁ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pmShootingMap_zero_right]⟩
  exact (strictAntiOn_pmShootingMap hα).injOn ha₁ (by simp : (0 : ℝ) ∈ Ioi (-1 : ℝ))
    (h.trans (pmShootingMap_zero_right α).symm)

private lemma integral_id_zero_one : (∫ τ in (0 : ℝ)..1, τ) = 1 / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) x x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma integral_rpow_sub_linear {a₁ : ℝ} (ha₁ : -1 < a₁) (p : ℝ) :
    (∫ τ in (0 : ℝ)..1, ((1 + a₁ * τ) ^ p - 1 - p * (a₁ * τ))) =
      (∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p) - 1 - (p / 2) * a₁ := by
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ (1 + a₁ * τ) ^ p) volume 0 1 :=
    (continuousOn_one_add_mul_rpow ha₁ p).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun τ : ℝ ↦ p * (a₁ * τ)) volume 0 1 :=
    ((continuous_id.const_mul a₁).const_mul p).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id_zero_one]
  ring

private lemma hasDerivAt_integral_one_add_mul_rpow_zero (p : ℝ) :
    HasDerivAt (fun a₁ : ℝ ↦ ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p) (p / 2) 0 := by
  have hd0 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) p 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h1.rpow_const (Or.inl (by norm_num))
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  rcases Metric.eventually_nhds_iff.mp (hd0.isLittleO.def hc) with ⟨ε, hε, hbound⟩
  refine Metric.eventually_nhds_iff.mpr ⟨min ε (1 / 2), lt_min hε (by norm_num), fun a₁ ha₁ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ha₁
  have ha₁_gt : -1 < a₁ := by linarith [(abs_lt.mp (ha₁.trans_le (min_le_right ε (1 / 2)))).1]
  have hrew : (∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p) -
      (∫ τ in (0 : ℝ)..1, (1 + (0 : ℝ) * τ) ^ p) - (a₁ - 0) • (p / 2) =
      ∫ τ in (0 : ℝ)..1, ((1 + a₁ * τ) ^ p - 1 - p * (a₁ * τ)) := by
    rw [integral_rpow_sub_linear ha₁_gt p]
    simp only [zero_mul, add_zero, Real.one_rpow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  rw [hrew, sub_zero]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := c * ‖a₁‖) (f := fun τ : ℝ ↦ (1 + a₁ * τ) ^ p - 1 - p * (a₁ * τ)) fun τ hτ ↦ ?_
  · simpa using hle
  · rw [uIoc_of_le zero_le_one] at hτ
    have hdist : dist (a₁ * τ) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hτ.1.le]
      exact (mul_le_of_le_one_right (abs_nonneg a₁) hτ.2).trans_lt
        (ha₁.trans_le (min_le_left ε (1 / 2)))
    have hb := hbound hdist
    have hsim : (1 + a₁ * τ) ^ p - (1 + (0 : ℝ)) ^ p - (a₁ * τ - 0) • p =
        (1 + a₁ * τ) ^ p - 1 - p * (a₁ * τ) := by simp [smul_eq_mul]; ring
    rw [hsim, sub_zero] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1.le]
    exact mul_le_of_le_one_right (abs_nonneg a₁) hτ.2

/-- **Derivative of the point-mass shooting map at $a_1 = 0$** (`letter.tex:462-464,599-600`,
Lemma 2): $\left.\frac{\partial s^2}{\partial a_1}\right|_{a_1 = 0} = -\alpha^{-1}$. -/
theorem hasDerivAt_pmShootingMap_zero (α : ℝ) :
    HasDerivAt (pmShootingMap α) (-α⁻¹) 0 := by
  have h := hasDerivAt_integral_one_add_mul_rpow_zero (-(2 / α))
  have heq : -(2 / α) / 2 = -α⁻¹ := by ring
  rwa [heq] at h

/-- **Point-mass Gaussian bridge value at $s^2 = 1$ ($a_1 = 0$)**
(`letter.tex:546-547,595-596`): at $s^2 = 1$ (so $a_1 = 0$ and $M = B = 1$),
$v_\theta(m, 1) = \frac{1 + \theta}{2} m^2$. -/
theorem pmValueFromRoot_at_unit_variance (θ m : ℝ) :
    pmValueFromRoot θ m 1 0 = (1 + θ) / 2 * m ^ 2 := by
  rw [pmValueFromRoot_apply, pmMeanIntegral_zero_right, pmQuadIntegral_zero]; simp; ring

/-- Difference of point-mass Gaussian values at unit variance across two risk parameters
$\theta_1, \theta_2$:
$v_{\theta_1}(m, 1) - v_{\theta_2}(m, 1) = \frac{1}{2}(\theta_1 - \theta_2) m^2$
(`letter.tex:548-549`, Proposition 2). -/
theorem pmValueFromRoot_sub_at_unit_variance (θ₁ θ₂ m : ℝ) :
    pmValueFromRoot θ₁ m 1 0 - pmValueFromRoot θ₂ m 1 0 =
      2⁻¹ * (θ₁ - θ₂) * m ^ 2 := by
  rw [pmValueFromRoot_at_unit_variance, pmValueFromRoot_at_unit_variance]; ring

/-- At $\theta = 0$ ($\alpha = 1$), the point-mass shooting map collapses to $(1 + a_1)^{-1}$ for
all $a_1 > -1$ (`letter.tex:452-453`, Lemma 2). -/
theorem pmShootingMap_one {a₁ : ℝ} (ha₁ : -1 < a₁) :
    pmShootingMap 1 a₁ = (1 + a₁)⁻¹ := by
  have h : -(2 / (1 : ℝ)) = -2 := by norm_num
  rw [pmShootingMap_apply, h, ← pmQuadIntegral_apply, pmQuadIntegral_eq_inv ha₁]

/-- At $\theta = 0$ ($\alpha = 1$), the point-mass mean integral collapses to $(1 + a_1)^{-1}$ for
all $a_1 > -1$ (`letter.tex:452-453`, Lemma 2). -/
theorem pmMeanIntegral_one {a₁ : ℝ} (ha₁ : -1 < a₁) :
    pmMeanIntegral 1 a₁ = (1 + a₁)⁻¹ := by
  have h : -(1 / (1 : ℝ)) - 1 = -2 := by norm_num
  rw [pmMeanIntegral_apply, h, ← pmQuadIntegral_apply, pmQuadIntegral_eq_inv ha₁]

/-- At $\theta = 0$ ($\alpha = 1$), for $s^2 > 0$, $a_1 = (s^2)^{-1} - 1 \in (-1, \infty)$ is the
unique shooting root satisfying `pmShootingMap 1 a₁ = sSq` (`letter.tex:452-453`). -/
theorem pmShootingMap_one_root {sSq : ℝ} (hsSq : 0 < sSq) :
    -1 < sSq⁻¹ - 1 ∧ pmShootingMap 1 (sSq⁻¹ - 1) = sSq := by
  have ha₁ : -1 < sSq⁻¹ - 1 := by linarith [inv_pos.mpr hsSq]
  refine ⟨ha₁, ?_⟩
  rw [pmShootingMap_one ha₁, add_sub_cancel, inv_inv]

/-- **Collapse of the point-mass value at $\theta = 0$ to Gaussian KL divergence**
(`letter.tex:452-454,607-608`, Lemma 2): at $\theta = 0$ and the shooting root
$a_1 = (s^2)^{-1} - 1$, `pmValueFromRoot 0 m sSq (sSq⁻¹ - 1)` equals
$\frac{1}{2}(m^2 + s^2 - 1 - \log s^2) = \mathrm{KL}(\mathcal{N}(m, s^2) \| \mathcal{N}(0, 1))$. -/
theorem pmValueFromRoot_zero_eq_klDiv_gaussianReal (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    pmValueFromRoot 0 m sSq (sSq⁻¹ - 1) =
      2⁻¹ * (m ^ 2 + sSq - 1 - Real.log sSq) ∧
    pmValueFromRoot 0 m sSq (sSq⁻¹ - 1) =
      (klDiv (gaussianReal m ⟨sSq, hsSq.le⟩) (gaussianReal 0 1)).toReal := by
  have ha₁ : -1 < sSq⁻¹ - 1 := (pmShootingMap_one_root hsSq).1
  have hne : sSq ≠ 0 := hsSq.ne'
  have hform : pmValueFromRoot 0 m sSq (sSq⁻¹ - 1) =
      2⁻¹ * (m ^ 2 + sSq - 1 - Real.log sSq) := by
    rw [pmValueFromRoot_apply]
    have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
    rw [h10, pmMeanIntegral_one ha₁, pmQuadIntegral_eq_inv ha₁,
      add_sub_cancel, Real.log_inv, inv_inv]
    field_simp [hne]; ring
  refine ⟨hform, hform.trans ?_⟩
  let v₁ : ℝ≥0 := ⟨sSq, hsSq.le⟩
  have hv₁ : v₁ ≠ 0 := fun h ↦ hne (congrArg NNReal.toReal h)
  have hcoe : (v₁ : ℝ) = sSq := rfl
  rw [InformationTheory.toReal_klDiv_gaussianReal m 0 hv₁ one_ne_zero, hcoe]
  simp only [NNReal.coe_one, one_div, Real.log_inv, sub_zero, div_one]; ring

/-! ### Section V: Factor-language terminal precision defect (`letter.tex:693-702`) -/

/-- Terminal forward factor precision $D(1) = \frac{1}{s^2(a_1)} - \frac{a_1}{1-\theta}$
in the Brownian point-mass setting (`letter.tex:696-698`). -/
noncomputable def terminalForwardPrecision (θ a₁ : ℝ) : ℝ :=
  (pmShootingMap (1 - θ) a₁)⁻¹ - a₁ / (1 - θ)

/-- Definitional equality for `terminalForwardPrecision`. -/
lemma terminalForwardPrecision_def (θ a₁ : ℝ) :
    terminalForwardPrecision θ a₁ = (pmShootingMap (1 - θ) a₁)⁻¹ - a₁ / (1 - θ) := by rfl

/-- Pointwise evaluation of `terminalForwardPrecision`. -/
@[simp]
lemma terminalForwardPrecision_apply (θ a₁ : ℝ) :
    terminalForwardPrecision θ a₁ = (pmShootingMap (1 - θ) a₁)⁻¹ - a₁ / (1 - θ) := by rfl

/-- At $\theta = 0$, the terminal forward precision is identically $D(1) \equiv 1$ for every
$a_1 > -1$ (target-independent endpoint bridges, `letter.tex:700-701`). -/
theorem terminalForwardPrecision_zero {a₁ : ℝ} (ha₁ : -1 < a₁) :
    terminalForwardPrecision 0 a₁ = 1 := by
  rw [terminalForwardPrecision_apply, sub_zero, pmShootingMap_one ha₁, inv_inv, div_one,
    add_sub_cancel_right]

/-- For every $\theta \in \mathbb{R}$, the terminal forward precision at $a_1 = 0$ ($s^2 = 1$)
equals $1$ and has vanishing first derivative with respect to $a_1$
(`letter.tex:697-698`: $D(1) = 1 + O(a_1^2)$). -/
theorem terminalForwardPrecision_at_zero (θ : ℝ) :
    terminalForwardPrecision θ 0 = 1 ∧
      HasDerivAt (terminalForwardPrecision θ) 0 0 := by
  refine ⟨by simp, ?_⟩
  have hshoot := hasDerivAt_pmShootingMap_zero (1 - θ)
  have h1 : pmShootingMap (1 - θ) 0 ≠ 0 := by
    rw [pmShootingMap_zero_right]; exact one_ne_zero
  have hinv : HasDerivAt (fun a₁ : ℝ ↦ (pmShootingMap (1 - θ) a₁)⁻¹) ((1 - θ)⁻¹) 0 := by
    convert hshoot.inv h1 using 1; rw [pmShootingMap_zero_right]; ring
  have hlin : HasDerivAt (fun a₁ : ℝ ↦ a₁ / (1 - θ)) ((1 - θ)⁻¹) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (1 - θ)⁻¹
  have hsub := hinv.sub hlin
  rw [sub_self] at hsub
  exact hsub

end Papers.arxiv_2609_27250
