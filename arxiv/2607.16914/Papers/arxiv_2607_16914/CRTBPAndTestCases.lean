module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_16914.ConvexSubproblems
public import Papers.arxiv_2607_16914.CovarianceSteering
public import Papers.arxiv_2607_16914.EntropyRate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Linearized Reference Dynamics, CRTBP NRHO Model, and Empirical Monte Carlo MSE

This module formalizes Section 2 (*Preliminaries*, Eqs. 2–3) and Section 4 (*Results*, CRTBP
equations of motion, Earth–Moon NRHO transfer parameters in Tables 1–2, and empirical Monte Carlo
MSE evaluation) of Trevor N. Wolf and Jay W. McMahon, *Approximate Relative Entropy Constraints
for Nonlinear Covariance Steering Under Distribution Ambiguity* (`arXiv:2607.16914v1`).

## Main declarations

* `affineLinearizedDrift`, `affineLinearizedOffset`, `affineLinearizedDrift_at_ref`,
  `affineLinearizedDrift_sub_eq`, `hasFDerivAt_affineLinearizedDrift`,
  `isGaussian_map_continuousAffine`: local affine linearization of nonlinear drift dynamics and
  preservation of Gaussianity under continuous affine maps.
* `crtbpR1Sq`, `crtbpR2Sq`, `crtbpR1`, `crtbpR2`, `crtbpPseudoPotential`, `crtbpJacobiConstant`,
  `crtbpAccel`, `crtbpControlMat`, `crtbpDrift`: Circular Restricted Three-Body Problem (CRTBP)
  potential, Jacobi integral, and controlled 6-state dynamics in the synodic rotating frame.
* `hasDerivAt_crtbpJacobiConstant_eq_zero`: conservation of the Jacobi constant along unforced
  CRTBP trajectories away from the two primaries.
* `contDiffAt_crtbpDrift`, `coordHessianMatrix_crtbpDrift_pos_eq_zero`,
  `isHermitian_coordHessianMatrix_crtbpDrift`: `C²` regularity of the CRTBP drift on the
  nonsingular state domain and symmetry of its coordinate Hessian matrices.
* `earthMoonMassRatio`, `earthMoonDU`, `earthMoonTU`, `nrhoInitialState`, `nrhoTerminalState`,
  `nrhoInitialCovND`, `nrhoInitialState_nonsingular`, `nrhoTerminalState_nonsingular`,
  `nrhoInitialCovND_posDef`, `exists_crtbp_nrho_cs_instance`: Earth–Moon NRHO transfer parameters
  (Tables 1–2) and a non-vacuous 6-state, 3-input CRTBP covariance-steering instantiation.
* `fohControlInterp`, `empiricalMSE`, `integral_empiricalMSE_eq`,
  `prob_abs_empiricalMSE_sub_ge_le`: discrete-time FOH control interpolation, empirical Monte
  Carlo MSE estimator, exact unbiasedness, and Chebyshev concentration bound.

## Source correspondence

* Affine reference drift (`problem_formulation.tex`, lines 16–34, Eqs. 2–3):
  `affineLinearizedDrift`, `affineLinearizedOffset`, `affineLinearizedDrift_at_ref`,
  `affineLinearizedDrift_sub_eq`, `hasFDerivAt_affineLinearizedDrift`,
  `isGaussian_map_continuousAffine`.
* CRTBP equations of motion (`results.tex`, lines 4–24): `crtbpR1Sq`, `crtbpR2Sq`, `crtbpR1`,
  `crtbpR2`, `crtbpAccel`, `crtbpDrift`, `hasDerivAt_crtbpJacobiConstant_eq_zero`,
  `contDiffAt_crtbpDrift`, `isHermitian_coordHessianMatrix_crtbpDrift`.
* Reference transfer and test-case parameters (`results.tex`, Tables 1–2, lines 26–89):
  `earthMoonMassRatio`, `earthMoonDU`, `earthMoonTU`, `nrhoInitialState`, `nrhoTerminalState`,
  `nrhoInitialCovND`, `exists_crtbp_nrho_cs_instance`.
* Discrete Monte Carlo FOH control interpolation and empirical MSE (`results.tex`, lines 134–189):
  `fohControlInterp`, `empiricalMSE`, `integral_empiricalMSE_eq`,
  `prob_abs_empiricalMSE_sub_ge_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2607_16914

/-! ### Section 1: Affine Reference Dynamics and Gaussian Invariance -/

/-- Affine reference drift `fHat(x, u) = A x + B u + r` used for linearized covariance steering
(`problem_formulation.tex`, Eq. 2). -/
noncomputable def affineLinearizedDrift {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin x + B.toEuclideanLin u + r

theorem affineLinearizedDrift_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    affineLinearizedDrift A B r x u = A.toEuclideanLin x + B.toEuclideanLin u + r := rfl

/-- Affine linearization residual `r = f(mu, u) - A mu - B u` (`problem_formulation.tex`,
Eq. 3). -/
noncomputable def affineLinearizedOffset {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (mu : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  f mu u - A.toEuclideanLin mu - B.toEuclideanLin u

theorem affineLinearizedOffset_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (mu : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    affineLinearizedOffset f A B mu u = f mu u - A.toEuclideanLin mu - B.toEuclideanLin u := rfl

/-- Zero-order consistency of the affine reference drift at the reference state `x = mu`. -/
@[simp, grind =]
theorem affineLinearizedDrift_at_ref {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (mu : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    affineLinearizedDrift A B (affineLinearizedOffset f A B mu u) mu u = f mu u := by
  simp only [affineLinearizedDrift_def, affineLinearizedOffset_def]
  abel

/-- Nonlinear linearization error `f(x, u) - fHat(x, u)` equals the first-order Taylor remainder
`f(x, u) - f(mu, u) - A (x - mu)`. -/
theorem affineLinearizedDrift_sub_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (mu x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    f x u - affineLinearizedDrift A B (affineLinearizedOffset f A B mu u) x u =
      f x u - f mu u - A.toEuclideanLin (x - mu) := by
  simp only [affineLinearizedDrift_def, affineLinearizedOffset_def, map_sub]
  abel

/-- First-order consistency of the affine reference drift: its state Fréchet derivative at any
state `x` equals `Matrix.toEuclideanCLM A`. -/
theorem hasFDerivAt_affineLinearizedDrift {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y ↦ affineLinearizedDrift A B r y u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hfn : (fun y ↦ affineLinearizedDrift A B r y u) =
      fun y ↦ L y + (B.toEuclideanLin u + r) := by
    ext y
    simp only [affineLinearizedDrift_def, L, Matrix.toEuclideanCLM_apply]
    abel_nf
  rw [hfn]
  exact L.hasFDerivAt.add_const (B.toEuclideanLin u + r)

/-- Any continuous affine pushforward of a Gaussian probability measure remains Gaussian
(`problem_formulation.tex`, line 34). -/
theorem isGaussian_map_continuousAffine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} [IsGaussian μ] (f : E →ᴬ[ℝ] F) :
    IsGaussian (μ.map f) := by
  have hcomp : (f : E → F) = (fun y : F ↦ y + f 0) ∘ f.contLinear := by
    ext x
    have hd := congrFun (ContinuousAffineMap.decomp f) x
    simpa [Function.comp_apply, ContinuousAffineMap.coe_contLinear] using hd
  have hmeas : Measurable (fun y : F ↦ y + f 0) :=
    (continuous_id.add continuous_const).measurable
  rw [hcomp, ← Measure.map_map hmeas f.contLinear.continuous.measurable]
  infer_instance

/-! ### Section 2: Circular Restricted Three-Body Problem (CRTBP) Dynamics & Jacobi Integral -/

/-- Squared distance `r₁² = (x + μ)² + y² + z²` from the primary body in the synodic CRTBP
frame (`results.tex`, line 20). -/
def crtbpR1Sq (μ x y z : ℝ) : ℝ :=
  (x + μ) ^ 2 + y ^ 2 + z ^ 2

/-- Squared distance `r₂² = (x + μ - 1)² + y² + z²` from the secondary body in the synodic
CRTBP frame (`results.tex`, line 21). -/
def crtbpR2Sq (μ x y z : ℝ) : ℝ :=
  (x + μ - 1) ^ 2 + y ^ 2 + z ^ 2

/-- Distance `r₁ = √((x + μ)² + y² + z²)` from the primary body. -/
noncomputable def crtbpR1 (μ x y z : ℝ) : ℝ :=
  √(crtbpR1Sq μ x y z)

/-- Distance `r₂ = √((x + μ - 1)² + y² + z²)` from the secondary body. -/
noncomputable def crtbpR2 (μ x y z : ℝ) : ℝ :=
  √(crtbpR2Sq μ x y z)

theorem crtbpR1Sq_nonneg (μ x y z : ℝ) : 0 ≤ crtbpR1Sq μ x y z := by
  unfold crtbpR1Sq; positivity

theorem crtbpR2Sq_nonneg (μ x y z : ℝ) : 0 ≤ crtbpR2Sq μ x y z := by
  unfold crtbpR2Sq; positivity

theorem crtbpR1_nonneg (μ x y z : ℝ) : 0 ≤ crtbpR1 μ x y z :=
  Real.sqrt_nonneg _

theorem crtbpR2_nonneg (μ x y z : ℝ) : 0 ≤ crtbpR2 μ x y z :=
  Real.sqrt_nonneg _

@[simp]
theorem crtbpR1_sq (μ x y z : ℝ) : (crtbpR1 μ x y z) ^ 2 = crtbpR1Sq μ x y z :=
  Real.sq_sqrt (crtbpR1Sq_nonneg μ x y z)

@[simp]
theorem crtbpR2_sq (μ x y z : ℝ) : (crtbpR2 μ x y z) ^ 2 = crtbpR2Sq μ x y z :=
  Real.sq_sqrt (crtbpR2Sq_nonneg μ x y z)

/-- Effective pseudo-potential `Ω(x, y, z) = (1/2)(x² + y²) + (1 - μ)/r₁ + μ/r₂` in the synodic
CRTBP rotating frame. -/
noncomputable def crtbpPseudoPotential (μ x y z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) + (1 - μ) / crtbpR1 μ x y z + μ / crtbpR2 μ x y z

/-- Jacobi constant `C_J(s) = 2 Ω(x, y, z) - (vx² + vy² + vz²)` for a 6-state CRTBP vector
`s = (x, y, z, vx, vy, vz)`. -/
noncomputable def crtbpJacobiConstant (μ : ℝ) (s : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  2 * crtbpPseudoPotential μ (s 0) (s 1) (s 2) - (s 3 ^ 2 + s 4 ^ 2 + s 5 ^ 2)

/-- Natural CRTBP gravitational and Coriolis/centrifugal acceleration vector `(ẍ, ÿ, z̈)`
(`results.tex`, lines 6–15). -/
noncomputable def crtbpAccel (μ : ℝ) (s : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
    let x := s 0; let y := s 1; let z := s 2; let vx := s 3; let vy := s 4
    let r1 := crtbpR1 μ x y z
    let r2 := crtbpR2 μ x y z
    match i with
    | 0 => 2 * vy + x - (1 - μ) * (x + μ) / r1 ^ 3 - μ * (x + μ - 1) / r2 ^ 3
    | 1 => -2 * vx + y - (1 - μ) * y / r1 ^ 3 - μ * y / r2 ^ 3
    | 2 => -(1 - μ) * z / r1 ^ 3 - μ * z / r2 ^ 3

/-- Constant `6 × 3` thrust-acceleration input matrix `B = [0; I₃]` for the 6-state CRTBP. -/
def crtbpControlMat : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 3 then 1 else 0

/-- Controlled 6-state CRTBP drift vector field `f(s, u)` on `EuclideanSpace ℝ (Fin 6)` with
specific thrust acceleration `u : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def crtbpDrift (μ : ℝ) (s : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i ↦
    match i with
    | 0 => s 3
    | 1 => s 4
    | 2 => s 5
    | 3 => crtbpAccel μ s 0 + u 0
    | 4 => crtbpAccel μ s 1 + u 1
    | 5 => crtbpAccel μ s 2 + u 2

private lemma hasDerivAt_inv_crtbpR1 {x y z vx vy vz : ℝ → ℝ} {t μ : ℝ}
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t) (hz : HasDerivAt z (vz t) t)
    (hr1 : 0 < crtbpR1 μ (x t) (y t) (z t)) :
    HasDerivAt (fun τ ↦ (crtbpR1 μ (x τ) (y τ) (z τ))⁻¹)
      (-((x t + μ) * vx t + y t * vy t + z t * vz t) /
        (crtbpR1 μ (x t) (y t) (z t)) ^ 3) t := by
  have hsq : HasDerivAt (fun τ ↦ crtbpR1Sq μ (x τ) (y τ) (z τ))
      (2 * ((x t + μ) * vx t + y t * vy t + z t * vz t)) t := by
    have h1 : HasDerivAt (fun τ ↦ (x τ + μ) ^ 2) (2 * (x t + μ) * vx t) t :=
      ((hx.add_const μ).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ (y τ) ^ 2) (2 * y t * vy t) t :=
      (hy.pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun τ ↦ (z τ) ^ 2) (2 * z t * vz t) t :=
      (hz.pow 2).congr_deriv (by ring)
    refine ((h1.add h2).add h3).congr_deriv ?_
    ring
  have hsq_pos : 0 < crtbpR1Sq μ (x t) (y t) (z t) := by
    have h := sq_pos_of_pos hr1
    rwa [crtbpR1_sq] at h
  have hr : HasDerivAt (fun τ ↦ crtbpR1 μ (x τ) (y τ) (z τ))
      (((x t + μ) * vx t + y t * vy t + z t * vz t) / crtbpR1 μ (x t) (y t) (z t)) t := by
    refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp t hsq).congr_deriv ?_
    rw [show √(crtbpR1Sq μ (x t) (y t) (z t)) = crtbpR1 μ (x t) (y t) (z t) from rfl]
    field_simp [hr1.ne']
  refine ((hasDerivAt_inv hr1.ne').comp t hr).congr_deriv ?_
  field_simp [hr1.ne']

private lemma hasDerivAt_inv_crtbpR2 {x y z vx vy vz : ℝ → ℝ} {t μ : ℝ}
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t) (hz : HasDerivAt z (vz t) t)
    (hr2 : 0 < crtbpR2 μ (x t) (y t) (z t)) :
    HasDerivAt (fun τ ↦ (crtbpR2 μ (x τ) (y τ) (z τ))⁻¹)
      (-((x t + μ - 1) * vx t + y t * vy t + z t * vz t) /
        (crtbpR2 μ (x t) (y t) (z t)) ^ 3) t := by
  have hsq : HasDerivAt (fun τ ↦ crtbpR2Sq μ (x τ) (y τ) (z τ))
      (2 * ((x t + μ - 1) * vx t + y t * vy t + z t * vz t)) t := by
    have h1 : HasDerivAt (fun τ ↦ (x τ + μ - 1) ^ 2) (2 * (x t + μ - 1) * vx t) t :=
      (((hx.add_const μ).sub_const 1).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ (y τ) ^ 2) (2 * y t * vy t) t :=
      (hy.pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun τ ↦ (z τ) ^ 2) (2 * z t * vz t) t :=
      (hz.pow 2).congr_deriv (by ring)
    refine ((h1.add h2).add h3).congr_deriv ?_
    ring
  have hsq_pos : 0 < crtbpR2Sq μ (x t) (y t) (z t) := by
    have h := sq_pos_of_pos hr2
    rwa [crtbpR2_sq] at h
  have hr : HasDerivAt (fun τ ↦ crtbpR2 μ (x τ) (y τ) (z τ))
      (((x t + μ - 1) * vx t + y t * vy t + z t * vz t) / crtbpR2 μ (x t) (y t) (z t)) t := by
    refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp t hsq).congr_deriv ?_
    rw [show √(crtbpR2Sq μ (x t) (y t) (z t)) = crtbpR2 μ (x t) (y t) (z t) from rfl]
    field_simp [hr2.ne']
  refine ((hasDerivAt_inv hr2.ne').comp t hr).congr_deriv ?_
  field_simp [hr2.ne']

/-- **Conservation of the Jacobi constant**: along any unforced CRTBP trajectory `γ` away from
the two primaries (`0 < r₁` and `0 < r₂`), the time derivative of `crtbpJacobiConstant μ (γ t)`
vanishes identically. -/
theorem hasDerivAt_crtbpJacobiConstant_eq_zero {μ t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hγ : HasDerivAt γ (crtbpDrift μ (γ t) 0) t)
    (hr1 : 0 < crtbpR1 μ (γ t 0) (γ t 1) (γ t 2))
    (hr2 : 0 < crtbpR2 μ (γ t 0) (γ t 1) (γ t 2)) :
    HasDerivAt (fun τ ↦ crtbpJacobiConstant μ (γ τ)) 0 t := by
  have hc : ∀ i : Fin 6, HasDerivAt (fun τ ↦ γ τ i) (crtbpDrift μ (γ t) 0 i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
  have hx : HasDerivAt (fun τ ↦ γ τ 0) (γ t 3) t := hc 0
  have hy : HasDerivAt (fun τ ↦ γ τ 1) (γ t 4) t := hc 1
  have hz : HasDerivAt (fun τ ↦ γ τ 2) (γ t 5) t := hc 2
  have hvx : HasDerivAt (fun τ ↦ γ τ 3) (crtbpAccel μ (γ t) 0) t := by
    simpa [crtbpDrift] using hc 3
  have hvy : HasDerivAt (fun τ ↦ γ τ 4) (crtbpAccel μ (γ t) 1) t := by
    simpa [crtbpDrift] using hc 4
  have hvz : HasDerivAt (fun τ ↦ γ τ 5) (crtbpAccel μ (γ t) 2) t := by
    simpa [crtbpDrift] using hc 5
  have hcent : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ((γ τ 0) ^ 2 + (γ τ 1) ^ 2))
      (γ t 0 * γ t 3 + γ t 1 * γ t 4) t := by
    have h0 := hx.pow 2
    have h1 := hy.pow 2
    refine ((h0.add h1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hpot1 := (hasDerivAt_inv_crtbpR1
    (x := fun τ ↦ γ τ 0) (y := fun τ ↦ γ τ 1) (z := fun τ ↦ γ τ 2)
    (vx := fun τ ↦ γ τ 3) (vy := fun τ ↦ γ τ 4) (vz := fun τ ↦ γ τ 5)
    hx hy hz hr1).const_mul (1 - μ)
  have hpot2 := (hasDerivAt_inv_crtbpR2
    (x := fun τ ↦ γ τ 0) (y := fun τ ↦ γ τ 1) (z := fun τ ↦ γ τ 2)
    (vx := fun τ ↦ γ τ 3) (vy := fun τ ↦ γ τ 4) (vz := fun τ ↦ γ τ 5)
    hx hy hz hr2).const_mul μ
  have hkin : HasDerivAt (fun τ ↦ (γ τ 3) ^ 2 + (γ τ 4) ^ 2 + (γ τ 5) ^ 2)
      (2 * (γ t 3 * crtbpAccel μ (γ t) 0 + γ t 4 * crtbpAccel μ (γ t) 1 +
        γ t 5 * crtbpAccel μ (γ t) 2)) t := by
    have h3 := hvx.pow 2
    have h4 := hvy.pow 2
    have h5 := hvz.pow 2
    refine ((h3.add h4).add h5).congr_deriv ?_
    ring
  have hfull := (((hcent.add hpot1).add hpot2).const_mul (2 : ℝ)).sub hkin
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp only [crtbpJacobiConstant, crtbpPseudoPotential, div_eq_mul_inv, Pi.add_apply,
      Pi.sub_apply]
  · simp only [crtbpAccel, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    have hr1' : crtbpR1 μ (γ t 0) (γ t 1) (γ t 2) ≠ 0 := hr1.ne'
    have hr2' : crtbpR2 μ (γ t 0) (γ t 1) (γ t 2) ≠ 0 := hr2.ne'
    field_simp [hr1', hr2']
    ring

/-- The CRTBP drift vector field `s ↦ crtbpDrift μ s u` is `C²` smooth at every state `s` away
from the primary and secondary bodies (`0 < r₁` and `0 < r₂`). -/
theorem contDiffAt_crtbpDrift (μ : ℝ) (s : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 3))
    (hr1 : 0 < crtbpR1 μ (s 0) (s 1) (s 2))
    (hr2 : 0 < crtbpR2 μ (s 0) (s 1) (s 2)) :
    ContDiffAt ℝ 2 (fun x ↦ crtbpDrift μ x u) s := by
  have hc : ∀ i : Fin 6, ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) s := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hsq1_pos : 0 < crtbpR1Sq μ (s 0) (s 1) (s 2) := by
    have h := sq_pos_of_pos hr1; rwa [crtbpR1_sq] at h
  have hsq2_pos : 0 < crtbpR2Sq μ (s 0) (s 1) (s 2) := by
    have h := sq_pos_of_pos hr2; rwa [crtbpR2_sq] at h
  have hsq1 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ crtbpR1Sq μ (x 0) (x 1) (x 2)) s :=
    ((((hc 0).add (contDiffAt_const (c := μ))).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hsq2 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ crtbpR2Sq μ (x 0) (x 1) (x 2)) s :=
    (((((hc 0).add (contDiffAt_const (c := μ))).sub (contDiffAt_const (c := (1 : ℝ)))).pow 2).add
      ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hr1_cd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ crtbpR1 μ (x 0) (x 1) (x 2)) s :=
    (ContDiffAt.sqrt hsq1 hsq1_pos.ne')
  have hr2_cd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ crtbpR2 μ (x 0) (x 1) (x 2)) s :=
    (ContDiffAt.sqrt hsq2 hsq2_pos.ne')
  have hr1_pow_ne : (crtbpR1 μ (s 0) (s 1) (s 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hr1.ne'
  have hr2_pow_ne : (crtbpR2 μ (s 0) (s 1) (s 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hr2.ne'
  have hcomp : ∀ i : Fin 6, ContDiffAt ℝ 2 (fun x ↦ crtbpDrift μ x u i) s := by
    intro i
    fin_cases i
    · simpa [crtbpDrift] using hc 3
    · simpa [crtbpDrift] using hc 4
    · simpa [crtbpDrift] using hc 5
    · simp only [crtbpDrift, crtbpAccel, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      refine ((((((contDiffAt_const.mul (hc 4)).add (hc 0)).sub
        ((contDiffAt_const.mul ((hc 0).add contDiffAt_const)).div (hr1_cd.pow 3) hr1_pow_ne)).sub
        ((contDiffAt_const.mul (((hc 0).add contDiffAt_const).sub contDiffAt_const)).div
          (hr2_cd.pow 3) hr2_pow_ne)).add contDiffAt_const))
    · simp only [crtbpDrift, crtbpAccel, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      refine (((((contDiffAt_const.mul (hc 3)).add (hc 1)).sub
        ((contDiffAt_const.mul (hc 1)).div (hr1_cd.pow 3) hr1_pow_ne)).sub
        ((contDiffAt_const.mul (hc 1)).div (hr2_cd.pow 3) hr2_pow_ne)).add contDiffAt_const)
    · simp only [crtbpDrift, crtbpAccel, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      refine ((((contDiffAt_const.mul (hc 2)).div (hr1_cd.pow 3) hr1_pow_ne).sub
        ((contDiffAt_const.mul (hc 2)).div (hr2_cd.pow 3) hr2_pow_ne)).add contDiffAt_const)
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.contDiff.contDiffAt.comp s
    (contDiffAt_pi.mpr fun i ↦ hcomp i)

/-- The three kinematic coordinate Hessians (`i ∈ {0, 1, 2}`) of the CRTBP drift vanish
identically because position derivatives equal velocities linearly. -/
theorem coordHessianMatrix_crtbpDrift_pos_eq_zero (μ : ℝ)
    (s : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 3))
    {i : Fin 6} (hi : i.val < 3) :
    coordHessianMatrix (fun x ↦ crtbpDrift μ x u) s i = 0 := by
  ext j k
  have hlin : ∀ m : Fin 6, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 6) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 6) ↦ z m) y (EuclideanSpace.single k 1)) s
      (EuclideanSpace.single j 1) = 0 := by
    intro m
    have hc : (fun y : EuclideanSpace ℝ (Fin 6) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 6) ↦ z m) y (EuclideanSpace.single k 1)) =
        fun _ ↦ EuclideanSpace.single k (1 : ℝ) m := by
      ext y
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) m) y (EuclideanSpace.single k 1) = _
      rw [ContinuousLinearMap.fderiv]
      rfl
    simp [hc]
  fin_cases i <;> simp at hi
  · simpa [coordHessianMatrix_apply, crtbpDrift] using hlin 3
  · simpa [coordHessianMatrix_apply, crtbpDrift] using hlin 4
  · simpa [coordHessianMatrix_apply, crtbpDrift] using hlin 5

/-- Every coordinate Hessian matrix `coordHessianMatrix (fun x ↦ crtbpDrift μ x u) s i` is
symmetric (`IsHermitian`) at any state `s` away from the two primaries, satisfying the
symmetry hypothesis of `klRateSurrogate_secondOrder_eq`. -/
theorem isHermitian_coordHessianMatrix_crtbpDrift (μ : ℝ)
    (s : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 3))
    (hr1 : 0 < crtbpR1 μ (s 0) (s 1) (s 2))
    (hr2 : 0 < crtbpR2 μ (s 0) (s 1) (s 2)) (i : Fin 6) :
    (coordHessianMatrix (fun x ↦ crtbpDrift μ x u) s i).IsHermitian := by
  have hcd := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp s
    (contDiffAt_crtbpDrift μ s u hr1 hr2)
  exact isHermitian_coordHessianMatrix hcd

/-! ### Section 3: Earth–Moon NRHO Transfer Parameters & CRTBP Covariance-Steering Witness -/

/-- Earth–Moon CRTBP mass ratio `μ = 1.215058560962404 × 10⁻²` (`results.tex`, line 46). -/
def earthMoonMassRatio : ℝ := 1.215058560962404e-2

/-- Earth–Moon characteristic distance unit `DU = 389703.0` km (`results.tex`, line 46). -/
def earthMoonDU : ℝ := 389703.0

/-- Earth–Moon characteristic time unit `TU = 382981.0` s (`results.tex`, line 46). -/
def earthMoonTU : ℝ := 382981.0

/-- Initial NRHO reference state `x₁*` in `[DU, DU/TU]` (`results.tex`, Table 1). -/
noncomputable def nrhoInitialState : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![1.0682401667504136, 0.0, -2.0127217384604126e-1,
      0.0, -1.8366091421944192e-1, 0.0]

/-- Terminal NRHO reference state `x_N*` in `[DU, DU/TU]` (`results.tex`, Table 1). -/
noncomputable def nrhoTerminalState : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![1.1221016015401843, 0.0, -1.8496190168752416e-1,
      0.0, -2.2509936715835580e-1, 0.0]

/-- Nondimensional initial (and Case #1 terminal) state covariance matrix `P₁*` corresponding to
`400.0` km per-axis position RMS and `4.0 × 10⁻³` km/s per-axis velocity RMS (`results.tex`,
Table 2). -/
noncomputable def nrhoInitialCovND : Matrix (Fin 6) (Fin 6) ℝ :=
  let posVar := (400.0 / earthMoonDU) ^ 2
  let velVar := (4.0e-3 * earthMoonTU / earthMoonDU) ^ 2
  Matrix.diagonal ![posVar, posVar, posVar, velVar, velVar, velVar]

/-- Nondimensional per-axis process noise intensity `σ_nd` corresponding to
`σ = 1 × 10⁻⁶` km/s^{3/2} (`results.tex`, Table 2). -/
noncomputable def nrhoProcessNoiseND : ℝ :=
  1.0e-6 * earthMoonTU * √earthMoonTU / earthMoonDU

/-- The initial Earth–Moon NRHO reference state lies strictly away from both primary bodies. -/
theorem nrhoInitialState_nonsingular :
    0 < crtbpR1 earthMoonMassRatio (nrhoInitialState 0) (nrhoInitialState 1)
        (nrhoInitialState 2) ∧
    0 < crtbpR2 earthMoonMassRatio (nrhoInitialState 0) (nrhoInitialState 1)
        (nrhoInitialState 2) := by
  refine ⟨Real.sqrt_pos.mpr ?_, Real.sqrt_pos.mpr ?_⟩
  · simp only [crtbpR1Sq, nrhoInitialState, earthMoonMassRatio, WithLp.equiv_symm_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [crtbpR2Sq, nrhoInitialState, earthMoonMassRatio, WithLp.equiv_symm_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- The terminal Earth–Moon NRHO reference state lies strictly away from both primary bodies. -/
theorem nrhoTerminalState_nonsingular :
    0 < crtbpR1 earthMoonMassRatio (nrhoTerminalState 0) (nrhoTerminalState 1)
        (nrhoTerminalState 2) ∧
    0 < crtbpR2 earthMoonMassRatio (nrhoTerminalState 0) (nrhoTerminalState 1)
        (nrhoTerminalState 2) := by
  refine ⟨Real.sqrt_pos.mpr ?_, Real.sqrt_pos.mpr ?_⟩
  · simp only [crtbpR1Sq, nrhoTerminalState, earthMoonMassRatio, WithLp.equiv_symm_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [crtbpR2Sq, nrhoTerminalState, earthMoonMassRatio, WithLp.equiv_symm_apply,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Positive definiteness of the nondimensional NRHO initial covariance matrix
`nrhoInitialCovND`. -/
theorem nrhoInitialCovND_posDef : nrhoInitialCovND.PosDef := by
  unfold nrhoInitialCovND
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> dsimp [earthMoonDU, earthMoonTU] <;> positivity

/-- Concrete 6-state, 3-input Earth–Moon CRTBP nonlinear covariance-steering instantiation:
constructs `EntropyConstrainedCSProblem 6 3 2` and `MSEConstrainedCSProblem 6 3 2` using the actual
Earth–Moon mass ratio, NRHO initial covariance `nrhoInitialCovND`, nondimensional process noise
`nrhoProcessNoiseND`, and analytical CRTBP coordinate Hessians at `nrhoInitialState`, proving
symmetric Hessians, positive-definite covariance, and nonnegative closed-form entropy rate. -/
theorem exists_crtbp_nrho_cs_instance :
    ∃ (prob1 : EntropyConstrainedCSProblem 6 3 2) (prob2 : MSEConstrainedCSProblem 6 3 2),
      prob1.P_init = nrhoInitialCovND ∧
      prob1.P_init.PosDef ∧
      prob1.σ = nrhoProcessNoiseND ∧
      0 < prob1.σ ∧
      (∀ (k : Fin 1) (i : Fin 6), (prob1.H k i).IsHermitian) ∧
      (∀ k : Fin 1, 0 ≤ klRateGaussianClosedForm prob1.σ (prob1.H k) prob1.P_init) ∧
      prob2.P_init = nrhoInitialCovND ∧
      prob2.mseMax = 1.0e-4 := by
  let H0 : Fin 6 → Matrix (Fin 6) (Fin 6) ℝ :=
    coordHessianMatrix (fun x ↦ crtbpDrift earthMoonMassRatio x 0) nrhoInitialState
  have hH0 : ∀ i : Fin 6, (H0 i).IsHermitian :=
    isHermitian_coordHessianMatrix_crtbpDrift earthMoonMassRatio nrhoInitialState 0
      nrhoInitialState_nonsingular.1 nrhoInitialState_nonsingular.2
  have hσ_pos : 0 < nrhoProcessNoiseND := by
    unfold nrhoProcessNoiseND earthMoonTU earthMoonDU
    positivity
  let prob1 : EntropyConstrainedCSProblem 6 3 2 :=
    { A := fun _ ↦ 1
      B_minus := fun _ ↦ crtbpControlMat
      B_plus := fun _ ↦ crtbpControlMat
      D := fun _ ↦ nrhoInitialCovND
      dt := fun _ ↦ 0.05
      P_init := nrhoInitialCovND
      P_term := nrhoInitialCovND
      σ := nrhoProcessNoiseND
      H := fun _ ↦ H0
      R_ub_max := 1.0 }
  let prob2 : MSEConstrainedCSProblem 6 3 2 :=
    { A := fun _ ↦ 1
      B_minus := fun _ ↦ crtbpControlMat
      B_plus := fun _ ↦ crtbpControlMat
      D := fun _ ↦ nrhoInitialCovND
      dt := fun _ ↦ 0.05
      P_init := nrhoInitialCovND
      σ := nrhoProcessNoiseND
      H := fun _ ↦ H0
      mseMax := 1.0e-4 }
  refine ⟨prob1, prob2, rfl, nrhoInitialCovND_posDef, rfl, hσ_pos, fun _ ↦ hH0, fun _ ↦ ?_,
    rfl, rfl⟩
  exact klRateGaussianClosedForm_nonneg prob1.σ hH0 nrhoInitialCovND_posDef.posSemidef

/-! ### Section 4: FOH Control Interpolation and Empirical Monte Carlo MSE Estimator -/

/-- Continuous-time First-Order Hold (FOH) control interpolation
`u(t) = ((t_{k+1} - t)/(t_{k+1} - t_k)) u_k + ((t - t_k)/(t_{k+1} - t_k)) u_{k+1}`
(`results.tex`, line 149). -/
noncomputable def fohControlInterp {m : ℕ} (t0 t1 t : ℝ)
    (u0 u1 : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  fohWeightMinus t0 t1 t • u0 + fohWeightPlus t0 t1 t • u1

theorem fohControlInterp_def {m : ℕ} (t0 t1 t : ℝ)
    (u0 u1 : EuclideanSpace ℝ (Fin m)) :
    fohControlInterp t0 t1 t u0 u1 =
      fohWeightMinus t0 t1 t • u0 + fohWeightPlus t0 t1 t • u1 := rfl

@[simp]
theorem fohControlInterp_left {m : ℕ} {t0 t1 : ℝ} (ht : t0 ≠ t1)
    (u0 u1 : EuclideanSpace ℝ (Fin m)) :
    fohControlInterp t0 t1 t0 u0 u1 = u0 := by
  simp [fohControlInterp_def, ht]

@[simp]
theorem fohControlInterp_right {m : ℕ} {t0 t1 : ℝ} (ht : t0 ≠ t1)
    (u0 u1 : EuclideanSpace ℝ (Fin m)) :
    fohControlInterp t0 t1 t1 u0 u1 = u1 := by
  simp [fohControlInterp_def, ht]

/-- Empirical Monte Carlo Mean Squared Error estimator
`\widehat{\mathrm{MSE}}_k = (1 / N_{\mathrm{trial}}) ∑_{i=1}^{N_{\mathrm{trial}}} ‖x_k^i - x_k*‖₂²`
(`results.tex`, line 186). -/
noncomputable def empiricalMSE {n : ℕ} (N_trial : ℕ)
    (samples : Fin N_trial → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N_trial : ℝ)⁻¹ * ∑ i : Fin N_trial, ‖samples i - xStar‖ ^ 2

theorem empiricalMSE_def {n : ℕ} (N_trial : ℕ)
    (samples : Fin N_trial → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    empiricalMSE N_trial samples xStar =
      (N_trial : ℝ)⁻¹ * ∑ i : Fin N_trial, ‖samples i - xStar‖ ^ 2 := rfl

/-- Nonnegativity of `empiricalMSE`. -/
theorem empiricalMSE_nonneg {n : ℕ} (N_trial : ℕ)
    (samples : Fin N_trial → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    0 ≤ empiricalMSE N_trial samples xStar := by
  rw [empiricalMSE_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For `0 < N_trial`, `empiricalMSE` vanishes if and only if every Monte Carlo sample equals
`xStar`. -/
theorem empiricalMSE_eq_zero_iff {n : ℕ} {N_trial : ℕ} (hN : 0 < N_trial)
    (samples : Fin N_trial → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    empiricalMSE N_trial samples xStar = 0 ↔ ∀ i : Fin N_trial, samples i = xStar := by
  rw [empiricalMSE_def, mul_eq_zero]
  have hinv : (N_trial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  simp only [hinv, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- **Unbiasedness of the empirical Monte Carlo MSE**: for `0 < N_trial` and identically
distributed square-integrable Monte Carlo sample trajectories `X : Fin N_trial → Ω →
EuclideanSpace ℝ (Fin n)` with common law `π_k`, the expectation of `empiricalMSE` equals the
true delivery mean squared error `∫ x, ‖x - xStar‖² ∂π_k`. -/
theorem integral_empiricalMSE_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {n N_trial : ℕ} (hN : 0 < N_trial)
    (X : Fin N_trial → Ω → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hX_int : ∀ i : Fin N_trial, Integrable (fun ω ↦ ‖X i ω - xStar‖ ^ 2) (μ : Measure Ω))
    (hX_eq : ∀ i j : Fin N_trial,
      ∫ ω, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) =
        ∫ ω, ‖X j ω - xStar‖ ^ 2 ∂(μ : Measure Ω)) :
    ∫ ω, empiricalMSE N_trial (fun i ↦ X i ω) xStar ∂(μ : Measure Ω) =
      ∫ ω, ‖X ⟨0, hN⟩ ω - xStar‖ ^ 2 ∂(μ : Measure Ω) := by
  simp only [empiricalMSE_def, integral_const_mul]
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin N_trial, ‖X i ω - xStar‖ ^ 2) (μ : Measure Ω) ∧
      ∫ ω, ∑ i : Fin N_trial, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) =
        ∑ i : Fin N_trial, ∫ ω, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) := by
    classical
    have h_aux : ∀ s : Finset (Fin N_trial),
        Integrable (fun ω ↦ ∑ i ∈ s, ‖X i ω - xStar‖ ^ 2) (μ : Measure Ω) ∧
          ∫ ω, ∑ i ∈ s, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) =
            ∑ i ∈ s, ∫ ω, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hX_int a).add ih.1, by rw [integral_add (hX_int a) ih.1, ih.2]⟩
    exact h_aux Finset.univ
  rw [hint_sum.2]
  have hsum : ∑ i : Fin N_trial, ∫ ω, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) =
      (N_trial : ℝ) * ∫ ω, ‖X ⟨0, hN⟩ ω - xStar‖ ^ 2 ∂(μ : Measure Ω) := by
    simp only [hX_eq _ ⟨0, hN⟩, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- **Chebyshev concentration of the empirical Monte Carlo MSE**: for `0 < N_trial` independent
identically distributed samples with common delivery MSE `m` and squared-error variance `V`,
`ℙ(|empiricalMSE - m| ≥ δ) ≤ V / (N_trial * δ²)`. -/
theorem prob_abs_empiricalMSE_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {n N_trial : ℕ} (hN : 0 < N_trial)
    (X : Fin N_trial → Ω → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hIndep : iIndepFun (fun i ω ↦ ‖X i ω - xStar‖ ^ 2) (μ : Measure Ω))
    (hMemLp : ∀ i : Fin N_trial, MemLp (fun ω ↦ ‖X i ω - xStar‖ ^ 2) 2 (μ : Measure Ω))
    (hMean_eq : ∀ i : Fin N_trial,
      ∫ ω, ‖X i ω - xStar‖ ^ 2 ∂(μ : Measure Ω) =
        ∫ ω, ‖X ⟨0, hN⟩ ω - xStar‖ ^ 2 ∂(μ : Measure Ω))
    (hVar_eq : ∀ i : Fin N_trial,
      variance (fun ω ↦ ‖X i ω - xStar‖ ^ 2) (μ : Measure Ω) =
        variance (fun ω ↦ ‖X ⟨0, hN⟩ ω - xStar‖ ^ 2) (μ : Measure Ω))
    {δ : ℝ} (hδ : 0 < δ) :
    (μ : Measure Ω).real
        {ω | δ ≤ |empiricalMSE N_trial (fun i ↦ X i ω) xStar -
          ∫ ω', ‖X ⟨0, hN⟩ ω' - xStar‖ ^ 2 ∂(μ : Measure Ω)|} ≤
      variance (fun ω ↦ ‖X ⟨0, hN⟩ ω - xStar‖ ^ 2) (μ : Measure Ω) /
        ((N_trial : ℝ) * δ ^ 2) := by
  let Y : Fin N_trial → Ω → ℝ := fun i ω ↦ ‖X i ω - xStar‖ ^ 2
  let m : ℝ := ∫ ω', Y ⟨0, hN⟩ ω' ∂(μ : Measure Ω)
  let V : ℝ := variance (Y ⟨0, hN⟩) (μ : Measure Ω)
  have hN_pos : (0 : ℝ) < N_trial := Nat.cast_pos.mpr hN
  have hN_ne : (N_trial : ℝ) ≠ 0 := hN_pos.ne'
  have hAvg_memLp :
      MemLp (fun ω ↦ empiricalMSE N_trial (fun i ↦ X i ω) xStar) 2 (μ : Measure Ω) := by
    have hsum : MemLp (∑ i : Fin N_trial, Y i) 2 (μ : Measure Ω) := by
      classical
      induction (Finset.univ : Finset (Fin N_trial)) using Finset.induction with
      | empty => simp [MemLp.zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hMemLp a).add ih
    have hsmul : (fun ω ↦ empiricalMSE N_trial (fun i ↦ X i ω) xStar) =
        (N_trial : ℝ)⁻¹ • ∑ i : Fin N_trial, Y i := by
      ext ω
      simp [empiricalMSE_def, Y, Finset.sum_apply, smul_eq_mul]
    rw [hsmul]
    exact hsum.const_smul (N_trial : ℝ)⁻¹
  have hAvg_mean : ∫ ω, empiricalMSE N_trial (fun i ↦ X i ω) xStar ∂(μ : Measure Ω) = m :=
    integral_empiricalMSE_eq μ hN X xStar (fun i ↦ (hMemLp i).integrable one_le_two)
      (fun i j ↦ (hMean_eq i).trans (hMean_eq j).symm)
  have hVar_sum : variance (∑ i ∈ Finset.univ, Y i) (μ : Measure Ω) =
      ∑ i ∈ Finset.univ, variance (Y i) (μ : Measure Ω) :=
    IndepFun.variance_sum (fun i _ ↦ hMemLp i) fun i _ j _ hij ↦ hIndep.indepFun hij
  have hAvg_var : variance (fun ω ↦ empiricalMSE N_trial (fun i ↦ X i ω) xStar) (μ : Measure Ω) =
      V / (N_trial : ℝ) := by
    have heq : (fun ω ↦ empiricalMSE N_trial (fun i ↦ X i ω) xStar) =
        fun ω ↦ (N_trial : ℝ)⁻¹ * (∑ i ∈ Finset.univ, Y i) ω := by
      ext ω; simp [empiricalMSE_def, Y, Finset.sum_apply]
    rw [heq, variance_const_mul, hVar_sum]
    have hsumV : ∑ i ∈ Finset.univ, variance (Y i) (μ : Measure Ω) = (N_trial : ℝ) * V := by
      simp only [Y, V, hVar_eq _, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsumV]
    field_simp [hN_ne]
  have hCheb := meas_ge_le_variance_div_sq hAvg_memLp hδ
  rw [hAvg_mean, hAvg_var, div_div] at hCheb
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) hCheb

end Papers.arxiv_2607_16914
