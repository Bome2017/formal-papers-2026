module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2609_02259.DistanceAndCoverage
public import Papers.arxiv_2609_02259.GroebnerBasis

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Benchmarks, High-Degree Diagnostics, and CFD Tangent Frame on the Torus

This module formalizes the analytical benchmark suite (Section 4), high-degree conditioning and
sensitivity diagnostics (Section 4.3), and Computational Fluid Dynamics (CFD) orthonormal tangent
lifting and error dominance estimates (Section 5) on the embedded torus $\mathcal{T}_{R,r}$.

## Main declarations

* `Papers.arxiv_2609_02259.benchFun1`–`Papers.arxiv_2609_02259.benchFun15`,
  `Papers.arxiv_2609_02259.contDiff_benchFun13_torusParamLift`,
  `Papers.arxiv_2609_02259.contDiff_comp_torusParamLift`,
  `Papers.arxiv_2609_02259.torusPolySpace_mono`,
  `Papers.arxiv_2609_02259.benchFun1_reproduce`–`Papers.arxiv_2609_02259.benchFun4_reproduce`:
  the 15 analytical test functions $f_1, \dots, f_{15}$, $C^\infty$ smoothness of the periodic
  lift of $f_{13}$ and of smooth ambient pullbacks, and exact CSMS reproduction of
  $f_1, \dots, f_4$.
* `Papers.arxiv_2609_02259.haltonParam`, `Papers.arxiv_2609_02259.haltonTorusNode`,
  `Papers.arxiv_2609_02259.haltonNodeFinset`,
  `Papers.arxiv_2609_02259.radicalInverse_injective`,
  `Papers.arxiv_2609_02259.haltonTorusNode_injective`,
  `Papers.arxiv_2609_02259.card_haltonNodeFinset`,
  `Papers.arxiv_2609_02259.haltonNodeFinset_mono`,
  `Papers.arxiv_2609_02259.haltonParam_eq_two_pi_mul_haltonSeq`,
  `Papers.arxiv_2609_02259.exists_starDiscrepancy_haltonParam_le`,
  `Papers.arxiv_2609_02259.isUniformlyDistributed_haltonParam`:
  2D Halton nodes with bases $2$ and $3$, injectivity, cardinality $N$, nestedness,
  $O((\log N)^2 / N)$ star discrepancy bound, and uniform distribution in $[0, 1)^2$.
* `Papers.arxiv_2609_02259.torusPartialTheta`, `Papers.arxiv_2609_02259.torusPartialPhi`,
  `Papers.arxiv_2609_02259.norm_torusPartialTheta_cross_torusPartialPhi`:
  surface area element Jacobian $\|\partial_\theta \Phi \times \partial_\varphi \Phi\| =
  r(R + r\cos\theta)$.
* `Papers.arxiv_2609_02259.maxPointwiseErr`, `Papers.arxiv_2609_02259.meanPointwiseErr`,
  `Papers.arxiv_2609_02259.rmsPointwiseErr`,
  `Papers.arxiv_2609_02259.meanPointwiseErr_le_rmsPointwiseErr`,
  `Papers.arxiv_2609_02259.rmsPointwiseErr_le_maxPointwiseErr`:
  error indicators $E_{\max}, E_{\mathrm{mean}}, E_{\mathrm{RMS}}$ and ordering inequalities.
* `Papers.arxiv_2609_02259.stencilCenter`, `Papers.arxiv_2609_02259.stencilScale`,
  `Papers.arxiv_2609_02259.linftyVecNorm`, `Papers.arxiv_2609_02259.linftyMatNorm`,
  `Papers.arxiv_2609_02259.luFactResidual`, `Papers.arxiv_2609_02259.normwiseBackwardErr`,
  `Papers.arxiv_2609_02259.sampledLebesgueFactor`,
  `Papers.arxiv_2609_02259.observedAmpFactor`,
  `Papers.arxiv_2609_02259.observedAmpFactor_le_sampledLebesgueFactor`:
  Section 4.3 conditioning diagnostics and local perturbation amplification bound
  $\mathcal{A}_j(\boldsymbol{\eta}) \le \widehat{\lambda}_j$.
* `Papers.arxiv_2609_02259.cfdParam`, `Papers.arxiv_2609_02259.cfdTangentAlpha`,
  `Papers.arxiv_2609_02259.cfdTangentBeta`, `Papers.arxiv_2609_02259.orthonormal_cfdFrame`,
  `Papers.arxiv_2609_02259.cfdVectorField`, `Papers.arxiv_2609_02259.norm_cfdVectorField`,
  `Papers.arxiv_2609_02259.abs_norm_sub_norm_le_cfd`,
  `Papers.arxiv_2609_02259.maxErr_cfdMag_le_vec`,
  `Papers.arxiv_2609_02259.meanErr_cfdMag_le_vec`,
  `Papers.arxiv_2609_02259.rmsErr_cfdMag_le_vec`:
  Section 5 toroidal CFD parametrization ($R = 3, r = 1$), orthonormal tangent frame, tangent
  velocity lifting, and magnitude error dominance.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:numerics}`, `\label{sec:cfd}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function
open scoped BigOperators Matrix NNReal RealInnerProductSpace

/-! ### 1. Analytical Test Functions and Polynomial Reproduction -/

/-- Analytical benchmark function $f_1(x,y,z) = (1 + 2x + 3y + 4z) / 6$. -/
noncomputable def benchFun1 {R r : ℝ} (p : Torus R r) : ℝ :=
  (1 + 2 * p.1 0 + 3 * p.1 1 + 4 * p.1 2) / 6

theorem benchFun1_def {R r : ℝ} (p : Torus R r) :
    benchFun1 p = (1 + 2 * p.1 0 + 3 * p.1 1 + 4 * p.1 2) / 6 := by rfl

@[simp]
theorem benchFun1_apply {R r : ℝ} (p : Torus R r) :
    benchFun1 p = (1 + 2 * p.1 0 + 3 * p.1 1 + 4 * p.1 2) / 6 := by rfl

/-- Analytical benchmark function
$f_2(x,y,z) = (-1 + 2x - 3y + 4x^2 - xy + 9y^2 + 3z^2 - yz) / 10$. -/
noncomputable def benchFun2 {R r : ℝ} (p : Torus R r) : ℝ :=
  (-1 + 2 * p.1 0 - 3 * p.1 1 + 4 * p.1 0 ^ 2 - p.1 0 * p.1 1 + 9 * p.1 1 ^ 2 +
    3 * p.1 2 ^ 2 - p.1 1 * p.1 2) / 10

theorem benchFun2_def {R r : ℝ} (p : Torus R r) :
    benchFun2 p = (-1 + 2 * p.1 0 - 3 * p.1 1 + 4 * p.1 0 ^ 2 - p.1 0 * p.1 1 +
      9 * p.1 1 ^ 2 + 3 * p.1 2 ^ 2 - p.1 1 * p.1 2) / 10 := by rfl

@[simp]
theorem benchFun2_apply {R r : ℝ} (p : Torus R r) :
    benchFun2 p = (-1 + 2 * p.1 0 - 3 * p.1 1 + 4 * p.1 0 ^ 2 - p.1 0 * p.1 1 +
      9 * p.1 1 ^ 2 + 3 * p.1 2 ^ 2 - p.1 1 * p.1 2) / 10 := by rfl

/-- Analytical benchmark function
$f_3(x,y,z) = (9x^3 - 2x^2 y + 3 x y^2 - 4 y^3 + 2 z^3 - x y z) / 10$. -/
noncomputable def benchFun3 {R r : ℝ} (p : Torus R r) : ℝ :=
  (9 * p.1 0 ^ 3 - 2 * p.1 0 ^ 2 * p.1 1 + 3 * p.1 0 * p.1 1 ^ 2 - 4 * p.1 1 ^ 3 +
    2 * p.1 2 ^ 3 - p.1 0 * p.1 1 * p.1 2) / 10

theorem benchFun3_def {R r : ℝ} (p : Torus R r) :
    benchFun3 p = (9 * p.1 0 ^ 3 - 2 * p.1 0 ^ 2 * p.1 1 + 3 * p.1 0 * p.1 1 ^ 2 -
      4 * p.1 1 ^ 3 + 2 * p.1 2 ^ 3 - p.1 0 * p.1 1 * p.1 2) / 10 := by rfl

@[simp]
theorem benchFun3_apply {R r : ℝ} (p : Torus R r) :
    benchFun3 p = (9 * p.1 0 ^ 3 - 2 * p.1 0 ^ 2 * p.1 1 + 3 * p.1 0 * p.1 1 ^ 2 -
      4 * p.1 1 ^ 3 + 2 * p.1 2 ^ 3 - p.1 0 * p.1 1 * p.1 2) / 10 := by rfl

/-- Analytical benchmark function $f_4(x,y,z) = 1/2 + (x + y)^4 + z^4$. -/
noncomputable def benchFun4 {R r : ℝ} (p : Torus R r) : ℝ :=
  (1 : ℝ) / 2 + (p.1 0 + p.1 1) ^ 4 + p.1 2 ^ 4

theorem benchFun4_def {R r : ℝ} (p : Torus R r) :
    benchFun4 p = (1 : ℝ) / 2 + (p.1 0 + p.1 1) ^ 4 + p.1 2 ^ 4 := by rfl

@[simp]
theorem benchFun4_apply {R r : ℝ} (p : Torus R r) :
    benchFun4 p = (1 : ℝ) / 2 + (p.1 0 + p.1 1) ^ 4 + p.1 2 ^ 4 := by rfl

/-- Analytical benchmark function $f_5(x,y,z) = \sin(x)\sin(y)\sin(z)$. -/
noncomputable def benchFun5 {R r : ℝ} (p : Torus R r) : ℝ :=
  Real.sin (p.1 0) * Real.sin (p.1 1) * Real.sin (p.1 2)

theorem benchFun5_def {R r : ℝ} (p : Torus R r) :
    benchFun5 p = Real.sin (p.1 0) * Real.sin (p.1 1) * Real.sin (p.1 2) := by rfl

@[simp]
theorem benchFun5_apply {R r : ℝ} (p : Torus R r) :
    benchFun5 p = Real.sin (p.1 0) * Real.sin (p.1 1) * Real.sin (p.1 2) := by rfl

/-- Analytical benchmark function $f_6(x,y,z) = (1 + \tanh(-9x - 9y + 9z)) / 9$. -/
noncomputable def benchFun6 {R r : ℝ} (p : Torus R r) : ℝ :=
  (1 + Real.tanh (-9 * p.1 0 - 9 * p.1 1 + 9 * p.1 2)) / 9

theorem benchFun6_def {R r : ℝ} (p : Torus R r) :
    benchFun6 p = (1 + Real.tanh (-9 * p.1 0 - 9 * p.1 1 + 9 * p.1 2)) / 9 := by rfl

@[simp]
theorem benchFun6_apply {R r : ℝ} (p : Torus R r) :
    benchFun6 p = (1 + Real.tanh (-9 * p.1 0 - 9 * p.1 1 + 9 * p.1 2)) / 9 := by rfl

/-- Analytical benchmark function $f_7(x,y,z) = 1 + x^8 + e^{2y^3} + e^{2z^2} + 10xyz$. -/
noncomputable def benchFun7 {R r : ℝ} (p : Torus R r) : ℝ :=
  1 + p.1 0 ^ 8 + Real.exp (2 * p.1 1 ^ 3) + Real.exp (2 * p.1 2 ^ 2) +
    10 * p.1 0 * p.1 1 * p.1 2

theorem benchFun7_def {R r : ℝ} (p : Torus R r) :
    benchFun7 p = 1 + p.1 0 ^ 8 + Real.exp (2 * p.1 1 ^ 3) + Real.exp (2 * p.1 2 ^ 2) +
      10 * p.1 0 * p.1 1 * p.1 2 := by rfl

@[simp]
theorem benchFun7_apply {R r : ℝ} (p : Torus R r) :
    benchFun7 p = 1 + p.1 0 ^ 8 + Real.exp (2 * p.1 1 ^ 3) + Real.exp (2 * p.1 2 ^ 2) +
      10 * p.1 0 * p.1 1 * p.1 2 := by rfl

/-- Analytical benchmark function $f_8(x,y,z) = \sin(x + y) + \sin(x z)$. -/
noncomputable def benchFun8 {R r : ℝ} (p : Torus R r) : ℝ :=
  Real.sin (p.1 0 + p.1 1) + Real.sin (p.1 0 * p.1 2)

theorem benchFun8_def {R r : ℝ} (p : Torus R r) :
    benchFun8 p = Real.sin (p.1 0 + p.1 1) + Real.sin (p.1 0 * p.1 2) := by rfl

@[simp]
theorem benchFun8_apply {R r : ℝ} (p : Torus R r) :
    benchFun8 p = Real.sin (p.1 0 + p.1 1) + Real.sin (p.1 0 * p.1 2) := by rfl

/-- Analytical benchmark function $f_9(x,y,z)$ matching the four exponential terms in Section 4. -/
noncomputable def benchFun9 {R r : ℝ} (p : Torus R r) : ℝ :=
  (3 : ℝ) / 4 *
      Real.exp (-(((9 * p.1 0 - 2) ^ 2 + (9 * p.1 1 - 2) ^ 2 + (9 * p.1 2 - 2) ^ 2) / 4)) +
    (3 : ℝ) / 4 *
      Real.exp (-((9 * p.1 0 + 1) ^ 2 / 49) - (9 * p.1 1 + 1) / 10 - (9 * p.1 2 + 1) / 10) +
    (1 : ℝ) / 2 *
      Real.exp (-(((9 * p.1 0 - 7) ^ 2 + (9 * p.1 1 - 3) ^ 2 + (9 * p.1 2 - 5) ^ 2) / 4)) -
    (1 : ℝ) / 5 *
      Real.exp (-(9 * p.1 0 - 4) ^ 2 - (9 * p.1 1 - 7) ^ 2 - (9 * p.1 2 - 5) ^ 2)

theorem benchFun9_def {R r : ℝ} (p : Torus R r) :
    benchFun9 p =
      (3 : ℝ) / 4 *
          Real.exp (-(((9 * p.1 0 - 2) ^ 2 + (9 * p.1 1 - 2) ^ 2 + (9 * p.1 2 - 2) ^ 2) / 4)) +
        (3 : ℝ) / 4 *
          Real.exp (-((9 * p.1 0 + 1) ^ 2 / 49) - (9 * p.1 1 + 1) / 10 - (9 * p.1 2 + 1) / 10) +
        (1 : ℝ) / 2 *
          Real.exp (-(((9 * p.1 0 - 7) ^ 2 + (9 * p.1 1 - 3) ^ 2 + (9 * p.1 2 - 5) ^ 2) / 4)) -
        (1 : ℝ) / 5 *
          Real.exp (-(9 * p.1 0 - 4) ^ 2 - (9 * p.1 1 - 7) ^ 2 - (9 * p.1 2 - 5) ^ 2) := by rfl

@[simp]
theorem benchFun9_apply {R r : ℝ} (p : Torus R r) :
    benchFun9 p =
      (3 : ℝ) / 4 *
          Real.exp (-(((9 * p.1 0 - 2) ^ 2 + (9 * p.1 1 - 2) ^ 2 + (9 * p.1 2 - 2) ^ 2) / 4)) +
        (3 : ℝ) / 4 *
          Real.exp (-((9 * p.1 0 + 1) ^ 2 / 49) - (9 * p.1 1 + 1) / 10 - (9 * p.1 2 + 1) / 10) +
        (1 : ℝ) / 2 *
          Real.exp (-(((9 * p.1 0 - 7) ^ 2 + (9 * p.1 1 - 3) ^ 2 + (9 * p.1 2 - 5) ^ 2) / 4)) -
        (1 : ℝ) / 5 *
          Real.exp (-(9 * p.1 0 - 4) ^ 2 - (9 * p.1 1 - 7) ^ 2 - (9 * p.1 2 - 5) ^ 2) := by rfl

/-- Analytical benchmark function
$f_{10}(x,y,z) = x^2 + y^2 + z^2 + \frac{1}{4}\sin(8x) + \frac{1}{4}\cos(8y) +
\frac{1}{4}\sin(16z)$. -/
noncomputable def benchFun10 {R r : ℝ} (p : Torus R r) : ℝ :=
  p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (1 : ℝ) / 4 * Real.sin (8 * p.1 0) +
    (1 : ℝ) / 4 * Real.cos (8 * p.1 1) + (1 : ℝ) / 4 * Real.sin (16 * p.1 2)

theorem benchFun10_def {R r : ℝ} (p : Torus R r) :
    benchFun10 p = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (1 : ℝ) / 4 * Real.sin (8 * p.1 0) +
      (1 : ℝ) / 4 * Real.cos (8 * p.1 1) + (1 : ℝ) / 4 * Real.sin (16 * p.1 2) := by rfl

@[simp]
theorem benchFun10_apply {R r : ℝ} (p : Torus R r) :
    benchFun10 p = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (1 : ℝ) / 4 * Real.sin (8 * p.1 0) +
      (1 : ℝ) / 4 * Real.cos (8 * p.1 1) + (1 : ℝ) / 4 * Real.sin (16 * p.1 2) := by rfl

/-- Analytical benchmark function $f_{11}(x,y,z) = -5 \sin(1 + 10z)$. -/
noncomputable def benchFun11 {R r : ℝ} (p : Torus R r) : ℝ :=
  -5 * Real.sin (1 + 10 * p.1 2)

theorem benchFun11_def {R r : ℝ} (p : Torus R r) :
    benchFun11 p = -5 * Real.sin (1 + 10 * p.1 2) := by rfl

@[simp]
theorem benchFun11_apply {R r : ℝ} (p : Torus R r) :
    benchFun11 p = -5 * Real.sin (1 + 10 * p.1 2) := by rfl

/-- Analytical benchmark function $f_{12}(x,y,z) = (e^x + 2 e^{y + z}) / 10$. -/
noncomputable def benchFun12 {R r : ℝ} (p : Torus R r) : ℝ :=
  (Real.exp (p.1 0) + 2 * Real.exp (p.1 1 + p.1 2)) / 10

theorem benchFun12_def {R r : ℝ} (p : Torus R r) :
    benchFun12 p = (Real.exp (p.1 0) + 2 * Real.exp (p.1 1 + p.1 2)) / 10 := by rfl

@[simp]
theorem benchFun12_apply {R r : ℝ} (p : Torus R r) :
    benchFun12 p = (Real.exp (p.1 0) + 2 * Real.exp (p.1 1 + p.1 2)) / 10 := by rfl

/-- Parameter-domain expression $f_{13}(\theta,\phi) = 1 + 0.2 \cos(3\theta - 2\phi)$. -/
noncomputable def benchFun13Param (θ φ : ℝ) : ℝ :=
  1 + (0.2 : ℝ) * Real.cos (3 * θ - 2 * φ)

theorem benchFun13Param_def (θ φ : ℝ) :
    benchFun13Param θ φ = 1 + (0.2 : ℝ) * Real.cos (3 * θ - 2 * φ) := by rfl

/-- Periodic lift of `benchFun13Param` to $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def benchFun13Periodic (p : PeriodicTorus) : ℝ :=
  Quotient.liftOn₂ (p 0) (p 1) benchFun13Param fun a₁ b₁ a₂ b₂ ha hb ↦ by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp ha)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hb)
    have ha' : a₂ = a₁ + (m : ℝ) * (2 * Real.pi) := by rw [zsmul_eq_mul] at hm; linarith
    have hb' : b₂ = b₁ + (n : ℝ) * (2 * Real.pi) := by rw [zsmul_eq_mul] at hn; linarith
    rw [benchFun13Param_def, benchFun13Param_def, ha', hb']
    have hshift : 3 * (a₁ + (m : ℝ) * (2 * Real.pi)) - 2 * (b₁ + (n : ℝ) * (2 * Real.pi)) =
        (3 * a₁ - 2 * b₁) + ((3 * m - 2 * n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hshift, Real.cos_add_int_mul_two_pi]

@[simp]
theorem benchFun13Periodic_mk (θ φ : ℝ) :
    benchFun13Periodic
        (WithLp.toLp 2 ![(θ : AddCircle (2 * Real.pi)), (φ : AddCircle (2 * Real.pi))]) =
      benchFun13Param θ φ := by
  rfl

@[simp]
theorem benchFun13Periodic_periodicQuot (u : EuclideanSpace ℝ (Fin 2)) :
    benchFun13Periodic (periodicQuot u) = 1 + (0.2 : ℝ) * Real.cos (3 * u 0 - 2 * u 1) := by
  rw [periodicQuot_def]
  rfl

/-- Intrinsic toroidal benchmark function $f_{13}$ pushed forward to $\mathcal{T}_{R,r}$ via the
bijective parametrization $\Phi$ for $0 < r < R$. -/
noncomputable def benchFun13 {R r : ℝ} (hRr : r < R) (hr : 0 < r) (p : Torus R r) : ℝ :=
  benchFun13Periodic ((Equiv.ofBijective _ (torusParam_bijective hRr hr)).symm p)

theorem benchFun13_def {R r : ℝ} (hRr : r < R) (hr : 0 < r) (p : Torus R r) :
    benchFun13 hRr hr p =
      benchFun13Periodic ((Equiv.ofBijective _ (torusParam_bijective hRr hr)).symm p) := by rfl

/-- Evaluating `benchFun13` along `torusParamLift` recovers `1 + 0.2 cos(3θ - 2φ)`. -/
@[simp]
theorem benchFun13_torusParamLift {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin 2)) :
    benchFun13 hRr hr (torusParamLift hRr.le hr.le u) =
      1 + (0.2 : ℝ) * Real.cos (3 * u 0 - 2 * u 1) := by
  rw [benchFun13_def, ← torusParam_periodicQuot]
  change benchFun13Periodic
    ((Equiv.ofBijective _ (torusParam_bijective hRr hr)).symm
      (Equiv.ofBijective _ (torusParam_bijective hRr hr) (periodicQuot u))) = _
  rw [Equiv.symm_apply_apply, benchFun13Periodic_periodicQuot]

/-- Smoothness ($C^\infty$) of the periodic lift of
$f_{13}(\theta, \phi) = 1 + 0.2 \cos(3\theta - 2\phi)$. -/
theorem contDiff_benchFun13_torusParamLift {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    ContDiff ℝ ⊤ (fun u ↦ benchFun13 hRr hr (torusParamLift hRr.le hr.le u)) := by
  have h0 : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hsm : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦
      1 + (0.2 : ℝ) * Real.cos (3 * u 0 - 2 * u 1)) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_const.mul h0).sub
      (contDiff_const.mul h1)).cos)
  exact contDiffOn_univ.mp
    (hsm.contDiffOn.congr fun u _ ↦ benchFun13_torusParamLift hRr hr u)

/-- Any $C^\infty$ ambient function $F : \mathbb{R}^3 \to \mathbb{R}$ pulls back along
`torusParamLift` to a $C^\infty$ periodic function on $\mathbb{R}^2$. -/
theorem contDiff_comp_torusParamLift {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (fun u ↦ F (torusParamLift hRr hr u : EuclideanSpace ℝ (Fin 3))) := by
  simp_rw [coe_torusParamLift]
  exact hF.comp (contDiff_torusParamRaw R r)

/-- Analytical benchmark function $f_{14}(x,y,z) = \exp(0.5 x + 0.25 y - 0.1 z)$. -/
noncomputable def benchFun14 {R r : ℝ} (p : Torus R r) : ℝ :=
  Real.exp (0.5 * p.1 0 + 0.25 * p.1 1 - 0.1 * p.1 2)

theorem benchFun14_def {R r : ℝ} (p : Torus R r) :
    benchFun14 p = Real.exp (0.5 * p.1 0 + 0.25 * p.1 1 - 0.1 * p.1 2) := by rfl

@[simp]
theorem benchFun14_apply {R r : ℝ} (p : Torus R r) :
    benchFun14 p = Real.exp (0.5 * p.1 0 + 0.25 * p.1 1 - 0.1 * p.1 2) := by rfl

/-- Analytical benchmark function $f_{15}(x,y,z) = \sin(3x - 2y + z)$. -/
noncomputable def benchFun15 {R r : ℝ} (p : Torus R r) : ℝ :=
  Real.sin (3 * p.1 0 - 2 * p.1 1 + p.1 2)

theorem benchFun15_def {R r : ℝ} (p : Torus R r) :
    benchFun15 p = Real.sin (3 * p.1 0 - 2 * p.1 1 + p.1 2) := by rfl

@[simp]
theorem benchFun15_apply {R r : ℝ} (p : Torus R r) :
    benchFun15 p = Real.sin (3 * p.1 0 - 2 * p.1 1 + p.1 2) := by rfl

/-- Monotonicity of the toroidal polynomial restriction spaces $\mathcal{H}_d(\mathcal{T}_{R,r})$
with respect to degree $d$. -/
theorem torusPolySpace_mono {R r : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    torusPolySpace R r d₁ ≤ torusPolySpace R r d₂ := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := mem_torusPolySpace_iff.mp hf
  exact mem_torusPolySpace_iff.mpr ⟨p, hp.trans hd, rfl⟩

private lemma mem_ambientPolySpace_C (d : ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ ambientPolySpace d := by
  rw [mem_ambientPolySpace_iff, MvPolynomial.totalDegree_C]
  exact Nat.zero_le d

private lemma mem_ambientPolySpace_X {d : ℕ} (hd : 1 ≤ d) (i : Fin 3) :
    (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ∈ ambientPolySpace d := by
  rw [mem_ambientPolySpace_iff, MvPolynomial.totalDegree_X]
  exact hd

private lemma mem_ambientPolySpace_mul {d d₁ d₂ : ℕ} {p q : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ ambientPolySpace d₁) (hq : q ∈ ambientPolySpace d₂) (hd : d₁ + d₂ ≤ d) :
    p * q ∈ ambientPolySpace d := by
  rw [mem_ambientPolySpace_iff] at hp hq ⊢
  exact (MvPolynomial.totalDegree_mul p q).trans ((Nat.add_le_add hp hq).trans hd)

private lemma mem_ambientPolySpace_pow {d d₁ k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ ambientPolySpace d₁) (hd : k * d₁ ≤ d) :
    p ^ k ∈ ambientPolySpace d := by
  rw [mem_ambientPolySpace_iff] at hp ⊢
  exact (MvPolynomial.totalDegree_pow p k).trans ((Nat.mul_le_mul_left k hp).trans hd)

/-- Membership $f_1 \in \mathcal{H}_1(\mathcal{T}_{R,r})$. -/
theorem benchFun1_mem_torusPolySpace {R r : ℝ} :
    (benchFun1 : Torus R r → ℝ) ∈ torusPolySpace R r 1 := by
  let p : MvPolynomial (Fin 3) ℝ :=
    (MvPolynomial.C (1 : ℝ) + MvPolynomial.C 2 * MvPolynomial.X 0 +
      MvPolynomial.C 3 * MvPolynomial.X 1 + MvPolynomial.C 4 * MvPolynomial.X 2) *
      MvPolynomial.C (6⁻¹)
  have hp : p ∈ ambientPolySpace 1 := by
    refine mem_ambientPolySpace_mul ?_ (mem_ambientPolySpace_C 0 _) le_rfl
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (mem_ambientPolySpace_C 1 1) ?_) ?_) ?_
    · exact mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 2) (mem_ambientPolySpace_X le_rfl 0)
        le_rfl
    · exact mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 3) (mem_ambientPolySpace_X le_rfl 1)
        le_rfl
    · exact mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 4) (mem_ambientPolySpace_X le_rfl 2)
        le_rfl
  refine mem_torusPolySpace_iff.mpr ⟨p, mem_ambientPolySpace_iff.mp hp, ?_⟩
  ext x
  simp only [p, torusEvalLM_apply, benchFun1_apply, map_mul, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

/-- Membership $f_2 \in \mathcal{H}_2(\mathcal{T}_{R,r})$. -/
theorem benchFun2_mem_torusPolySpace {R r : ℝ} :
    (benchFun2 : Torus R r → ℝ) ∈ torusPolySpace R r 2 := by
  let p : MvPolynomial (Fin 3) ℝ :=
    (MvPolynomial.C (-1 : ℝ) + MvPolynomial.C 2 * MvPolynomial.X 0 -
      MvPolynomial.C 3 * MvPolynomial.X 1 + MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 9 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 3 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2) *
      MvPolynomial.C (10⁻¹)
  have h1 : ∀ (c : ℝ) (i : Fin 3), MvPolynomial.C c * MvPolynomial.X i ∈ ambientPolySpace 2 :=
    fun c i ↦ mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 c)
      (mem_ambientPolySpace_X (d := 2) (by decide) i) le_rfl
  have h2 : ∀ (c : ℝ) (i : Fin 3), MvPolynomial.C c * MvPolynomial.X i ^ 2 ∈ ambientPolySpace 2 :=
    fun c i ↦ mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 c)
      (mem_ambientPolySpace_pow (mem_ambientPolySpace_X le_rfl i) le_rfl) le_rfl
  have h11 : ∀ i j : Fin 3,
      (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X j ∈ ambientPolySpace 2 :=
    fun i j ↦ mem_ambientPolySpace_mul
      (mem_ambientPolySpace_X le_rfl i) (mem_ambientPolySpace_X le_rfl j) le_rfl
  have hp : p ∈ ambientPolySpace 2 := by
    refine mem_ambientPolySpace_mul ?_ (mem_ambientPolySpace_C 0 _) le_rfl
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
        (mem_ambientPolySpace_C 2 (-1)) (h1 2 0)) (h1 3 1)) (h2 4 0)) (h11 0 1)) (h2 9 1))
      (h2 3 2)) (h11 1 2)
  refine mem_torusPolySpace_iff.mpr ⟨p, mem_ambientPolySpace_iff.mp hp, ?_⟩
  ext x
  simp only [p, torusEvalLM_apply, benchFun2_apply, map_mul, map_add, map_sub, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  ring

/-- Membership $f_3 \in \mathcal{H}_3(\mathcal{T}_{R,r})$. -/
theorem benchFun3_mem_torusPolySpace {R r : ℝ} :
    (benchFun3 : Torus R r → ℝ) ∈ torusPolySpace R r 3 := by
  let p : MvPolynomial (Fin 3) ℝ :=
    (MvPolynomial.C 9 * MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C 4 * MvPolynomial.X 1 ^ 3 + MvPolynomial.C 2 * MvPolynomial.X 2 ^ 3 -
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) * MvPolynomial.C (10⁻¹)
  have h3 : ∀ (c : ℝ) (i : Fin 3), MvPolynomial.C c * MvPolynomial.X i ^ 3 ∈ ambientPolySpace 3 :=
    fun c i ↦ mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 c)
      (mem_ambientPolySpace_pow (mem_ambientPolySpace_X le_rfl i) le_rfl) le_rfl
  have hx2y : MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ∈
      ambientPolySpace 3 :=
    mem_ambientPolySpace_mul
      (mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 2)
        (mem_ambientPolySpace_pow (mem_ambientPolySpace_X le_rfl 0) le_rfl) le_rfl)
      (mem_ambientPolySpace_X le_rfl 1) le_rfl
  have hxy2 : MvPolynomial.C (3 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 ∈
      ambientPolySpace 3 :=
    mem_ambientPolySpace_mul
      (mem_ambientPolySpace_mul (mem_ambientPolySpace_C 0 3)
        (mem_ambientPolySpace_X le_rfl 0) le_rfl)
      (mem_ambientPolySpace_pow (mem_ambientPolySpace_X le_rfl 1) le_rfl) le_rfl
  have hxyz : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X 1 * MvPolynomial.X 2 ∈
      ambientPolySpace 3 :=
    mem_ambientPolySpace_mul
      (mem_ambientPolySpace_mul
        (mem_ambientPolySpace_X le_rfl 0) (mem_ambientPolySpace_X le_rfl 1) le_rfl)
      (mem_ambientPolySpace_X le_rfl 2) le_rfl
  have hp : p ∈ ambientPolySpace 3 := by
    refine mem_ambientPolySpace_mul ?_ (mem_ambientPolySpace_C 0 _) le_rfl
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.sub_mem _ (h3 9 0) hx2y) hxy2) (h3 4 1)) (h3 2 2)) hxyz
  refine mem_torusPolySpace_iff.mpr ⟨p, mem_ambientPolySpace_iff.mp hp, ?_⟩
  ext x
  simp only [p, torusEvalLM_apply, benchFun3_apply, map_mul, map_add, map_sub, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  ring

/-- Membership $f_4 \in \mathcal{H}_4(\mathcal{T}_{R,r})$. -/
theorem benchFun4_mem_torusPolySpace {R r : ℝ} :
    (benchFun4 : Torus R r → ℝ) ∈ torusPolySpace R r 4 := by
  let p : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C ((1 : ℝ) / 2) + (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 4 +
      MvPolynomial.X 2 ^ 4
  have hp : p ∈ ambientPolySpace 4 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (mem_ambientPolySpace_C 4 _) ?_) ?_
    · exact mem_ambientPolySpace_pow
        (Submodule.add_mem _ (mem_ambientPolySpace_X le_rfl 0) (mem_ambientPolySpace_X le_rfl 1))
        le_rfl
    · exact mem_ambientPolySpace_pow (mem_ambientPolySpace_X le_rfl 2) le_rfl
  refine mem_torusPolySpace_iff.mpr ⟨p, mem_ambientPolySpace_iff.mp hp, ?_⟩
  ext x
  simp only [p, torusEvalLM_apply, benchFun4_apply, map_add, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

/-- Exact reproduction of $f_1$ by the CSMS operator for any degree $d \ge 1$. -/
theorem benchFun1_reproduce {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ) (hd : 1 ≤ d) :
    csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ benchFun1 = benchFun1 :=
  csmsOperator_reproduce_poly_of_coverage hRr hr hX hcov hsub huni hH hμ
    (torusPolySpace_mono hd benchFun1_mem_torusPolySpace)

/-- Exact reproduction of $f_2$ by the CSMS operator for any degree $d \ge 2$. -/
theorem benchFun2_reproduce {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ) (hd : 2 ≤ d) :
    csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ benchFun2 = benchFun2 :=
  csmsOperator_reproduce_poly_of_coverage hRr hr hX hcov hsub huni hH hμ
    (torusPolySpace_mono hd benchFun2_mem_torusPolySpace)

/-- Exact reproduction of $f_3$ by the CSMS operator for any degree $d \ge 3$. -/
theorem benchFun3_reproduce {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ) (hd : 3 ≤ d) :
    csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ benchFun3 = benchFun3 :=
  csmsOperator_reproduce_poly_of_coverage hRr hr hX hcov hsub huni hH hμ
    (torusPolySpace_mono hd benchFun3_mem_torusPolySpace)

/-- Exact reproduction of $f_4$ by the CSMS operator for any degree $d \ge 4$. -/
theorem benchFun4_reproduce {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ) (hd : 4 ≤ d) :
    csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ benchFun4 = benchFun4 :=
  csmsOperator_reproduce_poly_of_coverage hRr hr hX hcov hsub huni hH hμ
    (torusPolySpace_mono hd benchFun4_mem_torusPolySpace)

/-! ### 2. Halton Nodes, Surface Area Jacobian, and Error Indicators -/

/-- Two-dimensional Halton parameter node $(\theta_k, \varphi_k) = (2\pi\phi_2(k), 2\pi\phi_3(k))
\in [0, 2\pi)^2$. -/
noncomputable def haltonParam (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 2 k,
      2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 3 k]

theorem haltonParam_def (k : ℕ) :
    haltonParam k = WithLp.toLp 2
      ![2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 2 k,
        2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 3 k] := by rfl

@[simp]
theorem haltonParam_apply_zero (k : ℕ) :
    haltonParam k 0 = 2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 2 k := by rfl

@[simp]
theorem haltonParam_apply_one (k : ℕ) :
    haltonParam k 1 = 2 * Real.pi * NumberTheory.Discrepancy.radicalInverse 3 k := by rfl

/-- Halton node $\boldsymbol{x}_k = \Phi(\theta_k, \varphi_k) \in \mathcal{T}_{R,r}$ with bases
$2$ and $3$. -/
noncomputable def haltonTorusNode {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (k : ℕ) : Torus R r :=
  torusParamLift hRr hr (haltonParam k)

theorem haltonTorusNode_def {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (k : ℕ) :
    haltonTorusNode hRr hr k = torusParamLift hRr hr (haltonParam k) := by rfl

/-- Finite set of $N$ Halton interpolation nodes on $\mathcal{T}_{R,r}$ indexed by
$k = 1, \dots, N$ (discarding $k = 0$). -/
noncomputable def haltonNodeFinset {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (N : ℕ) :
    Finset (Torus R r) :=
  (Finset.Icc 1 N).image (haltonTorusNode hRr hr)

theorem haltonNodeFinset_def {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (N : ℕ) :
    haltonNodeFinset hRr hr N = (Finset.Icc 1 N).image (haltonTorusNode hRr hr) := by rfl

private lemma radicalInverse_eq_zero_iff {b : ℕ} (hb : 1 < b) (n : ℕ) :
    NumberTheory.Discrepancy.radicalInverse b n = 0 ↔ n = 0 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h0
      rcases eq_or_ne n 0 with rfl | hn
      · rfl
      · rw [NumberTheory.Discrepancy.radicalInverse_rec hb n] at h0
        have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have hsum : ((n % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (n / b) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right hbpos.ne'
        have h1 : 0 ≤ ((n % b : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ NumberTheory.Discrepancy.radicalInverse b (n / b) :=
          NumberTheory.Discrepancy.radicalInverse_nonneg b (n / b)
        have hmod : n % b = 0 := by
          have : ((n % b : ℕ) : ℝ) = 0 := by linarith
          exact_mod_cast this
        have hdiv : n / b = 0 :=
          ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb) (by linarith)
        have hdecomp := Nat.div_add_mod n b
        rw [hdiv, hmod, mul_zero, zero_add] at hdecomp
        exact hdecomp.symm
  · rintro rfl
    exact NumberTheory.Discrepancy.radicalInverse_zero b

/-- Injectivity of the base-$b$ radical-inverse function $\phi_b$ for every base $b > 1$. -/
theorem radicalInverse_injective {b : ℕ} (hb : 1 < b) :
    Function.Injective (NumberTheory.Discrepancy.radicalInverse b) := by
  intro m n hmn
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [NumberTheory.Discrepancy.radicalInverse_zero] at hmn
      exact ((radicalInverse_eq_zero_iff hb n).mp hmn.symm).symm
    · have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hrec := hmn
      rw [NumberTheory.Discrepancy.radicalInverse_rec hb m,
        NumberTheory.Discrepancy.radicalInverse_rec hb n] at hrec
      have hsum : ((m % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (m / b) =
          ((n % b : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse b (n / b) :=
        mul_right_cancel₀ (inv_ne_zero hbpos.ne') (by simpa [div_eq_mul_inv] using hrec)
      obtain ⟨hm0, hm1⟩ := NumberTheory.Discrepancy.radicalInverse_mem_Ico b (m / b)
      obtain ⟨hn0, hn1⟩ := NumberTheory.Discrepancy.radicalInverse_mem_Ico b (n / b)
      have hmod_le : m % b ≤ n % b := by
        have hlt : ((m % b : ℕ) : ℝ) < ((n % b + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      have hmod_ge : n % b ≤ m % b := by
        have hlt : ((n % b : ℕ) : ℝ) < ((m % b + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      have hmod : m % b = n % b := le_antisymm hmod_le hmod_ge
      have hdiv_val : NumberTheory.Discrepancy.radicalInverse b (m / b) =
          NumberTheory.Discrepancy.radicalInverse b (n / b) := by
        rw [hmod] at hsum; linarith
      have hdiv : m / b = n / b :=
        ih (m / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb) hdiv_val
      have hm_eq := Nat.div_add_mod m b
      have hn_eq := Nat.div_add_mod n b
      rw [← hm_eq, ← hn_eq, hdiv, hmod]

/-- Every Halton parameter point lies in the half-open period square $[0, 2\pi)^2$. -/
theorem haltonParam_mem_halfOpenSquare (k : ℕ) :
    haltonParam k 0 ∈ Set.Ico 0 (2 * Real.pi) ∧ haltonParam k 1 ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨h20, h21⟩ := NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 k
  obtain ⟨h30, h31⟩ := NumberTheory.Discrepancy.radicalInverse_mem_Ico 3 k
  refine ⟨⟨mul_nonneg h2π.le h20, ?_⟩, ⟨mul_nonneg h2π.le h30, ?_⟩⟩
  · simpa using mul_lt_mul_of_pos_left h21 h2π
  · simpa using mul_lt_mul_of_pos_left h31 h2π

/-- Injectivity of the toroidal Halton sequence $k \mapsto \boldsymbol{x}_k$ for $0 < r < R$. -/
theorem haltonTorusNode_injective {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    Function.Injective (haltonTorusNode hRr.le hr.le) := by
  intro m n hmn
  have hparam : torusParam hRr.le hr.le (periodicQuot (haltonParam m)) =
      torusParam hRr.le hr.le (periodicQuot (haltonParam n)) := by
    simpa [haltonTorusNode_def, torusParam_periodicQuot] using hmn
  have hquot : periodicQuot (haltonParam m) = periodicQuot (haltonParam n) :=
    (torusParam_bijective hRr hr).1 hparam
  have h0 : ((haltonParam m 0 : ℝ) : AddCircle (2 * Real.pi)) =
      ((haltonParam n 0 : ℝ) : AddCircle (2 * Real.pi)) := by
    simpa [periodicQuot_apply] using congrArg (fun p : PeriodicTorus ↦ p 0) hquot
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h0)
  have hdiff : haltonParam n 0 - haltonParam m 0 = (k : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hk; linarith
  have hm0 := (haltonParam_mem_halfOpenSquare m).1
  have hn0 := (haltonParam_mem_halfOpenSquare n).1
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk_lt : k < 1 := by
    by_contra hge
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : 2 * Real.pi ≤ haltonParam n 0 - haltonParam m 0 := by nlinarith
    linarith [hm0.1, hn0.2]
  have hk_gt : -1 < k := by
    by_contra hle
    have hk1 : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast (by omega : k ≤ -1)
    have : haltonParam n 0 - haltonParam m 0 ≤ -(2 * Real.pi) := by nlinarith
    linarith [hm0.2, hn0.1]
  have hk0 : k = 0 := by omega
  have heq0 : haltonParam m 0 = haltonParam n 0 := by
    rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith
  simp only [haltonParam_apply_zero] at heq0
  have hrad : NumberTheory.Discrepancy.radicalInverse 2 m =
      NumberTheory.Discrepancy.radicalInverse 2 n :=
    mul_left_cancel₀ h2π.ne' heq0
  exact radicalInverse_injective (by decide : 1 < 2) hrad

/-- The Halton node finset $\{ \boldsymbol{x}_1, \dots, \boldsymbol{x}_N \}$ has exact
cardinality $N$ for $0 < r < R$. -/
theorem card_haltonNodeFinset {R r : ℝ} (hRr : r < R) (hr : 0 < r) (N : ℕ) :
    (haltonNodeFinset hRr.le hr.le N).card = N := by
  rw [haltonNodeFinset_def, Finset.card_image_of_injective _ (haltonTorusNode_injective hRr hr),
    Nat.card_Icc]
  omega

/-- Nestedness of the Halton node sets: $N_1 \le N_2 \implies X_{N_1} \subseteq X_{N_2}$. -/
theorem haltonNodeFinset_mono {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) :
    Monotone (haltonNodeFinset hRr hr) := by
  intro m n hmn
  rw [haltonNodeFinset_def, haltonNodeFinset_def]
  exact Finset.image_subset_image (Finset.Icc_subset_Icc_right hmn)

/-- Identification of the normalized 2D Halton parameter sequence with
`NumberTheory.Discrepancy.haltonSeq 2` (since the 0th and 1st primes are `2` and `3`). -/
theorem haltonParam_eq_two_pi_mul_haltonSeq (k : ℕ) (i : Fin 2) :
    haltonParam k i = 2 * Real.pi * NumberTheory.Discrepancy.haltonSeq 2 k i := by
  rw [NumberTheory.Discrepancy.haltonSeq_apply]
  fin_cases i
  · simp
  · simp

private lemma normalized_haltonParam_eq :
    (fun k i ↦ (2 * Real.pi)⁻¹ * haltonParam k i) = NumberTheory.Discrepancy.haltonSeq 2 := by
  ext k i
  rw [haltonParam_eq_two_pi_mul_haltonSeq, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne',
    one_mul]

/-- Low-discrepancy bound $D_N^* = O((\log N)^2 / N)$ for the normalized 2D Halton $(2,3)$
parameter sequence in $[0, 1)^2$. -/
theorem exists_starDiscrepancy_haltonParam_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      NumberTheory.Discrepancy.seqStarDiscrepancy
        (fun k i ↦ (2 * Real.pi)⁻¹ * haltonParam k i) N ≤
        C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
  rw [normalized_haltonParam_eq]
  exact NumberTheory.Discrepancy.exists_seqStarDiscrepancy_haltonSeq_le 2

/-- Uniform distribution in $[0, 1)^2$ of the normalized 2D Halton $(2,3)$ parameter
sequence. -/
theorem isUniformlyDistributed_haltonParam :
    NumberTheory.Discrepancy.IsUniformlyDistributedCube
      (fun k i ↦ (2 * Real.pi)⁻¹ * haltonParam k i) := by
  rw [normalized_haltonParam_eq]
  exact NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq 2

/-- Partial velocity vector $\frac{\partial \Phi}{\partial \theta}(\theta, \phi) =
(-r\sin\theta\cos\phi, -r\sin\theta\sin\phi, r\cos\theta)$. -/
noncomputable def torusPartialTheta (_ r θ φ : ℝ) : Fin 3 → ℝ :=
  ![-r * Real.sin θ * Real.cos φ, -r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem torusPartialTheta_def (R r θ φ : ℝ) :
    torusPartialTheta R r θ φ =
      ![-r * Real.sin θ * Real.cos φ, -r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by rfl

/-- Partial velocity vector $\frac{\partial \Phi}{\partial \varphi}(\theta, \phi) =
(-(R + r\cos\theta)\sin\phi, (R + r\cos\theta)\cos\phi, 0)$. -/
noncomputable def torusPartialPhi (R r θ φ : ℝ) : Fin 3 → ℝ :=
  ![-(R + r * Real.cos θ) * Real.sin φ, (R + r * Real.cos θ) * Real.cos φ, 0]

theorem torusPartialPhi_def (R r θ φ : ℝ) :
    torusPartialPhi R r θ φ =
      ![-(R + r * Real.cos θ) * Real.sin φ, (R + r * Real.cos θ) * Real.cos φ, 0] := by rfl

/-- Matching `torusPartialTheta` with `fderiv ℝ (torusParamRaw R r)` along $\partial_\theta$. -/
theorem torusPartialTheta_eq_fderiv (R r θ φ : ℝ) :
    WithLp.toLp 2 (torusPartialTheta R r θ φ) =
      fderiv ℝ (torusParamRaw R r) (WithLp.toLp 2 ![θ, φ]) (WithLp.toLp 2 ![1, 0]) := by
  rw [fderiv_torusParamRaw_apply]
  ext i
  fin_cases i <;> simp [torusPartialTheta_def]

/-- Matching `torusPartialPhi` with `fderiv ℝ (torusParamRaw R r)` along $\partial_\varphi$. -/
theorem torusPartialPhi_eq_fderiv (R r θ φ : ℝ) :
    WithLp.toLp 2 (torusPartialPhi R r θ φ) =
      fderiv ℝ (torusParamRaw R r) (WithLp.toLp 2 ![θ, φ]) (WithLp.toLp 2 ![0, 1]) := by
  rw [fderiv_torusParamRaw_apply]
  ext i
  fin_cases i <;> simp [torusPartialPhi_def]

/-- Toroidal surface area element Jacobian identity
$\|\partial_\theta \Phi \times \partial_\varphi \Phi\|_2 = r (R + r \cos\theta)$
for $0 \le r \le R$. -/
theorem norm_torusPartialTheta_cross_torusPartialPhi {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (θ φ : ℝ) :
    ‖WithLp.toLp 2 (torusPartialTheta R r θ φ ⨯₃ torusPartialPhi R r θ φ)‖ =
      r * (R + r * Real.cos θ) := by
  have hrad_nonneg : 0 ≤ R + r * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
  have hprod_nonneg : 0 ≤ r * (R + r * Real.cos θ) := mul_nonneg hr hrad_nonneg
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [cross_apply, torusPartialTheta_def, torusPartialPhi_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  have hcθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsum :
      (-r * Real.sin θ * Real.sin φ * 0 -
          r * Real.cos θ * ((R + r * Real.cos θ) * Real.cos φ)) ^ 2 +
        (r * Real.cos θ * (-(R + r * Real.cos θ) * Real.sin φ) -
          -r * Real.sin θ * Real.cos φ * 0) ^ 2 +
        (-r * Real.sin θ * Real.cos φ * ((R + r * Real.cos θ) * Real.cos φ) -
          -r * Real.sin θ * Real.sin φ * (-(R + r * Real.cos θ) * Real.sin φ)) ^ 2 =
        (r * (R + r * Real.cos θ)) ^ 2 := by
    have h1 :
        (-r * Real.sin θ * Real.sin φ * 0 -
            r * Real.cos θ * ((R + r * Real.cos θ) * Real.cos φ)) ^ 2 +
          (r * Real.cos θ * (-(R + r * Real.cos θ) * Real.sin φ) -
            -r * Real.sin θ * Real.cos φ * 0) ^ 2 =
          (r * (R + r * Real.cos θ)) ^ 2 * Real.cos θ ^ 2 *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    have h2 :
        (-r * Real.sin θ * Real.cos φ * ((R + r * Real.cos θ) * Real.cos φ) -
            -r * Real.sin θ * Real.sin φ * (-(R + r * Real.cos θ) * Real.sin φ)) ^ 2 =
          (r * (R + r * Real.cos θ)) ^ 2 * Real.sin θ ^ 2 *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 := by ring
    rw [h1, h2, hcφ, mul_one, one_pow, mul_one]
    linear_combination (r * (R + r * Real.cos θ)) ^ 2 * hcθ
  rw [hsum, Real.sqrt_sq hprod_nonneg]

/-- Maximum pointwise error indicator $E_{\max} = \max_i e_i$ (returning `0` when $n = 0$). -/
noncomputable def maxPointwiseErr {n : ℕ} (e : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e
  else 0

theorem maxPointwiseErr_def {n : ℕ} (e : Fin n → ℝ) :
    maxPointwiseErr e =
      if hn : 0 < n then
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e
      else 0 := by rfl

theorem maxPointwiseErr_of_pos {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    maxPointwiseErr e =
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e := by
  simp [maxPointwiseErr_def, hn]

@[simp]
theorem maxPointwiseErr_zero (e : Fin 0 → ℝ) : maxPointwiseErr e = 0 := by
  simp [maxPointwiseErr_def]

/-- Mean pointwise error indicator $E_{\mathrm{mean}} = \frac{1}{n_e} \sum_{i=1}^{n_e} e_i$. -/
noncomputable def meanPointwiseErr (n : ℕ) (e : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, e i

theorem meanPointwiseErr_def (n : ℕ) (e : Fin n → ℝ) :
    meanPointwiseErr n e = (n : ℝ)⁻¹ * ∑ i : Fin n, e i := by rfl

/-- Root-mean-square error indicator
$E_{\mathrm{RMS}} = \sqrt{\frac{1}{n_e} \sum_{i=1}^{n_e} e_i^2}$. -/
noncomputable def rmsPointwiseErr (n : ℕ) (e : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, e i ^ 2)

theorem rmsPointwiseErr_def (n : ℕ) (e : Fin n → ℝ) :
    rmsPointwiseErr n e = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, e i ^ 2) := by rfl

/-- Cauchy–Schwarz dominance $E_{\mathrm{mean}} \le E_{\mathrm{RMS}}$ for $n > 0$. -/
theorem meanPointwiseErr_le_rmsPointwiseErr {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    meanPointwiseErr n e ≤ rmsPointwiseErr n e := by
  rw [meanPointwiseErr_def, rmsPointwiseErr_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcs : (∑ i : Fin n, e i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, e i ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := e))
  have hsq : ((n : ℝ)⁻¹ * ∑ i : Fin n, e i) ^ 2 =
      (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (∑ i : Fin n, e i) ^ 2) := by ring
  rw [hsq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  calc (n : ℝ)⁻¹ * (∑ i : Fin n, e i) ^ 2
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∑ i : Fin n, e i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hn_pos.le)
    _ = ∑ i : Fin n, e i ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Max-norm dominance $E_{\mathrm{RMS}} \le E_{\max}$ for nonnegative pointwise errors and $n > 0$.
-/
theorem rmsPointwiseErr_le_maxPointwiseErr {n : ℕ} (hn : 0 < n) {e : Fin n → ℝ}
    (he : ∀ i, 0 ≤ e i) : rmsPointwiseErr n e ≤ maxPointwiseErr e := by
  rw [rmsPointwiseErr_def, maxPointwiseErr_of_pos hn]
  set M : ℝ := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e
  have hM_nonneg : 0 ≤ M := (he ⟨0, hn⟩).trans (Finset.le_sup' e (Finset.mem_univ ⟨0, hn⟩))
  have hsum : ∑ i : Fin n, e i ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc ∑ i : Fin n, e i ^ 2
        ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (he i) (Finset.le_sup' e (Finset.mem_univ i)) 2
      _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine Real.sqrt_le_iff.mpr ⟨hM_nonneg, ?_⟩
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, e i ^ 2
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = M ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-! ### 3. High-Degree Conditioning and Sensitivity Diagnostics -/

/-- Stencil barycenter $\overline{\boldsymbol{x}}_j = |\sigma|^{-1} \sum_{\boldsymbol{y} \in \sigma}
\boldsymbol{y}$ in $\mathbb{R}^3$. -/
noncomputable def stencilCenter {R r : ℝ} (σ : Finset (Torus R r)) :
    EuclideanSpace ℝ (Fin 3) :=
  (σ.card : ℝ)⁻¹ • ∑ y ∈ σ, (y : EuclideanSpace ℝ (Fin 3))

theorem stencilCenter_def {R r : ℝ} (σ : Finset (Torus R r)) :
    stencilCenter σ = (σ.card : ℝ)⁻¹ • ∑ y ∈ σ, (y : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Identification of `stencilCenter` with `Shepard.stencilBarycenter` of the ambient image. -/
theorem stencilCenter_eq_stencilBarycenter {R r : ℝ} (σ : Finset (Torus R r)) :
    stencilCenter σ = Shepard.stencilBarycenter (σ.image Subtype.val) := by
  rw [stencilCenter_def, Shepard.stencilBarycenter_def,
    Finset.card_image_of_injective σ Subtype.val_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

/-- Stencil radius scale $\delta_j = \max_{\boldsymbol{y} \in \sigma} \|\boldsymbol{y} -
\overline{\boldsymbol{x}}_j\|_2$ (returning `0` if $\sigma = \emptyset$). -/
noncomputable def stencilScale {R r : ℝ} (σ : Finset (Torus R r)) : ℝ :=
  if hσ : σ.Nonempty then
    σ.sup' hσ fun y ↦ ‖(y : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖
  else 0

theorem stencilScale_def {R r : ℝ} (σ : Finset (Torus R r)) :
    stencilScale σ =
      if hσ : σ.Nonempty then
        σ.sup' hσ fun y ↦ ‖(y : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖
      else 0 := by rfl

theorem stencilScale_nonneg {R r : ℝ} (σ : Finset (Torus R r)) : 0 ≤ stencilScale σ := by
  rw [stencilScale_def]
  split_ifs with hσ
  · obtain ⟨y, hy⟩ := hσ
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun z : Torus R r ↦ ‖(z : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖) hy)
  · exact le_rfl

/-- Strict positivity of `stencilScale σ` whenever `σ` contains at least two distinct nodes. -/
theorem stencilScale_pos_of_nontrivial {R r : ℝ} {σ : Finset (Torus R r)}
    (hσ : (σ : Set (Torus R r)).Nontrivial) : 0 < stencilScale σ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hσ
  have hne : (x : EuclideanSpace ℝ (Fin 3)) ≠ stencilCenter σ ∨
      (y : EuclideanSpace ℝ (Fin 3)) ≠ stencilCenter σ := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (h.1.trans h.2.symm))
  have hnonempty : σ.Nonempty := ⟨x, hx⟩
  simp only [stencilScale_def, hnonempty, ↓reduceDIte]
  rcases hne with hx0 | hy0
  · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hx0)).trans_le
      (Finset.le_sup' (fun z : Torus R r ↦ ‖(z : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖) hx)
  · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hy0)).trans_le
      (Finset.le_sup' (fun z : Torus R r ↦ ‖(z : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖) hy)

/-- Locally centered and isotropically scaled coordinates $\widehat{\boldsymbol{x}} =
(\boldsymbol{x} - \overline{\boldsymbol{x}}_j) / \delta_j$. -/
noncomputable def stencilScaledCoord {R r : ℝ} (σ : Finset (Torus R r)) (x : Torus R r) :
    EuclideanSpace ℝ (Fin 3) :=
  (stencilScale σ)⁻¹ • ((x : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ)

theorem stencilScaledCoord_def {R r : ℝ} (σ : Finset (Torus R r)) (x : Torus R r) :
    stencilScaledCoord σ x =
      (stencilScale σ)⁻¹ • ((x : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ) := by rfl

theorem norm_stencilScaledCoord_le_one {R r : ℝ} {σ : Finset (Torus R r)}
    (hσ : (σ : Set (Torus R r)).Nontrivial) {y : Torus R r} (hy : y ∈ σ) :
    ‖stencilScaledCoord σ y‖ ≤ 1 := by
  have hpos : 0 < stencilScale σ := stencilScale_pos_of_nontrivial hσ
  have hnonempty : σ.Nonempty := ⟨y, hy⟩
  rw [stencilScaledCoord_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_one₀ hpos]
  simp only [stencilScale_def, hnonempty, ↓reduceDIte]
  exact Finset.le_sup' (fun z : Torus R r ↦ ‖(z : EuclideanSpace ℝ (Fin 3)) - stencilCenter σ‖) hy

/-- Locally centered and scaled square reduced Vandermonde matrix
$(V_j)_{ik} = \beta_k(\widehat{\boldsymbol{x}}_{j,i})$. -/
noncomputable def scaledReducedVandermonde {R r : ℝ} {d m : ℕ} (σ : Finset (Torus R r))
    (eΞ : Fin m ≃ σ) (eB : Fin m ≃ reducedExponentFinset d) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦
    MvPolynomial.eval (WithLp.ofLp (stencilScaledCoord σ (eΞ i).1)) (torusMonomial (eB k).1)

theorem scaledReducedVandermonde_def {R r : ℝ} {d m : ℕ} (σ : Finset (Torus R r))
    (eΞ : Fin m ≃ σ) (eB : Fin m ≃ reducedExponentFinset d) :
    scaledReducedVandermonde σ eΞ eB =
      Matrix.of fun i k ↦
        MvPolynomial.eval (WithLp.ofLp (stencilScaledCoord σ (eΞ i).1))
          (torusMonomial (eB k).1) := by rfl

@[simp]
theorem scaledReducedVandermonde_apply {R r : ℝ} {d m : ℕ} (σ : Finset (Torus R r))
    (eΞ : Fin m ≃ σ) (eB : Fin m ≃ reducedExponentFinset d) (i k : Fin m) :
    scaledReducedVandermonde σ eΞ eB i k =
      MvPolynomial.eval (WithLp.ofLp (stencilScaledCoord σ (eΞ i).1))
        (torusMonomial (eB k).1) := by rfl

/-- Vector $\ell^\infty$-norm $\|\boldsymbol{v}\|_\infty = \max_i |v_i|$ on $\mathbb{R}^m$. -/
noncomputable def linftyVecNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ‖v‖

theorem linftyVecNorm_def {m : ℕ} (v : Fin m → ℝ) : linftyVecNorm v = ‖v‖ := by rfl

theorem linftyVecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ linftyVecNorm v :=
  norm_nonneg v

theorem linftyVecNorm_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : linftyVecNorm v = 0 ↔ v = 0 :=
  norm_eq_zero

/-- Matrix $\ell^\infty$-operator norm $\|M\|_\infty = \max_i \sum_k |M_{ik}|$ on
$\mathbb{R}^{m \times n}$. -/
noncomputable def linftyMatNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖M i k‖₊ : ℝ≥0) : ℝ)

theorem linftyMatNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    linftyMatNorm M = ((Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖M i k‖₊ : ℝ≥0) : ℝ) := by
  rfl

theorem linftyMatNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ linftyMatNorm M :=
  NNReal.coe_nonneg _

/-- Agreement of `linftyMatNorm` with the norm from `Matrix.linftyOpNormedAddCommGroup`. -/
theorem linftyMatNorm_eq_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
    ‖M‖ = linftyMatNorm M := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  rw [linftyMatNorm_def]
  exact Matrix.linfty_opNorm_def M

theorem linftyMatNorm_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    linftyMatNorm M = 0 ↔ M = 0 := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  rw [← linftyMatNorm_eq_norm, norm_eq_zero]

theorem linftyMatNorm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    linftyVecNorm (M *ᵥ v) ≤ linftyMatNorm M * linftyVecNorm v := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  rw [← linftyMatNorm_eq_norm, linftyVecNorm_def, linftyVecNorm_def]
  exact Matrix.linfty_opNorm_mulVec M v

/-- Relative $\Pi V = LU$ factorization residual
$r_j^{\mathrm{LU}} = \|\Pi V - L U\|_\infty / \|V\|_\infty$. -/
noncomputable def luFactResidual {m : ℕ} (P V L U : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  linftyMatNorm (P * V - L * U) / linftyMatNorm V

theorem luFactResidual_def {m : ℕ} (P V L U : Matrix (Fin m) (Fin m) ℝ) :
    luFactResidual P V L U = linftyMatNorm (P * V - L * U) / linftyMatNorm V := by rfl

theorem luFactResidual_nonneg {m : ℕ} (P V L U : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ luFactResidual P V L U :=
  div_nonneg (linftyMatNorm_nonneg _) (linftyMatNorm_nonneg _)

/-- Maximum normwise backward error
$\eta_j = \max_\nu \|V c_\nu - f_\nu\|_\infty / (\|V\|_\infty \|c_\nu\|_\infty +
\|f_\nu\|_\infty)$ across a finite family of test right-hand sides. -/
noncomputable def normwiseBackwardErr {m k : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (c f : Fin k → (Fin m → ℝ)) : ℝ :=
  if hk : 0 < k then
    (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun ν ↦
      linftyVecNorm (V *ᵥ c ν - f ν) /
        (linftyMatNorm V * linftyVecNorm (c ν) + linftyVecNorm (f ν))
  else 0

theorem normwiseBackwardErr_def {m k : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (c f : Fin k → (Fin m → ℝ)) :
    normwiseBackwardErr V c f =
      if hk : 0 < k then
        (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun ν ↦
          linftyVecNorm (V *ᵥ c ν - f ν) /
            (linftyMatNorm V * linftyVecNorm (c ν) + linftyVecNorm (f ν))
      else 0 := by rfl

theorem normwiseBackwardErr_nonneg {m k : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (c f : Fin k → (Fin m → ℝ)) : 0 ≤ normwiseBackwardErr V c f := by
  rw [normwiseBackwardErr_def]
  split_ifs with hk
  · exact (div_nonneg (linftyVecNorm_nonneg _)
      (add_nonneg (mul_nonneg (linftyMatNorm_nonneg _) (linftyVecNorm_nonneg _))
        (linftyVecNorm_nonneg _))).trans
      (Finset.le_sup' (fun ν : Fin k ↦ linftyVecNorm (V *ᵥ c ν - f ν) /
        (linftyMatNorm V * linftyVecNorm (c ν) + linftyVecNorm (f ν)))
        (Finset.mem_univ ⟨0, hk⟩))
  · exact le_rfl

/-- Sampled Lebesgue factor $\widehat{\lambda}_j = \max_{\boldsymbol{\xi} \in T}
\sum_{k=1}^{m_d} |\ell_{j,k}(\boldsymbol{\xi})|$ on a finite evaluation set $T$
(typically $Y_j \setminus \sigma_j$). -/
noncomputable def sampledLebesgueFactor {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) : ℝ :=
  if hT : T.Nonempty then T.sup' hT fun ξ ↦ stencilLebesgueSum huni ξ else 0

theorem sampledLebesgueFactor_def {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) :
    sampledLebesgueFactor huni T =
      if hT : T.Nonempty then T.sup' hT fun ξ ↦ stencilLebesgueSum huni ξ else 0 := by rfl

theorem sampledLebesgueFactor_nonneg {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) :
    0 ≤ sampledLebesgueFactor huni T := by
  rw [sampledLebesgueFactor_def]
  split_ifs with hT
  · obtain ⟨ξ, hξ⟩ := hT
    have hsum : 0 ≤ stencilLebesgueSum huni ξ := by
      rw [stencilLebesgueSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact hsum.trans (Finset.le_sup' (fun x ↦ stencilLebesgueSum huni x) hξ)
  · exact le_rfl

/-- Observed local perturbation amplification factor
$\mathcal{A}_j(\boldsymbol{\eta}) = \|P_j[f + \eta] - P_j[f]\|_{\ell^\infty(T)} /
\|\eta\|_{\ell^\infty(\sigma)}$ on $T$ (typically $Y_j \setminus \sigma_j$). -/
noncomputable def observedAmpFactor {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (_huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) (f η : Torus R r → ℝ) : ℝ :=
  (if hT : T.Nonempty then
    T.sup' hT fun ξ ↦ |localTorusInterp R r d σ (f + η) ξ - localTorusInterp R r d σ f ξ|
  else 0) /
  (if hσ : σ.Nonempty then σ.sup' hσ fun y ↦ |η y| else 0)

theorem observedAmpFactor_def {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) (f η : Torus R r → ℝ) :
    observedAmpFactor huni T f η =
      (if hT : T.Nonempty then
        T.sup' hT fun ξ ↦ |localTorusInterp R r d σ (f + η) ξ - localTorusInterp R r d σ f ξ|
      else 0) /
      (if hσ : σ.Nonempty then σ.sup' hσ fun y ↦ |η y| else 0) := by rfl

theorem observedAmpFactor_nonneg {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) (T : Finset (Torus R r)) (f η : Torus R r → ℝ) :
    0 ≤ observedAmpFactor huni T f η := by
  rw [observedAmpFactor_def]
  refine div_nonneg ?_ ?_
  · split_ifs with hT
    · obtain ⟨ξ, hξ⟩ := hT
      exact (abs_nonneg _).trans (Finset.le_sup'
        (fun x ↦ |localTorusInterp R r d σ (f + η) x - localTorusInterp R r d σ f x|) hξ)
    · exact le_rfl
  · split_ifs with hσ
    · obtain ⟨y, hy⟩ := hσ
      exact (abs_nonneg _).trans (Finset.le_sup' (fun z ↦ |η z|) hy)
    · exact le_rfl

/-- Discrete amplification bound: for any unisolvent stencil $\sigma$, nonempty test set $T$,
data function $f$, and perturbation $\eta$ nonzero on $\sigma$,
$\mathcal{A}_j(\boldsymbol{\eta}) \le \widehat{\lambda}_j$. -/
theorem observedAmpFactor_le_sampledLebesgueFactor {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (huni : IsTorusUnisolvent R r d σ) {T : Finset (Torus R r)} (hT : T.Nonempty)
    (f : Torus R r → ℝ) {η : Torus R r → ℝ} (hη : ∃ y ∈ σ, η y ≠ 0) :
    observedAmpFactor huni T f η ≤ sampledLebesgueFactor huni T := by
  obtain ⟨y₀, hy₀, hη₀⟩ := hη
  have hσ : σ.Nonempty := ⟨y₀, hy₀⟩
  set M : ℝ := σ.sup' hσ fun y ↦ |η y|
  have hM_pos : 0 < M :=
    (abs_pos.mpr hη₀).trans_le (Finset.le_sup' (fun y ↦ |η y|) hy₀)
  simp only [observedAmpFactor_def, sampledLebesgueFactor_def, hT, hσ, ↓reduceDIte]
  refine (div_le_iff₀ hM_pos).mpr ?_
  refine Finset.sup'_le hT _ fun ξ hξ ↦ ?_
  rw [localTorusInterp_add, Pi.add_apply, add_sub_cancel_left,
    localTorusInterp_eq_sum_nodalBasis huni η ξ]
  have hle_sum : |∑ k : σ, η k.1 * (Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| ≤
      ∑ k : σ, |η k.1| * |(Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| := by
    calc |∑ k : σ, η k.1 * (Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ|
        ≤ ∑ k : σ, |η k.1 * (Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : σ, |η k.1| * |(Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
  have hle_M : ∑ k : σ, |η k.1| * |(Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| ≤
      stencilLebesgueSum huni ξ * M := by
    rw [stencilLebesgueSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm |(Submodule.IsUnisolvent.nodalBasis huni k : Torus R r → ℝ) ξ| M]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun y ↦ |η y|) k.2) (abs_nonneg _)
  have hle_lam : stencilLebesgueSum huni ξ ≤ T.sup' hT fun x ↦ stencilLebesgueSum huni x :=
    Finset.le_sup' (fun x ↦ stencilLebesgueSum huni x) hξ
  exact hle_sum.trans (hle_M.trans (mul_le_mul_of_nonneg_right hle_lam hM_pos.le))

/-! ### 4. Section 5 CFD Orthonormal Tangent Frame and Error Dominance -/

/-- Section 5 CFD toroidal parametrization
$X(\alpha, \beta) = ((R + r\cos\beta)\cos\alpha, (R + r\cos\beta)\sin\alpha, r\sin\beta)$
with $\alpha$ as toroidal angle and $\beta$ as poloidal angle. -/
noncomputable def cfdParam (R r α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(R + r * Real.cos β) * Real.cos α,
      (R + r * Real.cos β) * Real.sin α,
      r * Real.sin β]

theorem cfdParam_def (R r α β : ℝ) :
    cfdParam R r α β =
      WithLp.toLp 2
        ![(R + r * Real.cos β) * Real.cos α,
          (R + r * Real.cos β) * Real.sin α,
          r * Real.sin β] := by rfl

@[simp]
theorem cfdParam_eq_torusParamRaw (R r α β : ℝ) :
    cfdParam R r α β = torusParamRaw R r (WithLp.toLp 2 ![β, α]) := by
  ext i
  fin_cases i <;> simp [cfdParam_def, torusParamRaw_def]

/-- Every point of `cfdParam R r` lies on `torusSet R r` for $0 \le r \le R$. -/
theorem cfdParam_mem_torusSet {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (α β : ℝ) :
    cfdParam R r α β ∈ torusSet R r := by
  rw [cfdParam_eq_torusParamRaw]
  exact torusParamRaw_mem_torusSet hRr hr _

/-- Major radius $R = 3$ used in the Section 5 CFD experiment. -/
def cfdR : ℝ := 3

/-- Minor radius $r = 1$ used in the Section 5 CFD experiment. -/
def cfdr : ℝ := 1

/-- Every point of `cfdParam 3 1` lies on `torusSet 3 1`. -/
theorem cfdParam_three_one_mem_torusSet (α β : ℝ) :
    cfdParam cfdR cfdr α β ∈ torusSet cfdR cfdr :=
  cfdParam_mem_torusSet (by norm_num [cfdR, cfdr]) (by norm_num [cfdr]) α β

/-- First unit tangent vector $\boldsymbol{e}_\alpha(\alpha) = (-\sin\alpha, \cos\alpha, 0)$. -/
noncomputable def cfdTangentAlpha (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin α, Real.cos α, 0]

theorem cfdTangentAlpha_def (α : ℝ) :
    cfdTangentAlpha α = WithLp.toLp 2 ![-Real.sin α, Real.cos α, 0] := by rfl

/-- Second unit tangent vector $\boldsymbol{e}_\beta(\alpha, \beta) =
(-\sin\beta \cos\alpha, -\sin\beta \sin\alpha, \cos\beta)$. -/
noncomputable def cfdTangentBeta (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin β * Real.cos α, -Real.sin β * Real.sin α, Real.cos β]

theorem cfdTangentBeta_def (α β : ℝ) :
    cfdTangentBeta α β =
      WithLp.toLp 2 ![-Real.sin β * Real.cos α, -Real.sin β * Real.sin α, Real.cos β] := by rfl

private lemma cfdParam_eq_comp_alpha (R r β : ℝ) :
    (fun t ↦ cfdParam R r t β) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun t i ↦ match i with
          | 0 => (R + r * Real.cos β) * Real.cos t
          | 1 => (R + r * Real.cos β) * Real.sin t
          | 2 => r * Real.sin β := by
  ext t i
  fin_cases i <;> simp [PiLp.coe_symm_continuousLinearEquiv]

private lemma cfdParam_eq_comp_beta (R r α : ℝ) :
    (fun t ↦ cfdParam R r α t) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun t i ↦ match i with
          | 0 => (R + r * Real.cos t) * Real.cos α
          | 1 => (R + r * Real.cos t) * Real.sin α
          | 2 => r * Real.sin t := by
  ext t i
  fin_cases i <;> simp [PiLp.coe_symm_continuousLinearEquiv]

/-- Partial derivative of `cfdParam R r · β` with respect to $\alpha$. -/
theorem hasDerivAt_cfdParam_alpha (R r α β : ℝ) :
    HasDerivAt (fun t ↦ cfdParam R r t β)
      ((R + r * Real.cos β) • cfdTangentAlpha α) α := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let f : ℝ → Fin 3 → ℝ := fun t i ↦ match i with
    | 0 => (R + r * Real.cos β) * Real.cos t
    | 1 => (R + r * Real.cos β) * Real.sin t
    | 2 => r * Real.sin β
  let f' : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => (R + r * Real.cos β) * (-Real.sin α)
    | 1 => (R + r * Real.cos β) * Real.cos α
    | 2 => 0
  have hf : HasDerivAt f f' α := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [f, f'] using (Real.hasDerivAt_cos α).const_mul (R + r * Real.cos β)
    · simpa [f, f'] using (Real.hasDerivAt_sin α).const_mul (R + r * Real.cos β)
    · simpa [f, f'] using hasDerivAt_const α (r * Real.sin β)
  have heq : (fun t ↦ cfdParam R r t β) = e ∘ f := cfdParam_eq_comp_alpha R r β
  have hder : e f' = (R + r * Real.cos β) • cfdTangentAlpha α := by
    ext i
    fin_cases i <;> simp [e, f', cfdTangentAlpha_def]
  rw [heq, ← hder]
  exact e.hasFDerivAt.comp_hasDerivAt α hf

/-- Partial derivative of `cfdParam R r α ·` with respect to $\beta$. -/
theorem hasDerivAt_cfdParam_beta (R r α β : ℝ) :
    HasDerivAt (fun t ↦ cfdParam R r α t) (r • cfdTangentBeta α β) β := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let f : ℝ → Fin 3 → ℝ := fun t i ↦ match i with
    | 0 => (R + r * Real.cos t) * Real.cos α
    | 1 => (R + r * Real.cos t) * Real.sin α
    | 2 => r * Real.sin t
  let f' : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => r * (-Real.sin β * Real.cos α)
    | 1 => r * (-Real.sin β * Real.sin α)
    | 2 => r * Real.cos β
  have hf : HasDerivAt f f' β := by
    rw [hasDerivAt_pi]
    intro i
    have hrad : HasDerivAt (fun t ↦ R + r * Real.cos t) (-r * Real.sin β) β := by
      simpa using ((Real.hasDerivAt_cos β).const_mul r).const_add R
    fin_cases i
    · simpa [f, f', mul_assoc, mul_comm, mul_left_comm] using hrad.mul_const (Real.cos α)
    · simpa [f, f', mul_assoc, mul_comm, mul_left_comm] using hrad.mul_const (Real.sin α)
    · simpa [f, f'] using (Real.hasDerivAt_sin β).const_mul r
  have heq : (fun t ↦ cfdParam R r α t) = e ∘ f := cfdParam_eq_comp_beta R r α
  have hder : e f' = r • cfdTangentBeta α β := by
    ext i
    fin_cases i <;> simp [e, f', cfdTangentBeta_def]
  rw [heq, ← hder]
  exact e.hasFDerivAt.comp_hasDerivAt β hf

/-- Orthonormality of the toroidal tangent frame $\{\boldsymbol{e}_\alpha, \boldsymbol{e}_\beta\}$
in $\mathbb{R}^3$. -/
theorem orthonormal_cfdFrame (α β : ℝ) :
    Orthonormal ℝ ![cfdTangentAlpha α, cfdTangentBeta α β] := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [cfdTangentAlpha_def, cfdTangentBeta_def, RCLike.inner_apply, sq_abs]
  · ring
  · ring
  · simp only [mul_pow, sq_abs]
    have hα := Real.cos_sq_add_sin_sq α
    have hβ := Real.sin_sq_add_cos_sq β
    linear_combination Real.sin β ^ 2 * hα + hβ

/-- Characterization of $\boldsymbol{X}_\alpha$, its positive norm $R + r\cos\beta > 0$, and the
unit tangent vector $\boldsymbol{e}_\alpha = \boldsymbol{X}_\alpha / \|\boldsymbol{X}_\alpha\|_2$
for $0 < r < R$. -/
theorem cfdPartialAlpha_eq {R r : ℝ} (hRr : r < R) (hr : 0 < r) (α β : ℝ) :
    deriv (fun t ↦ cfdParam R r t β) α = (R + r * Real.cos β) • cfdTangentAlpha α ∧
      0 < R + r * Real.cos β ∧
      ‖deriv (fun t ↦ cfdParam R r t β) α‖ = R + r * Real.cos β ∧
      (‖deriv (fun t ↦ cfdParam R r t β) α‖)⁻¹ • deriv (fun t ↦ cfdParam R r t β) α =
        cfdTangentAlpha α := by
  have hderiv : deriv (fun t ↦ cfdParam R r t β) α =
      (R + r * Real.cos β) • cfdTangentAlpha α :=
    (hasDerivAt_cfdParam_alpha R r α β).deriv
  have hpos : 0 < R + r * Real.cos β := by nlinarith [Real.neg_one_le_cos β]
  have hunit : ‖cfdTangentAlpha α‖ = 1 := (orthonormal_cfdFrame α β).1 0
  have hnorm : ‖deriv (fun t ↦ cfdParam R r t β) α‖ = R + r * Real.cos β := by
    rw [hderiv, norm_smul, Real.norm_of_nonneg hpos.le, hunit, mul_one]
  refine ⟨hderiv, hpos, hnorm, ?_⟩
  rw [hnorm, hderiv, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Characterization of $\boldsymbol{X}_\beta$, its positive norm $r > 0$, and the unit tangent
vector $\boldsymbol{e}_\beta = \boldsymbol{X}_\beta / \|\boldsymbol{X}_\beta\|_2$ for
$0 < r$. -/
theorem cfdPartialBeta_eq {R r : ℝ} (hr : 0 < r) (α β : ℝ) :
    deriv (fun t ↦ cfdParam R r α t) β = r • cfdTangentBeta α β ∧
      0 < r ∧
      ‖deriv (fun t ↦ cfdParam R r α t) β‖ = r ∧
      (‖deriv (fun t ↦ cfdParam R r α t) β‖)⁻¹ • deriv (fun t ↦ cfdParam R r α t) β =
        cfdTangentBeta α β := by
  have hderiv : deriv (fun t ↦ cfdParam R r α t) β = r • cfdTangentBeta α β :=
    (hasDerivAt_cfdParam_beta R r α β).deriv
  have hunit : ‖cfdTangentBeta α β‖ = 1 := (orthonormal_cfdFrame α β).1 1
  have hnorm : ‖deriv (fun t ↦ cfdParam R r α t) β‖ = r := by
    rw [hderiv, norm_smul, Real.norm_of_nonneg hr.le, hunit, mul_one]
  refine ⟨hderiv, hr, hnorm, ?_⟩
  rw [hnorm, hderiv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Orthonormal tangent velocity lifting
$\boldsymbol{\mathcal{U}} = u \boldsymbol{e}_\alpha + v \boldsymbol{e}_\beta$ in $\mathbb{R}^3$.
-/
noncomputable def cfdVectorField (u v α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  u • cfdTangentAlpha α + v • cfdTangentBeta α β

theorem cfdVectorField_def (u v α β : ℝ) :
    cfdVectorField u v α β = u • cfdTangentAlpha α + v • cfdTangentBeta α β := by rfl

/-- Exact velocity magnitude identity $\|\boldsymbol{\mathcal{U}}\|_2 = \sqrt{u^2 + v^2}$ from
orthonormality of $\{\boldsymbol{e}_\alpha, \boldsymbol{e}_\beta\}$. -/
theorem norm_cfdVectorField (u v α β : ℝ) :
    ‖cfdVectorField u v α β‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  have horth := orthonormal_cfdFrame α β
  have h00 : ‖cfdTangentAlpha α‖ = 1 := horth.1 0
  have h11 : ‖cfdTangentBeta α β‖ = 1 := horth.1 1
  have h01 : inner ℝ (cfdTangentAlpha α) (cfdTangentBeta α β) = 0 :=
    horth.2 (by decide : (0 : Fin 2) ≠ 1)
  have hsq : ‖cfdVectorField u v α β‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [cfdVectorField_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, h00, h11, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, h01]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact vector-field error identity
$\|\boldsymbol{\mathcal{U}} - \boldsymbol{\mathcal{U}}_h\|_2 =
\sqrt{(u - u_h)^2 + (v - v_h)^2}$. -/
theorem norm_cfdVectorField_sub (u v u_h v_h α β : ℝ) :
    ‖cfdVectorField u v α β - cfdVectorField u_h v_h α β‖ =
      Real.sqrt ((u - u_h) ^ 2 + (v - v_h) ^ 2) := by
  have hsub : cfdVectorField u v α β - cfdVectorField u_h v_h α β =
      cfdVectorField (u - u_h) (v - v_h) α β := by
    simp only [cfdVectorField_def, sub_smul]
    abel
  rw [hsub, norm_cfdVectorField]

/-- Pointwise reverse triangle inequality dominance
$\bigl|\|\boldsymbol{\mathcal{U}}\|_2 - \|\boldsymbol{\mathcal{U}}_h\|_2\bigr| \le
\|\boldsymbol{\mathcal{U}} - \boldsymbol{\mathcal{U}}_h\|_2$. -/
theorem abs_norm_sub_norm_le_cfd (u v u_h v_h α β : ℝ) :
    |‖cfdVectorField u v α β‖ - ‖cfdVectorField u_h v_h α β‖| ≤
      ‖cfdVectorField u v α β - cfdVectorField u_h v_h α β‖ :=
  abs_norm_sub_norm_le _ _

/-- Dominance of $E_{\max}$ for reconstructed velocity magnitudes over the full tangent-field error
on any nonempty finite validation grid. -/
theorem maxErr_cfdMag_le_vec {n : ℕ} (hn : 0 < n) (α β u v u_h v_h : Fin n → ℝ) :
    maxPointwiseErr (fun i ↦
        |‖cfdVectorField (u i) (v i) (α i) (β i)‖ -
          ‖cfdVectorField (u_h i) (v_h i) (α i) (β i)‖|) ≤
      maxPointwiseErr (fun i ↦
        ‖cfdVectorField (u i) (v i) (α i) (β i) -
          cfdVectorField (u_h i) (v_h i) (α i) (β i)‖) := by
  rw [maxPointwiseErr_of_pos hn, maxPointwiseErr_of_pos hn]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  exact (abs_norm_sub_norm_le_cfd (u i) (v i) (u_h i) (v_h i) (α i) (β i)).trans
    (Finset.le_sup' (fun j : Fin n ↦
      ‖cfdVectorField (u j) (v j) (α j) (β j) -
        cfdVectorField (u_h j) (v_h j) (α j) (β j)‖) hi)

/-- Dominance of $E_{\mathrm{mean}}$ for reconstructed velocity magnitudes over the full
tangent-field error on any nonempty finite validation grid. -/
theorem meanErr_cfdMag_le_vec {n : ℕ} (hn : 0 < n) (α β u v u_h v_h : Fin n → ℝ) :
    meanPointwiseErr n (fun i ↦
        |‖cfdVectorField (u i) (v i) (α i) (β i)‖ -
          ‖cfdVectorField (u_h i) (v_h i) (α i) (β i)‖|) ≤
      meanPointwiseErr n (fun i ↦
        ‖cfdVectorField (u i) (v i) (α i) (β i) -
          cfdVectorField (u_h i) (v_h i) (α i) (β i)‖) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [meanPointwiseErr_def, meanPointwiseErr_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  exact Finset.sum_le_sum fun i _ ↦
    abs_norm_sub_norm_le_cfd (u i) (v i) (u_h i) (v_h i) (α i) (β i)

/-- Dominance of $E_{\mathrm{RMS}}$ for reconstructed velocity magnitudes over the full
tangent-field error on any nonempty finite validation grid. -/
theorem rmsErr_cfdMag_le_vec {n : ℕ} (hn : 0 < n) (α β u v u_h v_h : Fin n → ℝ) :
    rmsPointwiseErr n (fun i ↦
        |‖cfdVectorField (u i) (v i) (α i) (β i)‖ -
          ‖cfdVectorField (u_h i) (v_h i) (α i) (β i)‖|) ≤
      rmsPointwiseErr n (fun i ↦
        ‖cfdVectorField (u i) (v i) (α i) (β i) -
          cfdVectorField (u_h i) (v_h i) (α i) (β i)‖) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [rmsPointwiseErr_def, rmsPointwiseErr_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_norm_sub_norm_le_cfd (u i) (v i) (u_h i) (v_h i) (α i) (β i)) 2

end Papers.arxiv_2609_02259

end
