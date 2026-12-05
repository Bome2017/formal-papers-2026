module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Probability.Distributions.Elliptical
public import PaperLib.Probability.Distributions.EllipticalDensity
public import PaperLib.Probability.Moments.SphericalRadialMoments
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.Distributions.SphereFourthMoments
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Elliptically Symmetric Models, Stochastic Representation, and Slepian–Bangs Formula

Formalizes Section IV-D, Eqs. (10)–(14) (`paper4.tex`, lines 423–490) of Jean-Pierre Delmas and
Habti Abeida, *The Gaussian data assumption does not always lead to the largest CRB*
(`arXiv:2604.06974v2`).

## Main declarations

* `ellipticalDelta`, `ellipticalPDF`, `ellipticalPDF_eq_ellipticalPDFReal`, `radialPDF`,
  `ellipticalPhi`, `ellipticalA0`, `ellipticalA1`, `ellipticalA2`, `covBasisM1`, `covBasisM2`,
  `ellipticalFIM11`, `ellipticalFIM22OfCoeffs`, `ellipticalFIM22`: core densities, score
  generator, and Slepian–Bangs coefficients and Fisher information blocks (Eqs. (10), (12)–(14)).
* `stdRadialMeasure`, `ellipticalRadialLawMeasure`, `ellipticalRadialLawMeasure_eq_withDensity`,
  `ellipticalRadialLawMeasure_eq_ellipticalMeasure`, `ellipticalRadialLawMeasure_isEllipticalWith`,
  `ellipticalMeasure_map_mahalanobis`: canonical stochastic representation (Eq. (11)) and
  Mahalanobis squared-norm law (Eq. (12)).
* `integral_coord_stdRadialMeasure_eq_zero`, `integrable_coord_mul_stdRadialMeasure`,
  `integral_coord_mul_stdRadialMeasure`, `cov_stdRadialMeasure_eq_one_iff`,
  `covMatrix_stdRadialMeasure_eq_one_iff`: zero-mean coordinate moments and equivalence between
  the unit-covariance constraint $\mathrm{Cov}(\mathbf{y}) = \mathbf{I}_n$ and
  $\mathrm{E}[\mathcal{Q}] = n$.
* `ellipticalLocScore`, `ellipticalCovScore`, `ellipticalLocScore_neg`, `ellipticalCovScore_neg`,
  `ellipticalLocScore_ellipticalCovScore_crossFIM_eq_zero`, `ellipticalFIM11_eq_integral_score`,
  `ellipticalFIM22_eq_integral_score`, `ellipticalFIM11_eq_integral_ellipticalRadialLawMeasure`,
  `ellipticalFIM22_eq_integral_ellipticalRadialLawMeasure`: score parity, cross-FIM decoupling, and
  standardized/observation-space score-integral derivations of Eqs. (13)–(14).
* `gaussianGenerator`, `ellipticalFIM11_gaussianGenerator_eq_mul`,
  `ellipticalFIM22_gaussianGenerator_eq_smul_kronecker`: Gaussian density generator, radial moments,
  and Slepian–Bangs specializations matching the Gaussian FIM blocks.

## Source correspondence

* Section IV-D, Eqs. (10)–(14), lines 423–490 of `paper4.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal InnerProductSpace

/-! ### 1. Core elliptical densities, coefficients, and Slepian–Bangs matrices -/

/-- Spherical normalizing constant $\delta_n = \Gamma(n/2) / \pi^{n/2}$. -/
def ellipticalDelta (n : ℕ) : ℝ := Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2)

/-- Definitional expansion of `ellipticalDelta`. -/
theorem ellipticalDelta_def (n : ℕ) :
    ellipticalDelta n = Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) := by rfl

/-- For `0 < n`, the spherical normalizing constant $\delta_n$ is strictly positive. -/
theorem ellipticalDelta_pos {n : ℕ} (hn : 0 < n) : 0 < ellipticalDelta n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- For `0 < n`, $\delta_n \ne 0$. -/
theorem ellipticalDelta_ne_zero {n : ℕ} (hn : 0 < n) : ellipticalDelta n ≠ 0 :=
  (ellipticalDelta_pos hn).ne'

/-- Elliptically symmetric probability density function (Eq. (10)). -/
def ellipticalPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  S.det ^ (-(2⁻¹ : ℝ)) * g ((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m)))

/-- Evaluation of `ellipticalPDF`. -/
theorem ellipticalPDF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (x : ι → ℝ) :
    ellipticalPDF m S g x = S.det ^ (-(2⁻¹ : ℝ)) * g ((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m))) := by rfl

/-- An elliptically symmetric density is symmetric about its mean vector $\mathbf{m}$. -/
theorem ellipticalPDF_symm_about_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (u : ι → ℝ) :
    ellipticalPDF m S g (m + u) = ellipticalPDF m S g (m - u) := by
  have h2 : m - u - m = -u := sub_right_comm m u m |>.trans (by simp)
  simp only [ellipticalPDF_apply, add_sub_cancel_left, h2, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]

/-- Bridge between `ellipticalPDF` and `PaperLib`'s `ProbabilityTheory.ellipticalPDFReal`. -/
theorem ellipticalPDF_eq_ellipticalPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (x : ι → ℝ) :
    ellipticalPDF m S g x =
      ProbabilityTheory.ellipticalPDFReal (WithLp.toLp 2 m) S g (WithLp.toLp 2 x) := by
  rw [ellipticalPDF_apply, ProbabilityTheory.ellipticalPDFReal_apply]
  have hinner :
      ⟪WithLp.toLp 2 x - WithLp.toLp 2 m,
          S⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 m)⟫_ℝ =
        (x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_sub, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, show -(2⁻¹ : ℝ) = -(1 : ℝ) / 2 by norm_num]

/-- Radial quadratic-form density $p(q) = \delta_n^{-1} q^{n/2 - 1} g(q)$ on $(0, \infty)$
and $0$ on $(-\infty, 0]$ (Eq. (12)). -/
def radialPDF (n : ℕ) (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  if 0 < q then (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) * g q else 0

/-- Definitional expansion of `radialPDF`. -/
theorem radialPDF_def (n : ℕ) (g : ℝ → ℝ) (q : ℝ) :
    radialPDF n g q =
      if 0 < q then (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) * g q else 0 := by rfl

/-- Formula for `radialPDF` at strictly positive arguments `0 < q`. -/
@[simp, grind =]
theorem radialPDF_of_pos {n : ℕ} {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q) :
    radialPDF n g q = (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) * g q := by
  simp [radialPDF_def, hq]

/-- Formula for `radialPDF` at nonpositive arguments `q ≤ 0`. -/
@[simp, grind =]
theorem radialPDF_of_nonpos {n : ℕ} {g : ℝ → ℝ} {q : ℝ} (hq : q ≤ 0) : radialPDF n g q = 0 := by
  simp [radialPDF_def, not_lt.mpr hq]

/-- Positivity of `radialPDF n g q` for `0 < n`, `0 < q`, and `0 < g q`. -/
theorem radialPDF_pos {n : ℕ} {g : ℝ → ℝ} {q : ℝ} (hn : 0 < n) (hq : 0 < q) (hg : 0 < g q) :
    0 < radialPDF n g q := by
  rw [radialPDF_of_pos hq]
  have hδ := ellipticalDelta_pos hn
  have hpow : 0 < q ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hq _
  positivity

/-- Nonnegativity of `radialPDF n g q` when `0 < n` and `g` is nonnegative on `(0, ∞)`. -/
theorem radialPDF_nonneg {n : ℕ} {g : ℝ → ℝ} (hn : 0 < n) (hg : ∀ t > 0, 0 ≤ g t) (q : ℝ) :
    0 ≤ radialPDF n g q := by
  by_cases hq : 0 < q
  · rw [radialPDF_of_pos hq]
    have hδ := ellipticalDelta_pos hn
    exact mul_nonneg (by positivity) (hg q hq)
  · rw [radialPDF_of_nonpos (not_lt.mp hq)]

/-- Measurability of `radialPDF n g` when `g` is measurable. -/
@[fun_prop]
theorem measurable_radialPDF (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (radialPDF n g) := by
  have heq : radialPDF n g =
      fun q ↦ if 0 < q then (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) * g q else 0 :=
    funext (radialPDF_def n g)
  rw [heq]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- The radial density integrates to $1$ on $(0, \infty)$ iff $g$ satisfies the normalizing
constraint $\int_0^\infty t^{n/2 - 1} g(t)\,dt = \delta_n$. -/
theorem integral_radialPDF_eq_one_iff {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q = 1 ↔
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * g t = ellipticalDelta n := by
  have hcongr : ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q =
      (ellipticalDelta n)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * g t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ by rw [radialPDF_of_pos hq, mul_assoc]
  rw [hcongr, inv_mul_eq_iff_eq_mul₀ (ellipticalDelta_ne_zero hn), mul_one]

/-- Score generator $\varphi(t) = -\frac{2}{g(t)}\frac{dg(t)}{dt}$. -/
def ellipticalPhi (g : ℝ → ℝ) (t : ℝ) : ℝ := -2 * deriv g t / g t

/-- Definitional expansion of `ellipticalPhi`. -/
theorem ellipticalPhi_def (g : ℝ → ℝ) (t : ℝ) : ellipticalPhi g t = -2 * deriv g t / g t := by rfl

/-- Measurability of `ellipticalPhi g` when `g` is measurable. -/
@[fun_prop]
theorem measurable_ellipticalPhi {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (ellipticalPhi g) := by
  have heq : ellipticalPhi g = fun t ↦ -2 * deriv g t / g t := funext (ellipticalPhi_def g)
  rw [heq]; exact ((measurable_deriv g).const_mul (-2)).div hg

/-- Slepian–Bangs location coefficient $a_{0,n}(g)$. -/
def ellipticalA0 (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi g q) ^ 2 * radialPDF n g q) / (n : ℝ)

/-- Definitional expansion of `ellipticalA0`. -/
theorem ellipticalA0_def (n : ℕ) (g : ℝ → ℝ) :
    ellipticalA0 n g =
      (∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi g q) ^ 2 * radialPDF n g q) / (n : ℝ) := by
  rfl

/-- First Slepian–Bangs covariance coefficient $a_{1,n}(g)$. -/
def ellipticalA1 (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (ellipticalPhi g q) ^ 2 * radialPDF n g q) /
    ((n : ℝ) * ((n : ℝ) + 2))

/-- Definitional expansion of `ellipticalA1`. -/
theorem ellipticalA1_def (n : ℕ) (g : ℝ → ℝ) :
    ellipticalA1 n g =
      (2⁻¹ : ℝ) * (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (ellipticalPhi g q) ^ 2 * radialPDF n g q) /
        ((n : ℝ) * ((n : ℝ) + 2)) := by rfl

/-- Second Slepian–Bangs covariance coefficient $a_{2,n}(g) = \frac{1}{4}(2 a_{1,n}(g) - 1)$. -/
def ellipticalA2 (n : ℕ) (g : ℝ → ℝ) : ℝ := (4⁻¹ : ℝ) * (2 * ellipticalA1 n g - 1)

/-- Definitional expansion of `ellipticalA2`. -/
theorem ellipticalA2_def (n : ℕ) (g : ℝ → ℝ) :
    ellipticalA2 n g = (4⁻¹ : ℝ) * (2 * ellipticalA1 n g - 1) := by rfl

/-- Pointwise identity $(q \varphi(q)) p(q) = -2\delta_n^{-1} q^{n/2} g'(q)$ for $q > 0$ and
$g(q) \ne 0$. -/
theorem mul_ellipticalPhi_mul_radialPDF {n : ℕ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hg : g q ≠ 0) :
    (q * ellipticalPhi g q) * radialPDF n g q =
      -2 * (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2) * deriv g q := by
  rw [ellipticalPhi_def, radialPDF_of_pos hq]
  have hpow : q * q ^ ((n : ℝ) / 2 - 1) = q ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_sub_one hq.ne', mul_div_cancel₀ _ hq.ne']
  calc
    (q * (-2 * deriv g q / g q)) * ((ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) * g q)
      = -2 * (ellipticalDelta n)⁻¹ * (q * q ^ ((n : ℝ) / 2 - 1)) * (deriv g q / g q * g q) := by
        ring
    _ = -2 * (ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2) * deriv g q := by
        rw [hpow, div_mul_cancel₀ _ hg]

/-- Slepian–Bangs location Fisher information block (Eq. (13)). -/
def ellipticalFIM11 {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (g : ℝ → ℝ) (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) : Matrix q₁ q₁ ℝ :=
  ellipticalA0 n g • (dmᵀ * S⁻¹ * dm)

/-- First covariance FIM basis matrix in the Slepian–Bangs formula (Eq. (14)). -/
def covBasisM1 {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) : Matrix q₂ q₂ ℝ :=
  dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS

/-- Definitional expansion of `covBasisM1`. -/
theorem covBasisM1_def {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    covBasisM1 dvecS S = dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS := by rfl

/-- Second covariance FIM basis matrix in the Slepian–Bangs formula (Eq. (14)). -/
def covBasisM2 {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) : Matrix q₂ q₂ ℝ :=
  dvecSᵀ * Matrix.vecMulVec S⁻¹.vec S⁻¹.vec * dvecS

/-- Definitional expansion of `covBasisM2`. -/
theorem covBasisM2_def {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    covBasisM2 dvecS S = dvecSᵀ * Matrix.vecMulVec S⁻¹.vec S⁻¹.vec * dvecS := by rfl

/-- Slepian–Bangs covariance FIM block with general coefficients $(a_1, a_2)$ (Eq. (14)). -/
def ellipticalFIM22OfCoeffs {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ : ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) : Matrix q₂ q₂ ℝ :=
  a₁ • covBasisM1 dvecS S + a₂ • covBasisM2 dvecS S

/-- Definitional expansion of `ellipticalFIM22OfCoeffs`. -/
theorem ellipticalFIM22OfCoeffs_def {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ : ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM22OfCoeffs a₁ a₂ dvecS S =
      a₁ • covBasisM1 dvecS S + a₂ • covBasisM2 dvecS S := by rfl

/-- Slepian–Bangs covariance Fisher information block (Eq. (14)). -/
def ellipticalFIM22 {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (g : ℝ → ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) : Matrix q₂ q₂ ℝ :=
  ellipticalA1 n g • covBasisM1 dvecS S + ellipticalA2 n g • covBasisM2 dvecS S

/-- Definitional expansion of `ellipticalFIM22`. -/
theorem ellipticalFIM22_def {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (g : ℝ → ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM22 n g dvecS S =
      ellipticalA1 n g • covBasisM1 dvecS S + ellipticalA2 n g • covBasisM2 dvecS S := by rfl

/-- `ellipticalFIM22` is `ellipticalFIM22OfCoeffs` applied to `ellipticalA1` and `ellipticalA2`. -/
theorem ellipticalFIM22_eq_ofCoeffs {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (g : ℝ → ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM22 n g dvecS S =
      ellipticalFIM22OfCoeffs (ellipticalA1 n g) (ellipticalA2 n g) dvecS S := by
  rw [ellipticalFIM22_def, ellipticalFIM22OfCoeffs_def]

section BasisMatrixPositivity
variable {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-definite $\mathbf{\Sigma}$, `covBasisM1 dvecS S` is positive semidefinite. -/
theorem posSemidef_covBasisM1 (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (covBasisM1 dvecS S).PosSemidef := by
  rw [covBasisM1_def]
  exact (hS.inv.kronecker hS.inv).posSemidef.conjTranspose_mul_mul_same dvecS

/-- For positive-definite $\mathbf{\Sigma}$, `covBasisM1 dvecS S` is symmetric. -/
theorem isSymm_covBasisM1 (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (covBasisM1 dvecS S).IsSymm :=
  (posSemidef_covBasisM1 dvecS hS).isHermitian

/-- For positive-definite $\mathbf{\Sigma}$ and injective `dvecS.mulVec`, `covBasisM1 dvecS S` is
positive definite. -/
theorem posDef_covBasisM1 [Fintype q₂] (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hd : Function.Injective dvecS.mulVec) :
    (covBasisM1 dvecS S).PosDef := by
  rw [covBasisM1_def]; exact (hS.inv.kronecker hS.inv).conjTranspose_mul_mul_same hd

/-- `covBasisM2 dvecS S` is always positive semidefinite. -/
theorem posSemidef_covBasisM2 (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    (covBasisM2 dvecS S).PosSemidef := by
  rw [covBasisM2_def]
  exact (by simpa using Matrix.posSemidef_vecMulVec_self_star S⁻¹.vec :
    (Matrix.vecMulVec S⁻¹.vec S⁻¹.vec).PosSemidef).conjTranspose_mul_mul_same dvecS

/-- `covBasisM2 dvecS S` is always symmetric. -/
theorem isSymm_covBasisM2 (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    (covBasisM2 dvecS S).IsSymm :=
  (posSemidef_covBasisM2 dvecS S).isHermitian
end BasisMatrixPositivity

/-! ### 2. Canonical stochastic representation and radial law (Eqs. (11)–(12)) -/

/-- Normalized spherical measure
$\mathrm{d}P_y(\mathbf{y}) = g(\|\mathbf{y}\|^2)\,\mathrm{d}\mathbf{y}$ on $\mathbb{R}^\iota$. -/
abbrev stdRadialMeasure (ι : Type*) [Fintype ι] (g : ℝ → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  let _ := Classical.decEq ι
  ProbabilityTheory.ellipticalMeasure (0 : EuclideanSpace ℝ ι) 1 g

/-- Definitional expansion of `stdRadialMeasure`. -/
theorem stdRadialMeasure_def (ι : Type*) [Fintype ι] (g : ℝ → ℝ) :
    stdRadialMeasure ι g =
      volume.withDensity fun y : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (g (‖y‖ ^ 2)) := by
  let _ := Classical.decEq ι
  change ProbabilityTheory.ellipticalMeasure (0 : EuclideanSpace ℝ ι) 1 g = _
  rw [ProbabilityTheory.ellipticalMeasure_def]
  congr 1; ext y; exact ProbabilityTheory.ellipticalPDF_zero_one g y

/-- `stdRadialMeasure ι g` is spherically symmetric on `EuclideanSpace ℝ ι`. -/
theorem isSphericallySymmetric_stdRadialMeasure (ι : Type*) [Fintype ι] (g : ℝ → ℝ) :
    ProbabilityTheory.IsSphericallySymmetric (stdRadialMeasure ι g) := by
  let _ := Classical.decEq ι
  exact ProbabilityTheory.isSphericallySymmetric_ellipticalMeasure_zero_one g

/-- Bridge between `stdRadialMeasure` and `ProbabilityTheory.ellipticalMeasure 0 1` for an
arbitrary `[DecidableEq ι]` instance. -/
theorem stdRadialMeasure_eq_ellipticalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ → ℝ) :
    stdRadialMeasure ι g =
      ProbabilityTheory.ellipticalMeasure (0 : EuclideanSpace ℝ ι) 1 g := by
  rw [stdRadialMeasure_def, ProbabilityTheory.ellipticalMeasure_def]
  congr 1; ext y; exact (ProbabilityTheory.ellipticalPDF_zero_one g y).symm

/-- On `EuclideanSpace ℝ ι`, `radialNormSqMeasure` has Lebesgue density
`radialPDF (Fintype.card ι) g`. -/
theorem radialNormSqMeasure_euclideanSpace_eq {ι : Type*} [Fintype ι] (g : ℝ → ℝ) :
    PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g =
      volume.withDensity fun q : ℝ ↦ ENNReal.ofReal (radialPDF (Fintype.card ι) g q) := by
  rw [PaperLib.ProbabilityTheory.radialNormSqMeasure_def, finrank_euclideanSpace]
  congr 1; ext q
  by_cases hq : 0 < q
  · simp only [hq, ↓reduceIte, radialPDF_of_pos hq, ellipticalDelta_def, inv_div]
  · simp [hq, radialPDF_of_nonpos (not_lt.mp hq)]

/-- When `g` is measurable, nonnegative on `(0, ∞)`, and `∫ q in Ioi 0, radialPDF n g q = 1`,
`stdRadialMeasure ι g` is a probability measure. -/
theorem isProbabilityMeasure_stdRadialMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    (hg_int : IntegrableOn (radialPDF (Fintype.card ι) g) (Ioi (0 : ℝ)))
    (hg_norm : ∫ q in Ioi (0 : ℝ), radialPDF (Fintype.card ι) g q = 1) :
    IsProbabilityMeasure (stdRadialMeasure ι g) := by
  refine ⟨?_⟩
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  have hsq : Measurable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) := measurable_norm.pow_const 2
  calc
    stdRadialMeasure ι g univ
      = ((stdRadialMeasure ι g).map (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)) univ := by
        rw [Measure.map_apply hsq MeasurableSet.univ, preimage_univ]
    _ = PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g univ := by
        rw [stdRadialMeasure_def, PaperLib.ProbabilityTheory.map_norm_sq_withDensity hg_meas]
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (radialPDF (Fintype.card ι) g q) := by
        rw [radialNormSqMeasure_euclideanSpace_eq, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : 0 < q
        · simp [mem_Ioi.mpr hq]
        · simp [mem_Ioi, hq, radialPDF_of_nonpos (not_lt.mp hq)]
    _ = ENNReal.ofReal (∫ q in Ioi (0 : ℝ), radialPDF (Fintype.card ι) g q) := by
        refine (ofReal_integral_eq_lintegral_ofReal hg_int ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q _
        exact radialPDF_nonneg Fintype.card_pos hg_nn q
    _ = 1 := by rw [hg_norm, ENNReal.ofReal_one]

/-- Elliptically symmetric pushforward measure with location `m`, covariance `S`, and density
generator `g` (Eqs. (10)–(11)). -/
def ellipticalRadialLawMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdRadialMeasure ι g).map
    (ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 m) (Matrix.covSqrt S))

/-- Definitional expansion of `ellipticalRadialLawMeasure`. -/
theorem ellipticalRadialLawMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    ellipticalRadialLawMeasure m S g =
      (stdRadialMeasure ι g).map
        (ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 m) (Matrix.covSqrt S)) := by rfl

private lemma det_covSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Matrix.covSqrt S).det = Real.sqrt S.det := by
  refine ((Real.sqrt_eq_iff_mul_self_eq
    hS.det_pos.le hS.posDef_covSqrt.det_pos.le).mpr ?_).symm
  rw [← Matrix.det_mul, hS.posSemidef.covSqrt_mul_self]

private lemma norm_sq_posDefInvSqrt_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ ι) :
    ‖(Matrix.posDefInvSqrt S).toEuclideanLin z‖ ^ 2 = z.ofLp ⬝ᵥ (S⁻¹ *ᵥ z.ofLp) := by
  rw [← real_inner_self_eq_norm_sq,
    show ⟪(Matrix.posDefInvSqrt S).toEuclideanLin z, (Matrix.posDefInvSqrt S).toEuclideanLin z⟫_ℝ =
      ⟪(Matrix.posDefInvSqrt S).toEuclideanLin z,
        (1 : Matrix ι ι ℝ).toEuclideanLin ((Matrix.posDefInvSqrt S).toEuclideanLin z)⟫_ℝ by simp,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hS.isSymm_posDefInvSqrt.eq,
    hS.posDefInvSqrt_mul_self, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Density match (Eq. (10))**: for positive-definite `S`, `ellipticalRadialLawMeasure m S g`
equals Lebesgue measure weighted by `ellipticalPDF m S g`. -/
theorem ellipticalRadialLawMeasure_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (g : ℝ → ℝ) :
    ellipticalRadialLawMeasure m S g =
      volume.withDensity fun x : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (ellipticalPDF m S g (WithLp.ofLp x)) := by
  have hRdet_pos : 0 < (Matrix.covSqrt S).det := hS.posDef_covSqrt.det_pos
  have hRdet_ne : (Matrix.covSqrt S).det ≠ 0 := hRdet_pos.ne'
  let A := (Matrix.covSqrt S).toEuclideanCLE hRdet_ne
  have htr : ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 m) (Matrix.covSqrt S) =
      fun y ↦ WithLp.toLp 2 m + A y := by
    ext y i; simp [ProbabilityTheory.ellipticalTransform_apply, A, add_comm]
  rw [ellipticalRadialLawMeasure_def, stdRadialMeasure_def, htr,
    Measure.map_affine_withDensity volume A (WithLp.toLp 2 m), Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hdet_eq : |(Matrix.covSqrt S).det⁻¹| = S.det ^ (-(2⁻¹ : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr hRdet_pos), det_covSqrt hS, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hS.det_pos.le, one_div]
  have hnorm : ‖A.symm (x - WithLp.toLp 2 m)‖ ^ 2 =
      (x.ofLp - m) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - m)) := by
    rw [Matrix.toEuclideanCLE_symm_apply, ← Matrix.posDefInvSqrt_def]
    simpa [WithLp.ofLp_sub] using norm_sq_posDefInvSqrt_toEuclideanLin hS (x - WithLp.toLp 2 m)
  rw [hdet_eq, hnorm, ellipticalPDF_apply]
  exact (ENNReal.ofReal_mul (Real.rpow_nonneg hS.det_pos.le _)).symm

/-- Bridge between `ellipticalRadialLawMeasure` and `PaperLib`'s
`ProbabilityTheory.ellipticalMeasure` for positive-definite `S`. -/
theorem ellipticalRadialLawMeasure_eq_ellipticalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (g : ℝ → ℝ) :
    ellipticalRadialLawMeasure m S g =
      ProbabilityTheory.ellipticalMeasure (WithLp.toLp 2 m) S g := by
  rw [ellipticalRadialLawMeasure_eq_withDensity m hS g, ProbabilityTheory.ellipticalMeasure_def]
  congr 1; ext x
  rw [ProbabilityTheory.ellipticalPDF_apply, ← ellipticalPDF_eq_ellipticalPDFReal]

/-- **Stochastic representation (Eq. (11))**: `ellipticalRadialLawMeasure m S g` is elliptically
represented by `stdRadialMeasure ι g` via `(WithLp.toLp 2 m, Matrix.covSqrt S)`. -/
theorem ellipticalRadialLawMeasure_isEllipticalWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    ProbabilityTheory.IsEllipticalWith (WithLp.toLp 2 m) (Matrix.covSqrt S)
      (stdRadialMeasure ι g) (ellipticalRadialLawMeasure m S g) :=
  ⟨isSphericallySymmetric_stdRadialMeasure ι g, by rw [ellipticalRadialLawMeasure_def]⟩

/-- **Independent spherical direction and radial squared norm (Eq. (11))**: under
`stdRadialMeasure ι g` as a probability measure, `sphereDirection e y` and `‖y‖²` are
independent. -/
theorem indepFun_sphereDirection_norm_sq_stdRadialMeasure {ι : Type*} [Fintype ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    [IsProbabilityMeasure (stdRadialMeasure ι g)] :
    ProbabilityTheory.IndepFun (TauCeti.sphereDirection e)
      (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (stdRadialMeasure ι g) := by
  have : IsProbabilityMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
    rw [← stdRadialMeasure_def]; infer_instance
  rw [stdRadialMeasure_def]
  exact PaperLib.ProbabilityTheory.indepFun_sphereDirection_norm_sq_withDensity e hg_meas

/-- **Mahalanobis quadratic form law (Eq. (12))**: under `ellipticalRadialLawMeasure m S g` for
positive-definite `S`, the Mahalanobis statistic `(x - m)ᵀ Σ⁻¹ (x - m)` has law
`radialNormSqMeasure` with density `radialPDF (Fintype.card ι) g`. -/
theorem ellipticalMeasure_map_mahalanobis {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ} (hg_meas : Measurable g) :
    (ellipticalRadialLawMeasure m S g).map
        (fun x : EuclideanSpace ℝ ι ↦ (x.ofLp - m) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - m))) =
      volume.withDensity fun q : ℝ ↦ ENNReal.ofReal (radialPDF (Fintype.card ι) g q) := by
  have hQ_meas :
      Measurable (fun x : EuclideanSpace ℝ ι ↦ (x.ofLp - m) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - m))) :=
    (Continuous.dotProduct ((PiLp.continuous_ofLp 2 _).sub continuous_const)
      (S⁻¹.mulVecLin.continuous_of_finiteDimensional.comp
        ((PiLp.continuous_ofLp 2 _).sub continuous_const))).measurable
  have hcomp :
      (fun x : EuclideanSpace ℝ ι ↦ (x.ofLp - m) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - m))) ∘
          ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 m) (Matrix.covSqrt S) =
        fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 := by
    ext y
    simp only [Function.comp_apply, ProbabilityTheory.ellipticalTransform_apply, WithLp.ofLp_add,
      add_sub_cancel_right]
    have hinner : ((Matrix.covSqrt S).toEuclideanLin y).ofLp ⬝ᵥ
        (S⁻¹ *ᵥ ((Matrix.covSqrt S).toEuclideanLin y).ofLp) =
        ⟪(Matrix.covSqrt S).toEuclideanLin y,
          S⁻¹.toEuclideanLin ((Matrix.covSqrt S).toEuclideanLin y)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hmat : (Matrix.covSqrt S)ᴴ * S⁻¹ * Matrix.covSqrt S = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_covSqrt S).eq,
        ← hS.posDefInvSqrt_mul_self]
      simp only [Matrix.mul_assoc]
      rw [hS.posDefInvSqrt_mul_covSqrt, Matrix.mul_one, hS.covSqrt_mul_posDefInvSqrt]
    rw [hinner, Matrix.inner_toEuclideanLin_toEuclideanLin, hmat]
    simp
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  rw [ellipticalRadialLawMeasure_def,
    Measure.map_map hQ_meas (ProbabilityTheory.measurable_ellipticalTransform _ _),
    hcomp, stdRadialMeasure_def, PaperLib.ProbabilityTheory.map_norm_sq_withDensity hg_meas,
    radialNormSqMeasure_euclideanSpace_eq]

/-! ### 3. Polar factorization and derivation of Slepian–Bangs Eqs. (13)–(14) -/

/-- Elliptical location score vector $\mathbf{s}_x(\boldsymbol{\theta}_1)$ evaluated on the
normalized vector $\mathbf{y}$ (Eq. (13) derivation). -/
def ellipticalLocScore {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (y : EuclideanSpace ℝ ι) : q₁ → ℝ :=
  dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ (ellipticalPhi g (‖y‖ ^ 2) • y.ofLp))

/-- Definitional expansion of `ellipticalLocScore`. -/
theorem ellipticalLocScore_def {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticalLocScore dm S g y =
      dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ (ellipticalPhi g (‖y‖ ^ 2) • y.ofLp)) := by rfl

/-- Elliptical covariance score vector $\mathbf{s}_x(\boldsymbol{\theta}_2)$ evaluated on the
normalized vector $\mathbf{y}$ (Eq. (14) derivation). -/
def ellipticalCovScore {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (y : EuclideanSpace ℝ ι) (k : q₂) : ℝ :=
  (2⁻¹ : ℝ) * (ellipticalPhi g (‖y‖ ^ 2) *
    ⟪y, (Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S).toEuclideanLin y⟫_ℝ -
    (S⁻¹ * dS k).trace)

/-- Definitional expansion of `ellipticalCovScore`. -/
theorem ellipticalCovScore_def {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (y : EuclideanSpace ℝ ι) (k : q₂) :
    ellipticalCovScore dS S g y k =
      (2⁻¹ : ℝ) * (ellipticalPhi g (‖y‖ ^ 2) *
        ⟪y, (Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S).toEuclideanLin y⟫_ℝ -
        (S⁻¹ * dS k).trace) := by rfl

private lemma integrable_radialNormSq_iff {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q) {f : ℝ → ℝ} :
    Integrable f (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) ↔
      IntegrableOn (fun q : ℝ ↦ f q * radialPDF (Fintype.card ι) g q) (Ioi (0 : ℝ)) := by
  have hp_meas : AEMeasurable (radialPDF (Fintype.card ι) g) volume :=
    (measurable_radialPDF _ hg_meas).aemeasurable
  have hp_nn : 0 ≤ᵐ[volume] radialPDF (Fintype.card ι) g :=
    Filter.Eventually.of_forall (radialPDF_nonneg Fintype.card_pos hg_nn)
  rw [radialNormSqMeasure_euclideanSpace_eq,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hp_meas hp_nn]
  have hind : (fun q : ℝ ↦ radialPDF (Fintype.card ι) g q * f q) =
      (Ioi (0 : ℝ)).indicator (fun q ↦ f q * radialPDF (Fintype.card ι) g q) := by
    ext q
    by_cases hq : 0 < q
    · simp [hq, mul_comm]
    · simp [hq, radialPDF_of_nonpos (not_lt.mp hq)]
  rw [← integrable_indicator_iff measurableSet_Ioi, ← hind]; rfl

private lemma integral_radialNormSq_eq_Ioi {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q) (f : ℝ → ℝ) :
    ∫ q : ℝ, f q ∂PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g =
      ∫ q in Ioi (0 : ℝ), f q * radialPDF (Fintype.card ι) g q := by
  have hp_meas : AEMeasurable (radialPDF (Fintype.card ι) g) volume :=
    (measurable_radialPDF _ hg_meas).aemeasurable
  have hp_nn : 0 ≤ᵐ[volume] radialPDF (Fintype.card ι) g :=
    Filter.Eventually.of_forall (radialPDF_nonneg Fintype.card_pos hg_nn)
  rw [radialNormSqMeasure_euclideanSpace_eq,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas hp_nn]
  have hcomm : (∫ q : ℝ, radialPDF (Fintype.card ι) g q • f q) =
      ∫ q : ℝ, f q * radialPDF (Fintype.card ι) g q :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])
  rw [hcomm]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    have hqle : q ≤ 0 := not_lt.mp (by simpa [mem_Ioi] using hq)
    simp [radialPDF_of_nonpos hqle]).symm

/-- Integrability of a polar product `f (‖y‖²) * h (sphereDirection e y)` under
`stdRadialMeasure ι g`. -/
theorem integrable_mul_sphereDirection_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ q > 0, 0 ≤ g q) [IsFiniteMeasure (stdRadialMeasure ι g)]
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun q ↦ f q * radialPDF (Fintype.card ι) g q) (Ioi (0 : ℝ)))
    {h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ} (hh_cont : Continuous h) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ f (‖y‖ ^ 2) * h (TauCeti.sphereDirection e y))
      (stdRadialMeasure ι g) := by
  have hfin : IsFiniteMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
    rw [← stdRadialMeasure_def]; infer_instance
  have hprod_eq :=
    PaperLib.ProbabilityTheory.map_sphereDirection_prod_norm_sq_withDensity e hg_meas
  have hmap_meas : AEMeasurable
      (fun y : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))
      (stdRadialMeasure ι g) :=
    ((TauCeti.measurable_sphereDirection e).prodMk (measurable_norm.pow_const 2)).aemeasurable
  have hh_int : Integrable h (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hf_int' :
      Integrable f (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) :=
    (integrable_radialNormSq_iff hg_meas hg_nn).mpr hf_int
  have hpull : Integrable
      ((fun p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦ h p.1 * f p.2) ∘
        (fun y : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2)))
      (stdRadialMeasure ι g) := by
    refine (integrable_map_measure ?_ hmap_meas).mp ?_
    · exact ((hh_cont.measurable.comp measurable_fst).mul
        (hf_meas.comp measurable_snd)).aestronglyMeasurable
    · rw [stdRadialMeasure_def, hprod_eq]; exact hh_int.mul_prod hf_int'
  exact hpull.congr (Filter.Eventually.of_forall fun y ↦ by simp [Function.comp_apply, mul_comm])

/-- Polar-coordinate integral factorization under `stdRadialMeasure ι g`. -/
theorem integral_mul_sphereDirection_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ q > 0, 0 ≤ g q) [IsFiniteMeasure (stdRadialMeasure ι g)]
    {f : ℝ → ℝ} (hf_meas : Measurable f) {h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ}
    (hh_cont : Continuous h) :
    ∫ y : EuclideanSpace ℝ ι, f (‖y‖ ^ 2) * h (TauCeti.sphereDirection e y)
        ∂(stdRadialMeasure ι g) =
      (∫ q in Ioi (0 : ℝ), f q * radialPDF (Fintype.card ι) g q) *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h u
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  have hfin : IsFiniteMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
    rw [← stdRadialMeasure_def]; infer_instance
  have hrad_fin :
      IsFiniteMeasure (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) := by
    have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
    rw [← PaperLib.ProbabilityTheory.map_norm_sq_withDensity hg_meas, ← stdRadialMeasure_def]
    infer_instance
  have hprod_eq :=
    PaperLib.ProbabilityTheory.map_sphereDirection_prod_norm_sq_withDensity e hg_meas
  have hmap_meas : AEMeasurable
      (fun y : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))
      (stdRadialMeasure ι g) :=
    ((TauCeti.measurable_sphereDirection e).prodMk (measurable_norm.pow_const 2)).aemeasurable
  have hprod_meas : AEStronglyMeasurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦ h p.1 * f p.2)
      ((stdRadialMeasure ι g).map (fun y ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))) :=
    ((hh_cont.measurable.comp measurable_fst).mul
      (hf_meas.comp measurable_snd)).aestronglyMeasurable
  calc
    ∫ y : EuclideanSpace ℝ ι, f (‖y‖ ^ 2) * h (TauCeti.sphereDirection e y)
        ∂(stdRadialMeasure ι g)
      = ∫ y : EuclideanSpace ℝ ι, h (TauCeti.sphereDirection e y) * f (‖y‖ ^ 2)
          ∂(stdRadialMeasure ι g) :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    _ = ∫ p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ, h p.1 * f p.2
          ∂((stdRadialMeasure ι g).map (fun y ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))) :=
        (integral_map hmap_meas hprod_meas).symm
    _ = ∫ p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ, h p.1 * f p.2
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
            (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g)) := by
        rw [stdRadialMeasure_def, hprod_eq]
    _ = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h u
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) *
          (∫ q : ℝ, f q ∂PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) :=
        integral_prod_mul h f
    _ = (∫ q in Ioi (0 : ℝ), f q * radialPDF (Fintype.card ι) g q) *
          (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h u
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
        rw [integral_radialNormSq_eq_Ioi hg_meas hg_nn, mul_comm]

private lemma nonempty_unitSphere {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩⟩

/-- Under `stdRadialMeasure ι g`, any integrable coordinate has mean zero by spherical
symmetry (`y ↦ -y` invariance). -/
theorem integral_coord_stdRadialMeasure_eq_zero {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (i : ι)
    (hint : Integrable (fun y : EuclideanSpace ℝ ι ↦ y i) (stdRadialMeasure ι g)) :
    ∫ y : EuclideanSpace ℝ ι, y i ∂(stdRadialMeasure ι g) = 0 := by
  have hneg : ∫ y : EuclideanSpace ℝ ι, y i ∂(stdRadialMeasure ι g) =
      ∫ y : EuclideanSpace ℝ ι, (-y) i ∂(stdRadialMeasure ι g) := by
    conv_lhs => rw [← (isSphericallySymmetric_stdRadialMeasure ι g).map_neg_eq_self]
    exact integral_map_equiv (MeasurableEquiv.neg (EuclideanSpace ℝ ι)) _
  have hint_neg : Integrable (fun y : EuclideanSpace ℝ ι ↦ (-y) i) (stdRadialMeasure ι g) := by
    simpa [PiLp.neg_apply] using hint.neg
  have hsum : ∫ y : EuclideanSpace ℝ ι, (y i + (-y) i) ∂(stdRadialMeasure ι g) = 0 := by
    simp [PiLp.neg_apply]
  rw [integral_add hint hint_neg, ← hneg] at hsum
  linarith

private lemma coord_mul_eq_norm_sq_mul_sphereDirection {ι : Type*} [Fintype ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (i j : ι) (y : EuclideanSpace ℝ ι) :
    y i * y j = ‖y‖ ^ 2 *
      ((TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) i *
        (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) j) := by
  have hy : y = ‖y‖ • (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) :=
    (TauCeti.norm_smul_sphereDirection e y).symm
  conv_lhs => rw [hy]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma continuous_sphere_coord_mul {ι : Type*} [Fintype ι] (i j : ι) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j) :=
  ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
    ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)

/-- Integrability of coordinate products `y ↦ y i * y j` under `stdRadialMeasure ι g` when
`q ↦ q * radialPDF (Fintype.card ι) g q` is integrable on `(0, ∞)`. -/
theorem integrable_coord_mul_stdRadialMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)]
    (hint_q : IntegrableOn (fun q ↦ q * radialPDF (Fintype.card ι) g q) (Set.Ioi (0 : ℝ)))
    (i j : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ y i * y j) (stdRadialMeasure ι g) := by
  obtain ⟨e⟩ := nonempty_unitSphere (ι := ι)
  have hpt : (fun y : EuclideanSpace ℝ ι ↦ y i * y j) = fun y ↦ ‖y‖ ^ 2 *
      ((TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) i *
        (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) j) :=
    funext (coord_mul_eq_norm_sq_mul_sphereDirection e i j)
  rw [hpt]
  exact integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn measurable_id hint_q
    (continuous_sphere_coord_mul i j)

/-- Second-moment factorization for coordinate products under `stdRadialMeasure ι g`:
$\mathbb{E}[y_i y_j] = (\mathbb{E}[\mathcal{Q}] / n) (\mathbf{I}_n)_{i,j}$. -/
theorem integral_coord_mul_stdRadialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)]
    (hint_q : IntegrableOn (fun q ↦ q * radialPDF (Fintype.card ι) g q) (Set.Ioi (0 : ℝ)))
    (i j : ι) :
    ∫ y : EuclideanSpace ℝ ι, y i * y j ∂(stdRadialMeasure ι g) =
      ((∫ q in Set.Ioi (0 : ℝ), q * radialPDF (Fintype.card ι) g q) / (Fintype.card ι : ℝ)) *
        (1 : Matrix ι ι ℝ) i j := by
  have hfin : IsFiniteMeasure
      (volume.withDensity fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
    rw [← stdRadialMeasure_def]; infer_instance
  have hrad_fin :
      IsFiniteMeasure (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) := by
    have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
    rw [← PaperLib.ProbabilityTheory.map_norm_sq_withDensity hg_meas, ← stdRadialMeasure_def]
    infer_instance
  obtain ⟨e⟩ := nonempty_unitSphere (ι := ι)
  let h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun u ↦ (u : EuclideanSpace ℝ ι) i * (u : EuclideanSpace ℝ ι) j
  have hh_cont : Continuous h := continuous_sphere_coord_mul i j
  have hh_int : Integrable h (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hf_int : Integrable (fun q : ℝ ↦ q)
      (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) :=
    (integrable_radialNormSq_iff hg_meas hg_nn).mpr hint_q
  have hprod_int :
      Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦ h p.1 * p.2)
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
          (PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g)) :=
    hh_int.mul_prod hf_int
  have hpt : (fun y : EuclideanSpace ℝ ι ↦ y i * y j) =
      fun y ↦ h (TauCeti.sphereDirection e y) * ‖y‖ ^ 2 := by
    ext y; rw [coord_mul_eq_norm_sq_mul_sphereDirection e i j y, mul_comm]
  have hmap_meas : AEMeasurable
      (fun y : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))
      (stdRadialMeasure ι g) :=
    ((TauCeti.measurable_sphereDirection e).prodMk (measurable_norm.pow_const 2)).aemeasurable
  have hprod_meas : AEStronglyMeasurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦ h p.1 * p.2)
      ((stdRadialMeasure ι g).map (fun y ↦ (TauCeti.sphereDirection e y, ‖y‖ ^ 2))) :=
    ((hh_cont.measurable.comp measurable_fst).mul measurable_snd).aestronglyMeasurable
  have hinter : (∫ x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ∫ y : ℝ, h x * y ∂PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) *
      (∫ q : ℝ, q ∂PaperLib.ProbabilityTheory.radialNormSqMeasure (EuclideanSpace ℝ ι) g) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      MeasureTheory.integral_const_mul (h x) (fun q : ℝ ↦ q))).trans
      (MeasureTheory.integral_mul_const _ h)
  rw [hpt, ← integral_map hmap_meas hprod_meas, stdRadialMeasure_def,
    PaperLib.ProbabilityTheory.map_sphereDirection_prod_norm_sq_withDensity e hg_meas,
    MeasureTheory.integral_prod _ hprod_int, hinter,
    integral_radialNormSq_eq_Ioi hg_meas hg_nn]
  simp only [h, ProbabilityTheory.integral_coord_mul_coord_uniformSphereMeasure i j,
    Matrix.one_apply]
  split_ifs <;> ring

/-- Unit-covariance constraint equivalence (`paper4.tex:431, 448`): for the standardized
spherically symmetric distribution `stdRadialMeasure ι g`, $\mathrm{Cov}(\mathbf{y}) =
\mathbf{I}_n$ holds iff $\mathrm{E}[\mathcal{Q}] = n$. -/
theorem cov_stdRadialMeasure_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)] :
    (Matrix.of fun i j : ι ↦ ∫ y : EuclideanSpace ℝ ι, y i * y j ∂(stdRadialMeasure ι g)) = 1 ↔
      ∫ q in Set.Ioi (0 : ℝ), q * radialPDF (Fintype.card ι) g q = (Fintype.card ι : ℝ) := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  constructor
  · intro hcov
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨e⟩ := nonempty_unitSphere (ι := ι)
    have hdiag : ∫ y : EuclideanSpace ℝ ι, y i₀ * y i₀ ∂(stdRadialMeasure ι g) = 1 := by
      simpa using congrArg (fun M : Matrix ι ι ℝ ↦ M i₀ i₀) hcov
    have hpt : (fun y : EuclideanSpace ℝ ι ↦ y i₀ * y i₀) = fun y ↦ ‖y‖ ^ 2 *
        ((TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) i₀ *
          (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) i₀) :=
      funext (coord_mul_eq_norm_sq_mul_sphereDirection e i₀ i₀)
    rw [hpt, integral_mul_sphereDirection_norm_sq e hg_meas hg_nn (f := fun q ↦ q) measurable_id
      (continuous_sphere_coord_mul i₀ i₀),
      ProbabilityTheory.integral_coord_mul_coord_uniformSphereMeasure i₀ i₀] at hdiag
    simp only [↓reduceIte, mul_one_div, div_eq_iff hn0, one_mul] at hdiag
    exact hdiag
  · intro hQ
    have hint_q : IntegrableOn (fun q ↦ q * radialPDF (Fintype.card ι) g q) (Set.Ioi (0 : ℝ)) := by
      by_contra hnot
      rw [MeasureTheory.integral_undef hnot] at hQ
      exact hn0 hQ.symm
    ext i j
    rw [Matrix.of_apply, integral_coord_mul_stdRadialMeasure hg_meas hg_nn hint_q i j, hQ,
      div_self hn0, one_mul]

/-- Literal `TauCeti.covMatrix` unit-covariance constraint equivalence (`paper4.tex:431, 448`):
for `stdRadialMeasure ι g`, `TauCeti.covMatrix (stdRadialMeasure ι g) = 1` holds iff
$\mathrm{E}[\mathcal{Q}] = n$. -/
theorem covMatrix_stdRadialMeasure_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)] :
    TauCeti.covMatrix (stdRadialMeasure ι g) = 1 ↔
      ∫ q in Set.Ioi (0 : ℝ), q * radialPDF (Fintype.card ι) g q = (Fintype.card ι : ℝ) := by
  have hmean (k : ι) :
      ∫ y : EuclideanSpace ℝ ι, y k ∂(stdRadialMeasure ι g) = 0 := by
    by_cases hk : Integrable (fun y : EuclideanSpace ℝ ι ↦ y k) (stdRadialMeasure ι g)
    · exact integral_coord_stdRadialMeasure_eq_zero g k hk
    · exact MeasureTheory.integral_undef hk
  have hcov :
      TauCeti.covMatrix (stdRadialMeasure ι g) =
        Matrix.of fun i j : ι ↦
          ∫ y : EuclideanSpace ℝ ι, y i * y j ∂(stdRadialMeasure ι g) := by
    ext i j
    rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance, Matrix.of_apply]
    simp_rw [hmean, sub_zero]
  rw [hcov]
  exact cov_stdRadialMeasure_eq_one_iff hg_meas hg_nn

private lemma ellipticalLocScore_apply_eq {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (g : ℝ → ℝ)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (y : EuclideanSpace ℝ ι) (k : q₁) :
    ellipticalLocScore dm S g y k =
      ellipticalPhi g (‖y‖ ^ 2) * ‖y‖ *
        ⟪(TauCeti.sphereDirection e y : EuclideanSpace ℝ ι),
          WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ dmᵀ k)⟫_ℝ := by
  have hcol : ⟪y, WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ dmᵀ k)⟫_ℝ =
      (dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ y.ofLp)) k := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change (Matrix.posDefInvSqrt S *ᵥ dmᵀ k) ⬝ᵥ y.ofLp =
      dmᵀ k ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ y.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hS.isSymm_posDefInvSqrt.eq, dotProduct_comm]
  have hy : y = ‖y‖ • (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) :=
    (TauCeti.norm_smul_sphereDirection e y).symm
  rw [ellipticalLocScore_def, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← hcol]
  conv_lhs => rhs; rw [hy]
  rw [inner_smul_left, RCLike.conj_to_real]; ring

/-- **Slepian–Bangs location FIM derivation (Eq. (13))**: the matrix of expected outer products
of `ellipticalLocScore` under `stdRadialMeasure ι g` equals
`ellipticalFIM11 (Fintype.card ι) g dm S`. -/
theorem ellipticalFIM11_eq_integral_score {ι q₁ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ q > 0, 0 ≤ g q) [IsFiniteMeasure (stdRadialMeasure ι g)] :
    Matrix.of (fun k l ↦
      ∫ y : EuclideanSpace ℝ ι, ellipticalLocScore dm S g y k * ellipticalLocScore dm S g y l
        ∂(stdRadialMeasure ι g)) =
      ellipticalFIM11 (Fintype.card ι) g dm S := by
  obtain ⟨e⟩ := nonempty_unitSphere (ι := ι)
  let uVec : q₁ → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ dmᵀ k)
  ext k l
  have hpt : (fun y : EuclideanSpace ℝ ι ↦
      ellipticalLocScore dm S g y k * ellipticalLocScore dm S g y l) =
      fun y ↦ (‖y‖ ^ 2 * (ellipticalPhi g (‖y‖ ^ 2)) ^ 2) *
        (⟪uVec k, (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι)⟫_ℝ *
          ⟪uVec l, (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι)⟫_ℝ) := by
    ext y
    rw [ellipticalLocScore_apply_eq dm hS g e y k, ellipticalLocScore_apply_eq dm hS g e y l,
      real_inner_comm (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) (uVec k),
      real_inner_comm (TauCeti.sphereDirection e y : EuclideanSpace ℝ ι) (uVec l)]
    ring
  have hf_meas : Measurable (fun q : ℝ ↦ q * (ellipticalPhi g q) ^ 2) :=
    measurable_id.mul ((measurable_ellipticalPhi hg_meas).pow_const 2)
  have hh_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ⟪uVec k, (u : EuclideanSpace ℝ ι)⟫_ℝ * ⟪uVec l, (u : EuclideanSpace ℝ ι)⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)
  rw [Matrix.of_apply, hpt,
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn hf_meas hh_cont,
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure, finrank_euclideanSpace]
  have hinner_kl : ⟪uVec k, uVec l⟫_ℝ = (dmᵀ * S⁻¹ * dm) k l := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, uVec]
    have hdot : (Matrix.posDefInvSqrt S *ᵥ dmᵀ l) ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ dmᵀ k) =
        (dmᵀ k) ⬝ᵥ (S⁻¹ *ᵥ dmᵀ l) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hS.isSymm_posDefInvSqrt.eq, Matrix.mulVec_mulVec, hS.posDefInvSqrt_mul_self,
        dotProduct_comm]
    rw [show (∑ i, (Matrix.posDefInvSqrt S *ᵥ dmᵀ l) i * (Matrix.posDefInvSqrt S *ᵥ dmᵀ k) i) =
      (Matrix.posDefInvSqrt S *ᵥ dmᵀ l) ⬝ᵥ (Matrix.posDefInvSqrt S *ᵥ dmᵀ k) from rfl, hdot]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hinner_kl, ellipticalFIM11, ellipticalA0_def, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma trace_posDefInvSqrt_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (M : Matrix ι ι ℝ) :
    (Matrix.posDefInvSqrt S * M * Matrix.posDefInvSqrt S).trace = (S⁻¹ * M).trace := by
  rw [Matrix.trace_mul_cycle, hS.posDefInvSqrt_mul_self, Matrix.trace_mul_comm]

private lemma trace_posDefInvSqrt_sandwich_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (M N : Matrix ι ι ℝ) :
    ((Matrix.posDefInvSqrt S * M * Matrix.posDefInvSqrt S) *
        (Matrix.posDefInvSqrt S * N * Matrix.posDefInvSqrt S)).trace =
      (S⁻¹ * M * S⁻¹ * N).trace := by
  rw [show (Matrix.posDefInvSqrt S * M * Matrix.posDefInvSqrt S) *
      (Matrix.posDefInvSqrt S * N * Matrix.posDefInvSqrt S) =
      Matrix.posDefInvSqrt S * (M * (Matrix.posDefInvSqrt S * Matrix.posDefInvSqrt S) * N) *
        Matrix.posDefInvSqrt S by simp only [Matrix.mul_assoc],
    hS.posDefInvSqrt_mul_self, trace_posDefInvSqrt_sandwich hS]
  simp only [Matrix.mul_assoc]

private lemma covBasisM1_apply_eq_trace {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    {dS : q₂ → Matrix ι ι ℝ} {dvecS : Matrix (ι × ι) q₂ ℝ}
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hdS : ∀ k, (dS k).IsSymm) (k l : q₂) :
    covBasisM1 dvecS S k l = (S⁻¹ * dS k * S⁻¹ * dS l).trace := by
  rw [covBasisM1_def, Matrix.mul_assoc]
  have hcol : (fun ij ↦ dvecS ij l) = (dS l).vec := funext fun ij ↦ hdvec ij l
  have hrow : (fun ij ↦ dvecSᵀ k ij) = (dS k).vec := funext fun ij ↦ hdvec ij k
  have hmul : (dvecSᵀ * ((S⁻¹ ⊗ₖ S⁻¹) * dvecS)) k l =
      (dS k).vec ⬝ᵥ ((S⁻¹ ⊗ₖ S⁻¹) *ᵥ (dS l).vec) := by
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, ← hcol, ← hrow]
  have hSinvT : S⁻¹ᵀ = S⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
  rw [hmul, Matrix.kronecker_mulVec_vec, hSinvT, Matrix.vec_dotProduct_vec,
    (hdS k).eq, Matrix.trace_mul_comm, Matrix.mul_assoc (S⁻¹ * dS l),
    Matrix.trace_mul_comm (S⁻¹ * dS l) (S⁻¹ * dS k)]
  simp only [Matrix.mul_assoc]

private lemma covBasisM2_apply_eq_trace {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    {dS : q₂ → Matrix ι ι ℝ} {dvecS : Matrix (ι × ι) q₂ ℝ}
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (k l : q₂) :
    covBasisM2 dvecS S k l = (S⁻¹ * dS k).trace * (S⁻¹ * dS l).trace := by
  have htr (m : q₂) : (∑ ij : ι × ι, S⁻¹.vec ij * dvecS ij m) = (S⁻¹ * dS m).trace := by
    have hvec : (fun ij ↦ dvecS ij m) = (dS m).vec := funext fun ij ↦ hdvec ij m
    calc
      ∑ ij : ι × ι, S⁻¹.vec ij * dvecS ij m = S⁻¹.vec ⬝ᵥ (dS m).vec := by rw [← hvec]; rfl
      _ = ((S⁻¹)ᵀ * dS m).trace := Matrix.vec_dotProduct_vec _ _
      _ = (S⁻¹ * dS m).trace := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
  rw [covBasisM2_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  calc
    ∑ x : ι × ι, ∑ y : ι × ι, dvecS x k * (S⁻¹.vec x * S⁻¹.vec y * dvecS y l)
      = (∑ x : ι × ι, S⁻¹.vec x * dvecS x k) * (∑ y : ι × ι, S⁻¹.vec y * dvecS y l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (S⁻¹ * dS k).trace * (S⁻¹ * dS l).trace := by rw [htr k, htr l]

/-- **Slepian–Bangs covariance FIM derivation (Eq. (14))**: when `dS k` are symmetric,
`dvecS` stacks `(dS k).vec`, and the radial IBP identity `∫ q φ(q) p(q) = n` holds, the matrix
of expected outer products of `ellipticalCovScore` under `stdRadialMeasure ι g` equals
`ellipticalFIM22 (Fintype.card ι) g dvecS S`. -/
theorem ellipticalFIM22_eq_integral_score {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (dS : q₂ → Matrix ι ι ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hdS : ∀ k, (dS k).IsSymm)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsProbabilityMeasure (stdRadialMeasure ι g)]
    (hint_p : IntegrableOn (radialPDF (Fintype.card ι) g) (Ioi (0 : ℝ)))
    (hp_norm : ∫ q in Ioi (0 : ℝ), radialPDF (Fintype.card ι) g q = 1)
    (hint_score : IntegrableOn (fun q ↦ q * ellipticalPhi g q * radialPDF (Fintype.card ι) g q)
      (Ioi (0 : ℝ)))
    (hscore : ∫ q in Ioi (0 : ℝ), q * ellipticalPhi g q * radialPDF (Fintype.card ι) g q =
      (Fintype.card ι : ℝ))
    (hint_sq : IntegrableOn
      (fun q ↦ q ^ 2 * (ellipticalPhi g q) ^ 2 * radialPDF (Fintype.card ι) g q) (Ioi (0 : ℝ))) :
    Matrix.of (fun k l ↦
      ∫ y : EuclideanSpace ℝ ι, ellipticalCovScore dS S g y k * ellipticalCovScore dS S g y l
        ∂(stdRadialMeasure ι g)) =
      ellipticalFIM22 (Fintype.card ι) g dvecS S := by
  obtain ⟨e⟩ := nonempty_unitSphere (ι := ι)
  let A : q₂ → Matrix ι ι ℝ := fun k ↦ Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S
  have hAsymm (k : q₂) : (A k).IsSymm := by
    change ((Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S)ᵀ = _)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq, (hdS k).eq,
      ← Matrix.mul_assoc]
  let Q : q₂ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun k u ↦ ⟪(u : EuclideanSpace ℝ ι), (A k).toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ
  have hQcont (k : q₂) : Continuous (Q k) :=
    continuous_subtype_val.inner
      ((A k).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hQeval (k : q₂) (y : EuclideanSpace ℝ ι) :
      ⟪y, (A k).toEuclideanLin y⟫_ℝ = ‖y‖ ^ 2 * Q k (TauCeti.sphereDirection e y) := by
    conv_lhs => rw [(TauCeti.norm_smul_sphereDirection e y).symm]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; dsimp only [Q]; ring
  ext k l
  let f1 : ℝ → ℝ := fun q ↦ q ^ 2 * (ellipticalPhi g q) ^ 2
  let h1 : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun u ↦ Q k u * Q l u
  let f2 : ℝ → ℝ := fun q ↦ q * ellipticalPhi g q
  let h2 : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun u ↦ (A l).trace * Q k u + (A k).trace * Q l u
  let f3 : ℝ → ℝ := fun _ ↦ 1
  let h3 : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun _ ↦ (A k).trace * (A l).trace
  have hf1_meas : Measurable f1 :=
    (measurable_id.pow_const 2).mul ((measurable_ellipticalPhi hg_meas).pow_const 2)
  have hh1_cont : Continuous h1 := (hQcont k).mul (hQcont l)
  have hf2_meas : Measurable f2 := measurable_id.mul (measurable_ellipticalPhi hg_meas)
  have hh2_cont : Continuous h2 :=
    (continuous_const.mul (hQcont k)).add (continuous_const.mul (hQcont l))
  have hh3_cont : Continuous h3 := continuous_const
  have hi1 := integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn hf1_meas hint_sq hh1_cont
  have hi2 := integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn hf2_meas hint_score hh2_cont
  have hi3 := integrable_mul_sphereDirection_norm_sq e hg_meas hg_nn (f := f3) measurable_const
    (hint_p.congr_fun (fun q _ ↦ by simp [f3]) measurableSet_Ioi) hh3_cont
  have hpt : (fun y : EuclideanSpace ℝ ι ↦
      ellipticalCovScore dS S g y k * ellipticalCovScore dS S g y l) =
      fun y ↦ (4⁻¹ : ℝ) * ((f1 (‖y‖ ^ 2) * h1 (TauCeti.sphereDirection e y) -
        f2 (‖y‖ ^ 2) * h2 (TauCeti.sphereDirection e y)) +
        f3 (‖y‖ ^ 2) * h3 (TauCeti.sphereDirection e y)) := by
    ext y
    rw [ellipticalCovScore_def, ellipticalCovScore_def]
    change (2⁻¹ : ℝ) * (ellipticalPhi g (‖y‖ ^ 2) * ⟪y, (A k).toEuclideanLin y⟫_ℝ -
        (S⁻¹ * dS k).trace) *
      ((2⁻¹ : ℝ) * (ellipticalPhi g (‖y‖ ^ 2) * ⟪y, (A l).toEuclideanLin y⟫_ℝ -
        (S⁻¹ * dS l).trace)) = _
    rw [hQeval k y, hQeval l y, ← trace_posDefInvSqrt_sandwich hS (dS k),
      ← trace_posDefInvSqrt_sandwich hS (dS l)]
    dsimp only [f1, h1, f2, h2, f3, h3]; ring
  have h12 : Integrable (fun y : EuclideanSpace ℝ ι ↦
      f1 (‖y‖ ^ 2) * h1 (TauCeti.sphereDirection e y) -
        f2 (‖y‖ ^ 2) * h2 (TauCeti.sphereDirection e y)) (stdRadialMeasure ι g) :=
    hi1.sub hi2
  rw [Matrix.of_apply, hpt, integral_const_mul, integral_add h12 hi3,
    integral_sub hi1 hi2,
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn hf1_meas hh1_cont,
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn hf2_meas hh2_cont,
    integral_mul_sphereDirection_norm_sq e hg_meas hg_nn (f := f3) measurable_const hh3_cont]
  have hI1 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h1 u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((S⁻¹ * dS k).trace * (S⁻¹ * dS l).trace + 2 * (S⁻¹ * dS k * S⁻¹ * dS l).trace) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
    change ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪u.val, WithLp.toLp 2 ((A k).mulVec u.val)⟫_ℝ *
        ⟪u.val, WithLp.toLp 2 ((A l).mulVec u.val)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) = _
    rw [PaperLib.ProbabilityTheory.integral_quadraticForm_mul_uniformSphereMeasure (A k) (A l),
      (hAsymm k).eq, trace_posDefInvSqrt_sandwich hS, trace_posDefInvSqrt_sandwich hS,
      trace_posDefInvSqrt_sandwich_mul hS]; ring
  have hI2 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h2 u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      2 * ((S⁻¹ * dS k).trace * (S⁻¹ * dS l).trace) / (Fintype.card ι : ℝ) := by
    have hk_int :
        Integrable (Q k) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
      (hQcont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hl_int :
        Integrable (Q l) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
      (hQcont l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [h2]
    rw [integral_add (hk_int.const_mul _) (hl_int.const_mul _), integral_const_mul,
      integral_const_mul]
    dsimp only [Q]
    rw [ProbabilityTheory.integral_quadratic_uniformSphereMeasure (A k),
      ProbabilityTheory.integral_quadratic_uniformSphereMeasure (A l),
      trace_posDefInvSqrt_sandwich hS, trace_posDefInvSqrt_sandwich hS]; ring
  have hI3 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h3 u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (S⁻¹ * dS k).trace * (S⁻¹ * dS l).trace := by
    dsimp only [h3]
    rw [integral_const, probReal_univ, one_smul, trace_posDefInvSqrt_sandwich hS,
      trace_posDefInvSqrt_sandwich hS]
  have hf3_int : ∫ q in Ioi (0 : ℝ), f3 q * radialPDF (Fintype.card ι) g q = 1 := by
    simpa [f3] using hp_norm
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hnn2 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2) ≠ 0 := by positivity
  rw [hI1, hI2, hI3, hf3_int, show ∫ q in Ioi (0 : ℝ), f2 q * radialPDF (Fintype.card ι) g q =
      (Fintype.card ι : ℝ) from hscore,
    ellipticalFIM22_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, covBasisM1_apply_eq_trace hdvec hS hdS, covBasisM2_apply_eq_trace hdvec hS,
    ellipticalA2_def, ellipticalA1_def]
  change _ = _
  dsimp only [f1]
  field_simp [hn0, hnn2]; ring

/-! ### 4. Gaussian density generator and exact Slepian–Bangs coefficients -/

/-- Gaussian density generator $g_{\mathrm{Gaus},n}(t) = (2\pi)^{-n/2} e^{-t/2}$. -/
abbrev gaussianGenerator (n : ℕ) (t : ℝ) : ℝ :=
  ProbabilityTheory.gaussianEllipticalGen n t

/-- Definitional expansion of `gaussianGenerator`. -/
theorem gaussianGenerator_def (n : ℕ) (t : ℝ) :
    gaussianGenerator n t = (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-t / 2) := by
  change ProbabilityTheory.gaussianEllipticalGen n t = _
  rw [ProbabilityTheory.gaussianEllipticalGen_apply, neg_div]

/-- The Gaussian density generator is strictly positive everywhere. -/
theorem gaussianGenerator_pos (n : ℕ) (t : ℝ) : 0 < gaussianGenerator n t := by
  rw [gaussianGenerator_def]; positivity

/-- Helper integral $\int_0^\infty t^{a - 1} e^{-t / 2}\,dt = 2^a \Gamma(a)$ for $a > 0$. -/
theorem integral_rpow_mul_exp_neg_div_two_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t / 2) = 2 ^ a * Real.Gamma a := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 1 / 2)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t / 2)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(1 / 2 * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [show -t / 2 = -(1 / 2 * t) by ring]
  rw [hcongr, h]; norm_num

/-- General radial moment formula for the Gaussian generator ($n > 0$, $k \ge 0$). -/
theorem integral_rpow_radialPDF_gaussianGenerator {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : 0 ≤ k) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ k * radialPDF n (gaussianGenerator n) q =
      2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) := by
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn2).ne'
  have hcongr : (∫ q in Set.Ioi (0 : ℝ), q ^ k * radialPDF n (gaussianGenerator n) q) =
      (ellipticalDelta n)⁻¹ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        ∫ q in Set.Ioi (0 : ℝ), q ^ (((n : ℝ) / 2 + k) - 1) * Real.exp (-q / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
    rw [radialPDF_of_pos hq, gaussianGenerator_def,
      show (n : ℝ) / 2 + k - 1 = k + ((n : ℝ) / 2 - 1) by ring, Real.rpow_add hq]; ring
  have h2pi : (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) = ellipticalDelta n := by
    rw [ellipticalDelta_def, Real.mul_rpow (by positivity) Real.pi_pos.le,
      Real.rpow_neg Real.pi_pos.le]
    have h2 : (2 : ℝ) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    rw [div_eq_mul_inv]; calc
      (2 : ℝ) ^ (-((n : ℝ) / 2)) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
          ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))
        = ((2 : ℝ) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) / 2)) *
            (Real.Gamma ((n : ℝ) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹) := by ring
      _ = Real.Gamma ((n : ℝ) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by rw [h2, one_mul]
  rw [hcongr, integral_rpow_mul_exp_neg_div_two_Ioi (add_pos_of_pos_of_nonneg hn2 hk),
    Real.rpow_add two_pos]
  calc
    (ellipticalDelta n)⁻¹ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        (2 ^ ((n : ℝ) / 2) * 2 ^ k * Real.Gamma ((n : ℝ) / 2 + k))
      = ((ellipticalDelta n)⁻¹ *
          ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)))) *
          (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2))) := by
        field_simp [hΓ0]
    _ = 2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) := by
        rw [h2pi, inv_mul_cancel₀ (ellipticalDelta_ne_zero hn), one_mul]

/-- The radial density of the Gaussian generator integrates to $1$ on $(0, \infty)$ for $n > 0$. -/
theorem integral_radialPDF_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ∫ q in Set.Ioi (0 : ℝ), radialPDF n (gaussianGenerator n) q = 1 := by
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simpa [div_self hΓ0] using integral_rpow_radialPDF_gaussianGenerator hn (le_refl (0 : ℝ))

/-- Unit-covariance radial moment $\mathrm{E}[\mathcal{Q}] = n$ for the Gaussian generator. -/
theorem integral_mul_radialPDF_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n (gaussianGenerator n) q = (n : ℝ) := by
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn2).ne'
  have hcongr : (∫ q in Set.Ioi (0 : ℝ), q * radialPDF n (gaussianGenerator n) q) =
      ∫ q in Set.Ioi (0 : ℝ), q ^ (1 : ℝ) * radialPDF n (gaussianGenerator n) q :=
    setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by rw [Real.rpow_one]
  rw [hcongr, integral_rpow_radialPDF_gaussianGenerator hn zero_le_one, Real.rpow_one,
    Real.Gamma_add_one hn2.ne', mul_div_cancel_right₀ _ hΓ0,
    mul_div_cancel₀ (n : ℝ) (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Second radial moment $\mathrm{E}[\mathcal{Q}^2] = n(n+2)$ for the Gaussian generator ($n > 0$).
-/
theorem integral_sq_mul_radialPDF_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * radialPDF n (gaussianGenerator n) q =
      (n : ℝ) * ((n : ℝ) + 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hn21 : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn2).ne'
  have hcongr : (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * radialPDF n (gaussianGenerator n) q) =
      ∫ q in Set.Ioi (0 : ℝ), q ^ (2 : ℝ) * radialPDF n (gaussianGenerator n) q :=
    setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by rw [Real.rpow_two]
  rw [hcongr, integral_rpow_radialPDF_gaussianGenerator hn zero_le_two,
    show (n : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 1) + 1 by ring, Real.Gamma_add_one hn21.ne',
    Real.Gamma_add_one hn2.ne', ← mul_assoc, mul_div_cancel_right₀ _ hΓ0, Real.rpow_two]; ring

/-- Derivative of `gaussianGenerator`:
$g'_{\mathrm{Gaus},n}(t) = -\frac{1}{2} g_{\mathrm{Gaus},n}(t)$. -/
theorem hasDerivAt_gaussianGenerator (n : ℕ) (t : ℝ) :
    HasDerivAt (gaussianGenerator n) (-(2⁻¹ : ℝ) * gaussianGenerator n t) t := by
  have heq : gaussianGenerator n =
      fun x : ℝ ↦ (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-x / 2) :=
    funext (gaussianGenerator_def n)
  rw [heq]; dsimp only
  have h1 : HasDerivAt (fun x : ℝ ↦ -x / 2) (-(2⁻¹ : ℝ)) t := by
    simpa [neg_div] using (hasDerivAt_id t).neg.div_const (2 : ℝ)
  refine ((h1.exp).const_mul ((2 * Real.pi) ^ (-((n : ℝ) / 2)))).congr_deriv ?_
  ring

/-- `deriv (gaussianGenerator n) t = -(2⁻¹ : ℝ) * gaussianGenerator n t`. -/
theorem deriv_gaussianGenerator (n : ℕ) (t : ℝ) :
    deriv (gaussianGenerator n) t = -(2⁻¹ : ℝ) * gaussianGenerator n t :=
  (hasDerivAt_gaussianGenerator n t).deriv

/-- Score generator $\varphi(t) = 1$ for the Gaussian density generator. -/
@[simp, grind =]
theorem ellipticalPhi_gaussianGenerator (n : ℕ) (t : ℝ) :
    ellipticalPhi (gaussianGenerator n) t = 1 := by
  rw [ellipticalPhi_def, deriv_gaussianGenerator]; field_simp [(gaussianGenerator_pos n t).ne']

/-- For the Gaussian distribution, $a_{0,n}(g_{\mathrm{Gaus},n}) = 1$. -/
@[simp, grind =]
theorem ellipticalA0_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ellipticalA0 n (gaussianGenerator n) = 1 := by
  rw [ellipticalA0_def]
  simp only [ellipticalPhi_gaussianGenerator, one_pow, mul_one,
    integral_mul_radialPDF_gaussianGenerator hn]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- For the Gaussian distribution, $a_{1,n}(g_{\mathrm{Gaus},n}) = 2⁻¹$. -/
@[simp, grind =]
theorem ellipticalA1_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ellipticalA1 n (gaussianGenerator n) = (2⁻¹ : ℝ) := by
  have hnn2 : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [ellipticalA1_def, ellipticalPhi_gaussianGenerator, one_pow, mul_one,
    integral_sq_mul_radialPDF_gaussianGenerator hn, mul_div_cancel_right₀ _ hnn2]

/-- For the Gaussian distribution, $a_{2,n}(g_{\mathrm{Gaus},n}) = 0$. -/
@[simp, grind =]
theorem ellipticalA2_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    ellipticalA2 n (gaussianGenerator n) = 0 := by
  rw [ellipticalA2_def, ellipticalA1_gaussianGenerator hn]; norm_num

/-- Gaussian location FIM block from the Slepian–Bangs formula. -/
theorem ellipticalFIM11_gaussianGenerator {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM11 n (gaussianGenerator n) dm S = dmᵀ * S⁻¹ * dm := by
  rw [ellipticalFIM11, ellipticalA0_gaussianGenerator hn, one_smul]

/-- Gaussian covariance FIM block from the Slepian–Bangs formula. -/
theorem ellipticalFIM22_gaussianGenerator {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM22 n (gaussianGenerator n) dvecS S = (2⁻¹ : ℝ) • covBasisM1 dvecS S := by
  rw [ellipticalFIM22_def, ellipticalA1_gaussianGenerator hn, ellipticalA2_gaussianGenerator hn,
    zero_smul, add_zero]

/-! ### 5. Score parity, cross-FIM decoupling, observation-space integrals, and Eqs. (5)–(6) -/

/-- Measurability of the components of `ellipticalLocScore` when `g` is measurable. -/
@[fun_prop]
theorem measurable_ellipticalLocScore {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) {g : ℝ → ℝ} (hg : Measurable g) (k : q₁) :
    Measurable (fun y : EuclideanSpace ℝ ι ↦ ellipticalLocScore dm S g y k) := by
  have heq : (fun y : EuclideanSpace ℝ ι ↦ ellipticalLocScore dm S g y k) = fun y ↦ ∑ i : ι,
      dmᵀ k i * ∑ j : ι, Matrix.posDefInvSqrt S i j * (ellipticalPhi g (‖y‖ ^ 2) * y.ofLp j) :=
    funext fun y ↦ by simp only [ellipticalLocScore_def, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul]
  have hphi : Measurable (fun y : EuclideanSpace ℝ ι ↦ ellipticalPhi g (‖y‖ ^ 2)) :=
    (measurable_ellipticalPhi hg).comp (measurable_norm.pow_const 2)
  rw [heq]; exact Finset.measurable_sum _ fun i _ ↦ Measurable.const_mul (Finset.measurable_sum _
    fun j _ ↦ (hphi.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable).const_mul
      _) _

/-- Measurability of the components of `ellipticalCovScore` when `g` is measurable. -/
@[fun_prop]
theorem measurable_ellipticalCovScore {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) {g : ℝ → ℝ} (hg : Measurable g) (k : q₂) :
    Measurable (fun y : EuclideanSpace ℝ ι ↦ ellipticalCovScore dS S g y k) := by
  rw [show (fun y : EuclideanSpace ℝ ι ↦ ellipticalCovScore dS S g y k) = fun y ↦ (2⁻¹ : ℝ) *
      (ellipticalPhi g (‖y‖ ^ 2) *
        ⟪y, (Matrix.posDefInvSqrt S * dS k * Matrix.posDefInvSqrt S).toEuclideanLin y⟫_ℝ -
        (S⁻¹ * dS k).trace) from funext fun y ↦ ellipticalCovScore_def dS S g y k]
  exact (((measurable_ellipticalPhi hg).comp (measurable_norm.pow_const 2) |>.mul
    (continuous_id.inner (Matrix.posDefInvSqrt S * dS k *
      Matrix.posDefInvSqrt S).toEuclideanLin.continuous_of_finiteDimensional).measurable).sub
    measurable_const).const_mul _

/-- Odd negation parity of the elliptical location score vector `ellipticalLocScore`. -/
@[simp, grind =]
theorem ellipticalLocScore_neg {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticalLocScore dm S g (-y) = -ellipticalLocScore dm S g y := by
  simp only [ellipticalLocScore_def, norm_neg, WithLp.ofLp_neg, smul_neg, Matrix.mulVec_neg]

/-- Even negation parity of the elliptical covariance score vector `ellipticalCovScore`. -/
@[simp, grind =]
theorem ellipticalCovScore_neg {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticalCovScore dS S g (-y) = ellipticalCovScore dS S g y := by
  ext k
  simp only [ellipticalCovScore_def, norm_neg, inner_neg_left, map_neg, inner_neg_right, neg_neg]

/-- Under `stdRadialMeasure ι g`, the cross-FIM block between `ellipticalLocScore` and
`ellipticalCovScore` vanishes. -/
theorem ellipticalLocScore_ellipticalCovScore_crossFIM_eq_zero
    {ι q₁ q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (dm : Matrix ι q₁ ℝ) (dS : q₂ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    Matrix.of (fun k l ↦ ∫ y : EuclideanSpace ℝ ι,
      ellipticalLocScore dm S g y k * ellipticalCovScore dS S g y l ∂(stdRadialMeasure ι g)) =
        0 := by
  ext k l; simp only [Matrix.of_apply, Matrix.zero_apply]
  have hneg : ∫ y : EuclideanSpace ℝ ι,
      ellipticalLocScore dm S g y k * ellipticalCovScore dS S g y l ∂(stdRadialMeasure ι g) =
      ∫ y : EuclideanSpace ℝ ι, ellipticalLocScore dm S g (-y) k *
        ellipticalCovScore dS S g (-y) l ∂(stdRadialMeasure ι g) := by
    conv_lhs => rw [← (isSphericallySymmetric_stdRadialMeasure ι g).map_neg_eq_self]
    exact integral_map_equiv (MeasurableEquiv.neg (EuclideanSpace ℝ ι)) _
  have hodd : (fun y : EuclideanSpace ℝ ι ↦ ellipticalLocScore dm S g (-y) k *
      ellipticalCovScore dS S g (-y) l) = fun y ↦ -(ellipticalLocScore dm S g y k *
        ellipticalCovScore dS S g y l) := funext fun y ↦ by
    rw [ellipticalLocScore_neg, ellipticalCovScore_neg, Pi.neg_apply, neg_mul]
  rw [hodd, integral_neg] at hneg; linarith

private lemma integral_ellipticalRadialLawMeasure_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (g : ℝ → ℝ)
    {F : EuclideanSpace ℝ ι → ℝ} (hF : Measurable F) :
    ∫ x : EuclideanSpace ℝ ι,
        F (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m)))
        ∂(ellipticalRadialLawMeasure m S g) =
      ∫ y : EuclideanSpace ℝ ι, F y ∂(stdRadialMeasure ι g) := by
  have hw : Measurable (fun x : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) := ((PiLp.continuous_toLp 2 _).comp
    ((Matrix.posDefInvSqrt S).mulVecLin.continuous_of_finiteDimensional.comp
      ((PiLp.continuous_ofLp 2 _).sub continuous_const))).measurable
  have hf_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦
        F (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))))
      ((stdRadialMeasure ι g).map
        (ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 m) (Matrix.covSqrt S))) :=
    (hF.comp hw).aestronglyMeasurable
  rw [ellipticalRadialLawMeasure_def, integral_map
    (ProbabilityTheory.measurable_ellipticalTransform _ _).aemeasurable hf_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ congrArg F ?_)
  ext i
  simp only [ProbabilityTheory.ellipticalTransform_apply, WithLp.ofLp_add,
    add_sub_cancel_right, Matrix.toLpLin_apply]
  rw [Matrix.mulVec_mulVec, hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec]

/-- Observation-space Slepian–Bangs location FIM (Eq. (13)) under `ellipticalRadialLawMeasure`. -/
theorem ellipticalFIM11_eq_integral_ellipticalRadialLawMeasure
    {ι q₁ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℝ) (dm : Matrix ι q₁ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsFiniteMeasure (stdRadialMeasure ι g)] :
    Matrix.of (fun k l ↦ ∫ x : EuclideanSpace ℝ ι,
      ellipticalLocScore dm S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) k *
        ellipticalLocScore dm S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) l
      ∂(ellipticalRadialLawMeasure m S g)) = ellipticalFIM11 (Fintype.card ι) g dm S := by
  rw [← ellipticalFIM11_eq_integral_score dm hS hg_meas hg_nn]; ext k l; simp only [Matrix.of_apply]
  exact integral_ellipticalRadialLawMeasure_eq m hS g
    ((measurable_ellipticalLocScore dm S hg_meas k).mul
      (measurable_ellipticalLocScore dm S hg_meas l))

/-- Observation-space Slepian–Bangs covariance FIM (Eq. (14)) under `ellipticalRadialLawMeasure`. -/
theorem ellipticalFIM22_eq_integral_ellipticalRadialLawMeasure
    {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℝ) (dS : q₂ → Matrix ι ι ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hdS : ∀ k, (dS k).IsSymm)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ q > 0, 0 ≤ g q)
    [IsProbabilityMeasure (stdRadialMeasure ι g)]
    (hint_p : IntegrableOn (radialPDF (Fintype.card ι) g) (Ioi (0 : ℝ)))
    (hp_norm : ∫ q in Ioi (0 : ℝ), radialPDF (Fintype.card ι) g q = 1)
    (hint_score : IntegrableOn (fun q ↦ q * ellipticalPhi g q * radialPDF (Fintype.card ι) g q)
      (Ioi (0 : ℝ)))
    (hscore : ∫ q in Ioi (0 : ℝ), q * ellipticalPhi g q * radialPDF (Fintype.card ι) g q =
      (Fintype.card ι : ℝ))
    (hint_sq : IntegrableOn
      (fun q ↦ q ^ 2 * (ellipticalPhi g q) ^ 2 * radialPDF (Fintype.card ι) g q) (Ioi (0 : ℝ))) :
    Matrix.of (fun k l ↦ ∫ x : EuclideanSpace ℝ ι,
      ellipticalCovScore dS S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) k *
        ellipticalCovScore dS S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) l
      ∂(ellipticalRadialLawMeasure m S g)) = ellipticalFIM22 (Fintype.card ι) g dvecS S := by
  rw [← ellipticalFIM22_eq_integral_score dS dvecS hdvec hS hdS hg_meas hg_nn hint_p hp_norm
    hint_score hscore hint_sq]
  ext k l; simp only [Matrix.of_apply]
  exact integral_ellipticalRadialLawMeasure_eq m hS g
    ((measurable_ellipticalCovScore dS S hg_meas k).mul
      (measurable_ellipticalCovScore dS S hg_meas l))

/-- Observation-space cross-FIM between `ellipticalLocScore` and `ellipticalCovScore` vanishes
under `ellipticalRadialLawMeasure m S g`. -/
theorem ellipticalLocScore_ellipticalCovScore_crossFIM_ellipticalRadialLawMeasure_eq_zero
    {ι q₁ q₂ : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (dm : Matrix ι q₁ ℝ) (dS : q₂ → Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} (hg_meas : Measurable g) :
    Matrix.of (fun k l ↦ ∫ x : EuclideanSpace ℝ ι,
      ellipticalLocScore dm S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) k *
        ellipticalCovScore dS S g (WithLp.toLp 2 (Matrix.posDefInvSqrt S *ᵥ (x.ofLp - m))) l
      ∂(ellipticalRadialLawMeasure m S g)) = 0 := by
  rw [← ellipticalLocScore_ellipticalCovScore_crossFIM_eq_zero dm dS S g]
  ext k l; simp only [Matrix.of_apply]
  exact integral_ellipticalRadialLawMeasure_eq m hS g
    ((measurable_ellipticalLocScore dm S hg_meas k).mul
      (measurable_ellipticalCovScore dS S hg_meas l))

/-- Link to Eq. (5): the Gaussian location Slepian–Bangs block equals `dmᵀ * S⁻¹ * dm`. -/
theorem ellipticalFIM11_gaussianGenerator_eq_mul {ι q₁ : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (dm : Matrix ι q₁ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM11 n (gaussianGenerator n) dm S = dmᵀ * S⁻¹ * dm :=
  ellipticalFIM11_gaussianGenerator hn dm S

/-- Link to Eq. (6): the Gaussian covariance Slepian–Bangs block equals
`(2⁻¹ : ℝ) • (dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS)`. -/
theorem ellipticalFIM22_gaussianGenerator_eq_smul_kronecker
    {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) :
    ellipticalFIM22 n (gaussianGenerator n) dvecS S =
      (2⁻¹ : ℝ) • (dvecSᵀ * (S⁻¹ ⊗ₖ S⁻¹) * dvecS) := by
  rw [ellipticalFIM22_gaussianGenerator hn, covBasisM1_def]

end Papers.arxiv_2604_06974
