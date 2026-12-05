module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2606_30674.ShellGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Kirchhoff–Love Shell Kinematics, Koiter Strain, Energetic Weak Form, and Stress Resultants

Formalizes the three-dimensional Kirchhoff–Love shell deformation gradient, block-diagonal right
Cauchy–Green deformation tensor and its exact inverse, ambient and covariant Green–Lagrange strain
decomposition, Koiter membrane-bending expansion, internal energy functional, plane-stress virtual
work reduction, and through-thickness stress resultants from `arXiv:2606.30674`
(`arXiv:2606.30674v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_30674.shellDeformGrad`,
  `Papers.arxiv_2606_30674.transpose_mul_shellDeformGrad`,
  `Papers.arxiv_2606_30674.shellBlockCauchyGreen`,
  `Papers.arxiv_2606_30674.inv_shellBlockCauchyGreen`,
  `Papers.arxiv_2606_30674.shellGreenLagrangeStrain`,
  `Papers.arxiv_2606_30674.curvilinear_greenLagrange_decomp`.
- `Papers.arxiv_2606_30674.membraneStrain`, `Papers.arxiv_2606_30674.bendingStrain`,
  `Papers.arxiv_2606_30674.koiterInPlaneStrain`,
  `Papers.arxiv_2606_30674.shellInPlaneGreenLagrangeStrain`,
  `Papers.arxiv_2606_30674.shellInPlaneGreenLagrangeStrain_quadratic_expansion`,
  `Papers.arxiv_2606_30674.shellInPlaneGreenLagrangeStrain_eq_koiter_add_sq`,
  `Papers.arxiv_2606_30674.deriv_shellInPlaneGreenLagrangeStrain_zero`.
- `Papers.arxiv_2606_30674.totalPotentialEnergy`,
  `Papers.arxiv_2606_30674.shellInternalEnergy`,
  `Papers.arxiv_2606_30674.frobInner_plane_stress_reduction`,
  `Papers.arxiv_2606_30674.shellInternalVirtualWork_plane_stress_reduction`,
  `Papers.arxiv_2606_30674.jacobianCorrection`, `Papers.arxiv_2606_30674.membraneResultant`,
  `Papers.arxiv_2606_30674.bendingResultant`,
  `Papers.arxiv_2606_30674.integral_frobInner_koiterInPlaneStrain`.

## Source correspondence

Corresponds to `dielectric_shells.tex`:
- Section 2.2 (`\label{sec:shell_kinematics}`, lines 555–600):
  `\label{eq:right_cauchy_green_simplified}`, `\label{eq:GL_strian_2}`.
- Section 2.3 (`\label{subsec:weak_formulation}`, lines 601–647): `\label{eq:internal_energy}`,
  and the plane-stress Remark.
- Section 2.4.4 & Section 2.5 (`\label{sec:Resultants}`, lines 755–784):
  `\label{eq:stress_resultants}`, and total energy variation.

## Formalization Notes

None in Sections 2.2, 2.3, 2.4.4, or 2.5.
-/

public section

namespace Papers.arxiv_2606_30674

open Filter MeasureTheory Matrix
open TauCeti.PDE (crossVec3)
open scoped Topology Matrix

noncomputable section

/-! ### Shell kinematics, block-diagonal right Cauchy–Green tensor, and Koiter strain -/

private lemma inner_fin3_eq' (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Three-dimensional shell deformation gradient tensor `F = ∑_i g_i ⊗ ḡ^i`. -/
def shellDeformGrad (gvec gbarDual : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ := ∑ i : Fin 3, Matrix.vecMulVec (gvec i).ofLp (gbarDual i).ofLp
/-- Definitional outer-product sum formula for `shellDeformGrad`. -/
theorem shellDeformGrad_def (gvec gbarDual : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    shellDeformGrad gvec gbarDual =
      ∑ i : Fin 3, Matrix.vecMulVec (gvec i).ofLp (gbarDual i).ofLp := by rfl
/-- Entrywise evaluation of `shellDeformGrad`. -/
@[simp, grind =] theorem shellDeformGrad_apply
    (gvec gbarDual : Fin 3 → EuclideanSpace ℝ (Fin 3)) (p q : Fin 3) :
    shellDeformGrad gvec gbarDual p q = ∑ i : Fin 3, gvec i p * gbarDual i q := by
  rw [shellDeformGrad_def, Matrix.sum_apply]; simp [Matrix.vecMulVec_apply]

/-- Right Cauchy–Green tensor `C = Fᵀ F = ∑_{i,j} (g_i · g_j) ḡ^i ⊗ ḡ^j` of `shellDeformGrad`. -/
theorem transpose_mul_shellDeformGrad (gvec gbarDual : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (shellDeformGrad gvec gbarDual)ᵀ * shellDeformGrad gvec gbarDual =
      ∑ i : Fin 3, ∑ j : Fin 3,
        inner ℝ (gvec i) (gvec j) • Matrix.vecMulVec (gbarDual i).ofLp (gbarDual j).ofLp := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shellDeformGrad_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, inner_fin3_eq']
  ring

/-- Identity deformation gradient `∑_i ḡ_i ⊗ ḡ^i = I` when `ḡ` has nonvanishing Gram
determinant. -/
theorem shellDeformGrad_self_dualBasis {gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gbar).det ≠ 0) :
    shellDeformGrad gbar (dualBasis gbar) = 1 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p j ↦ gbar j p
  have hBTB : Bᵀ * B = shellBasisGram gbar := by
    ext i j
    simp [B, Matrix.mul_apply, Fin.sum_univ_three, shellBasisGram_apply, inner_fin3_eq']
  have hBdet : IsUnit B.det := by
    have hsq : B.det * B.det = (shellBasisGram gbar).det := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hBTB
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hdet ?_
    rw [← hsq, h0, zero_mul]
  have hmul : shellDeformGrad gbar (dualBasis gbar) * B = B := by
    ext p j
    have hij := fun i ↦ inner_dualBasis_basis hdet i j
    calc (shellDeformGrad gbar (dualBasis gbar) * B) p j
        = ∑ q : Fin 3, (∑ i : Fin 3, gbar i p * dualBasis gbar i q) * gbar j q := by
          simp [B, Matrix.mul_apply]
      _ = ∑ i : Fin 3, gbar i p * inner ℝ (dualBasis gbar i) (gbar j) := by
          simp only [Fin.sum_univ_three, inner_fin3_eq']; ring
      _ = gbar j p := by simp [hij]
  calc shellDeformGrad gbar (dualBasis gbar)
      = shellDeformGrad gbar (dualBasis gbar) * (B * B⁻¹) := by
        rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
    _ = (shellDeformGrad gbar (dualBasis gbar) * B) * B⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 := by rw [hmul, Matrix.mul_nonsing_inv B hBdet]

/-- Metric resolution of the three-dimensional identity tensor `I = ∑_{i,j} ḡ_{ij} ḡ^i ⊗ ḡ^j`. -/
theorem sum_shellBasisGram_dualBasis_eq_one {gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gbar).det ≠ 0) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      shellBasisGram gbar i j • Matrix.vecMulVec (dualBasis gbar i).ofLp (dualBasis gbar j).ofLp) =
      1 := by
  have h1 := shellDeformGrad_self_dualBasis hdet
  have htr := transpose_mul_shellDeformGrad gbar (dualBasis gbar)
  rw [h1, Matrix.transpose_one, Matrix.one_mul] at htr
  simpa [shellBasisGram_apply] using htr.symm

/-- Membrane-dominated block-diagonal covariant right Cauchy–Green matrix with in-plane block
`g2D` and normal stretch entry `lam3 ^ 2`. -/
def shellBlockCauchyGreen (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![g2D 0 0, g2D 0 1, 0], ![g2D 1 0, g2D 1 1, 0], ![0, 0, lam3 ^ 2]]
/-- Definitional block-matrix formula for `shellBlockCauchyGreen`. -/
theorem shellBlockCauchyGreen_def (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    shellBlockCauchyGreen g2D lam3 =
      Matrix.of ![![g2D 0 0, g2D 0 1, 0], ![g2D 1 0, g2D 1 1, 0], ![0, 0, lam3 ^ 2]] := by rfl
/-- In-plane `(α, β)` block entries of `shellBlockCauchyGreen`. -/
@[simp] theorem shellBlockCauchyGreen_castSucc_castSucc (g2D : Matrix (Fin 2) (Fin 2) ℝ)
    (lam3 : ℝ) (α β : Fin 2) :
    shellBlockCauchyGreen g2D lam3 (Fin.castSucc α) (Fin.castSucc β) = g2D α β := by
  fin_cases α <;> fin_cases β <;> rfl
/-- Off-block `(α, 3)` entries of `shellBlockCauchyGreen` vanish. -/
@[simp] theorem shellBlockCauchyGreen_castSucc_two (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ)
    (α : Fin 2) : shellBlockCauchyGreen g2D lam3 (Fin.castSucc α) 2 = 0 := by fin_cases α <;> rfl
/-- Off-block `(3, α)` entries of `shellBlockCauchyGreen` vanish. -/
@[simp] theorem shellBlockCauchyGreen_two_castSucc (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ)
    (α : Fin 2) : shellBlockCauchyGreen g2D lam3 2 (Fin.castSucc α) = 0 := by fin_cases α <;> rfl
/-- Normal `(3, 3)` entry of `shellBlockCauchyGreen`. -/
@[simp, grind =] theorem shellBlockCauchyGreen_two_two (g2D : Matrix (Fin 2) (Fin 2) ℝ)
    (lam3 : ℝ) : shellBlockCauchyGreen g2D lam3 2 2 = lam3 ^ 2 := by rfl

/-- Symmetry of `shellBlockCauchyGreen` when `g2D` is symmetric. -/
theorem isSymm_shellBlockCauchyGreen {g2D : Matrix (Fin 2) (Fin 2) ℝ} (hg : g2D.IsSymm)
    (lam3 : ℝ) : (shellBlockCauchyGreen g2D lam3).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shellBlockCauchyGreen_def, Matrix.IsSymm.ext_iff.mp hg 0 1]

/-- Determinant factorization `(shellBlockCauchyGreen g2D lam3).det = g2D.det * lam3 ^ 2`. -/
@[simp] theorem det_shellBlockCauchyGreen (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    (shellBlockCauchyGreen g2D lam3).det = g2D.det * lam3 ^ 2 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [shellBlockCauchyGreen_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact block-diagonal inverse `(shellBlockCauchyGreen g2D lam3)⁻¹ =
shellBlockCauchyGreen g2D⁻¹ lam3⁻¹` with `(3, 3)` entry `(lam3 ^ 2)⁻¹`. -/
theorem inv_shellBlockCauchyGreen {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ}
    (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    (shellBlockCauchyGreen g2D lam3)⁻¹ = shellBlockCauchyGreen g2D⁻¹ lam3⁻¹ := by
  have hmul : shellBlockCauchyGreen g2D lam3 * shellBlockCauchyGreen g2D⁻¹ lam3⁻¹ = 1 := by
    have h2 : g2D * g2D⁻¹ = 1 := Matrix.mul_nonsing_inv g2D (isUnit_iff_ne_zero.mpr hg)
    have h00 := congr_fun (congr_fun h2 0) 0
    have h01 := congr_fun (congr_fun h2 0) 1
    have h10 := congr_fun (congr_fun h2 1) 0
    have h11 := congr_fun (congr_fun h2 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three] using h00
    · simpa [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three] using h01
    · simp [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three] using h10
    · simpa [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three] using h11
    · simp [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [shellBlockCauchyGreen_def, Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [Fin.reduceFinMk, shellBlockCauchyGreen_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.one_apply_eq]
      field_simp [hlam]; ring
  exact Matrix.inv_eq_right_inv hmul

/-- Normal `(3, 3)` entry `(lam3 ^ 2)⁻¹` of `(shellBlockCauchyGreen g2D lam3)⁻¹`. -/
theorem inv_shellBlockCauchyGreen_two_two {g2D : Matrix (Fin 2) (Fin 2) ℝ} {lam3 : ℝ}
    (hg : g2D.det ≠ 0) (hlam : lam3 ≠ 0) :
    (shellBlockCauchyGreen g2D lam3)⁻¹ 2 2 = (lam3 ^ 2)⁻¹ := by
  rw [inv_shellBlockCauchyGreen hg hlam, shellBlockCauchyGreen_two_two, inv_pow]

/-- Block-diagonal covariant Green–Lagrange strain matrix
`E = (1 / 2) • (shellBlockCauchyGreen g2D lam3 - shellBlockCauchyGreen gbar2D 1)`. -/
def shellGreenLagrangeStrain (gbar2D g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (shellBlockCauchyGreen g2D lam3 - shellBlockCauchyGreen gbar2D 1)
/-- Definitional formula for `shellGreenLagrangeStrain`. -/
theorem shellGreenLagrangeStrain_def (gbar2D g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    shellGreenLagrangeStrain gbar2D g2D lam3 =
      (1 / 2 : ℝ) • (shellBlockCauchyGreen g2D lam3 - shellBlockCauchyGreen gbar2D 1) := by rfl
/-- In-plane `(α, β)` entries of `shellGreenLagrangeStrain`. -/
@[simp] theorem shellGreenLagrangeStrain_castSucc_castSucc
    (gbar2D g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) (α β : Fin 2) :
    shellGreenLagrangeStrain gbar2D g2D lam3 (Fin.castSucc α) (Fin.castSucc β) =
      (1 / 2 : ℝ) * (g2D α β - gbar2D α β) := by
  simp [shellGreenLagrangeStrain_def]
/-- Normal `(3, 3)` entry `(lam3 ^ 2 - 1) / 2` of `shellGreenLagrangeStrain`. -/
@[simp] theorem shellGreenLagrangeStrain_two_two
    (gbar2D g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    shellGreenLagrangeStrain gbar2D g2D lam3 2 2 = (1 / 2 : ℝ) * (lam3 ^ 2 - 1) := by
  simp [shellGreenLagrangeStrain_def]

/-- Ambient three-dimensional curvilinear Green–Lagrange strain decomposition
`(C - I) / 2 = ∑_{α,β} ((g_{αβ} - ḡ_{αβ}) / 2) ḡ^α ⊗ ḡ^β + ((λ₃² - 1) / 2) ḡ³ ⊗ ḡ³`
for any block-diagonal reference basis `ḡ` with `ḡ_{α3} = 0` and `ḡ_{33} = 1`. -/
theorem curvilinear_greenLagrange_decomp {gbar : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hdet : (shellBasisGram gbar).det ≠ 0)
    (horth : ∀ α : Fin 2, shellBasisGram gbar (Fin.castSucc α) 2 = 0 ∧
      shellBasisGram gbar 2 (Fin.castSucc α) = 0)
    (hnorm : shellBasisGram gbar 2 2 = 1)
    (g2D : Matrix (Fin 2) (Fin 2) ℝ) (lam3 : ℝ) :
    (1 / 2 : ℝ) •
        ((∑ α : Fin 2, ∑ β : Fin 2,
            g2D α β • Matrix.vecMulVec (dualBasis gbar (Fin.castSucc α)).ofLp
              (dualBasis gbar (Fin.castSucc β)).ofLp +
          (lam3 ^ 2) • Matrix.vecMulVec (dualBasis gbar 2).ofLp (dualBasis gbar 2).ofLp) -
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      ∑ α : Fin 2, ∑ β : Fin 2,
        ((1 / 2 : ℝ) * (g2D α β - shellBasisGram gbar (Fin.castSucc α) (Fin.castSucc β))) •
          Matrix.vecMulVec (dualBasis gbar (Fin.castSucc α)).ofLp
            (dualBasis gbar (Fin.castSucc β)).ofLp +
        ((1 / 2 : ℝ) * (lam3 ^ 2 - 1)) •
          Matrix.vecMulVec (dualBasis gbar 2).ofLp (dualBasis gbar 2).ofLp := by
  rw [← sum_shellBasisGram_dualBasis_eq_one hdet]
  have h0 := horth 0; have h1 := horth 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  ext p q
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
    h0.1, h0.2, h1.1, h1.2, hnorm, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Mid-surface membrane strain tensor `ε_{αβ} = (a_{αβ} - ā_{αβ}) / 2`. -/
def membraneStrain (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (midSurfaceMetric2D x θ - midSurfaceMetric2D xbar θ)
/-- Definitional formula for `membraneStrain`. -/
theorem membraneStrain_def (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    membraneStrain xbar x θ =
      (1 / 2 : ℝ) • (midSurfaceMetric2D x θ - midSurfaceMetric2D xbar θ) := by rfl
/-- Entrywise evaluation of `membraneStrain`. -/
@[simp, grind =] theorem membraneStrain_apply
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    membraneStrain xbar x θ α β =
      (1 / 2 : ℝ) * (midSurfaceMetric2D x θ α β - midSurfaceMetric2D xbar θ α β) := by rfl
/-- Vanishing of `membraneStrain` in the undeformed configuration. -/
@[simp] theorem membraneStrain_self (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : membraneStrain xbar xbar θ = 0 := by ext α β; simp

/-- Mid-surface bending strain tensor `κ_{αβ} = -b_{αβ} + b̄_{αβ}`. -/
def bendingStrain (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  -secondFundamentalForm x θ + secondFundamentalForm xbar θ
/-- Definitional formula for `bendingStrain`. -/
theorem bendingStrain_def (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    bendingStrain xbar x θ = -secondFundamentalForm x θ + secondFundamentalForm xbar θ := by rfl
/-- Entrywise evaluation of `bendingStrain`. -/
@[simp, grind =] theorem bendingStrain_apply
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    bendingStrain xbar x θ α β =
      -secondFundamentalForm x θ α β + secondFundamentalForm xbar θ α β := by rfl
/-- Vanishing of `bendingStrain` in the undeformed configuration. -/
@[simp] theorem bendingStrain_self (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : bendingStrain xbar xbar θ = 0 := by ext α β; simp

/-- Koiter through-thickness linear in-plane strain decomposition `Ẽ(θ³) = ε + θ³ κ`. -/
def koiterInPlaneStrain (ε κ : Matrix (Fin 2) (Fin 2) ℝ) (θ3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ε + θ3 • κ
/-- Definitional formula for `koiterInPlaneStrain`. -/
theorem koiterInPlaneStrain_def (ε κ : Matrix (Fin 2) (Fin 2) ℝ) (θ3 : ℝ) :
    koiterInPlaneStrain ε κ θ3 = ε + θ3 • κ := by rfl
/-- Entrywise evaluation of `koiterInPlaneStrain`. -/
@[simp, grind =] theorem koiterInPlaneStrain_apply (ε κ : Matrix (Fin 2) (Fin 2) ℝ) (θ3 : ℝ)
    (α β : Fin 2) : koiterInPlaneStrain ε κ θ3 α β = ε α β + θ3 * κ α β := by rfl
/-- Mid-surface evaluation `θ³ = 0` of `koiterInPlaneStrain`. -/
@[simp] theorem koiterInPlaneStrain_zero (ε κ : Matrix (Fin 2) (Fin 2) ℝ) :
    koiterInPlaneStrain ε κ 0 = ε := by ext α β; simp

/-- Tangential `2 × 2` submatrix `ḡ_{αβ}` of the three-dimensional reference shell metric. -/
def refShellMetric2D (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (refShellMetric xbar θ θ3).submatrix Fin.castSucc Fin.castSucc
/-- Definitional submatrix formula for `refShellMetric2D`. -/
theorem refShellMetric2D_def (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    refShellMetric2D xbar θ θ3 =
      (refShellMetric xbar θ θ3).submatrix Fin.castSucc Fin.castSucc := by rfl
/-- Entrywise evaluation of `refShellMetric2D`. -/
@[simp, grind =] theorem refShellMetric2D_apply
    (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) (α β : Fin 2) :
    refShellMetric2D xbar θ θ3 α β =
      refShellMetric xbar θ θ3 (Fin.castSucc α) (Fin.castSucc β) := by rfl

/-- Tangential `2 × 2` submatrix `g_{αβ}` of the three-dimensional deformed shell metric. -/
def defShellMetric2D (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (defShellMetric x lam3 θ θ3).submatrix Fin.castSucc Fin.castSucc
/-- Definitional submatrix formula for `defShellMetric2D`. -/
theorem defShellMetric2D_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    defShellMetric2D x lam3 θ θ3 =
      (defShellMetric x lam3 θ θ3).submatrix Fin.castSucc Fin.castSucc := by rfl
/-- Entrywise evaluation of `defShellMetric2D`. -/
@[simp, grind =] theorem defShellMetric2D_apply
    (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) (α β : Fin 2) :
    defShellMetric2D x lam3 θ θ3 α β =
      defShellMetric x lam3 θ θ3 (Fin.castSucc α) (Fin.castSucc β) := by rfl

/-- Exact three-dimensional shell in-plane Green–Lagrange strain tensor
`Ẽ_{αβ}(θ³) = (g_{αβ}(θ³) - ḡ_{αβ}(θ³)) / 2`. -/
def shellInPlaneGreenLagrangeStrain
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (defShellMetric2D x lam3 θ θ3 - refShellMetric2D xbar θ θ3)
/-- Definitional formula for `shellInPlaneGreenLagrangeStrain`. -/
theorem shellInPlaneGreenLagrangeStrain_def
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    shellInPlaneGreenLagrangeStrain xbar x lam3 θ θ3 =
      (1 / 2 : ℝ) • (defShellMetric2D x lam3 θ θ3 - refShellMetric2D xbar θ θ3) := by rfl
/-- Entrywise evaluation of `shellInPlaneGreenLagrangeStrain`. -/
@[simp, grind =] theorem shellInPlaneGreenLagrangeStrain_apply
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) (α β : Fin 2) :
    shellInPlaneGreenLagrangeStrain xbar x lam3 θ θ3 α β =
      (1 / 2 : ℝ) * (defShellMetric2D x lam3 θ θ3 α β - refShellMetric2D xbar θ θ3 α β) := by rfl

/-- Exact agreement at the mid-surface `θ³ = 0` between `shellInPlaneGreenLagrangeStrain`
and `membraneStrain`. -/
@[simp] theorem shellInPlaneGreenLagrangeStrain_zero
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    shellInPlaneGreenLagrangeStrain xbar x lam3 θ 0 = membraneStrain xbar x θ := by
  ext α β; simp

/-- Quadratic director-derivative remainder `(d_{,α} · d_{,β} - n̄_{,α} · n̄_{,β}) / 2` in the
exact through-thickness Green–Lagrange strain expansion. -/
def shellQuadraticStrainRemainder
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    (1 / 2 : ℝ) *
      (inner ℝ (surfPartial (shellDirector lam3 x) α θ)
          (surfPartial (shellDirector lam3 x) β θ) -
        inner ℝ (surfPartial (midSurfaceNormal xbar) α θ)
          (surfPartial (midSurfaceNormal xbar) β θ))
/-- Definitional formula for `shellQuadraticStrainRemainder`. -/
theorem shellQuadraticStrainRemainder_def
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    shellQuadraticStrainRemainder xbar x lam3 θ =
      Matrix.of fun α β ↦
        (1 / 2 : ℝ) *
          (inner ℝ (surfPartial (shellDirector lam3 x) α θ)
              (surfPartial (shellDirector lam3 x) β θ) -
            inner ℝ (surfPartial (midSurfaceNormal xbar) α θ)
              (surfPartial (midSurfaceNormal xbar) β θ)) := by rfl
/-- Entrywise evaluation of `shellQuadraticStrainRemainder`. -/
@[simp, grind =] theorem shellQuadraticStrainRemainder_apply
    (xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (lam3 : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    shellQuadraticStrainRemainder xbar x lam3 θ α β =
      (1 / 2 : ℝ) *
        (inner ℝ (surfPartial (shellDirector lam3 x) α θ)
            (surfPartial (shellDirector lam3 x) β θ) -
          inner ℝ (surfPartial (midSurfaceNormal xbar) α θ)
            (surfPartial (midSurfaceNormal xbar) β θ)) := by rfl

/-- Exact quadratic expansion of `shellInPlaneGreenLagrangeStrain` in `θ³` for arbitrary
differentiable thickness stretch `lam3`, proved via the Weingarten identity and `a_α · n = 0`. -/
theorem shellInPlaneGreenLagrangeStrain_quadratic_expansion
    {xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {lam3 : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hxbar : ContDiffAt ℝ 2 xbar θ) (hx : ContDiffAt ℝ 2 x θ)
    (hnbar : DifferentiableAt ℝ (midSurfaceNormal xbar) θ)
    (hn : DifferentiableAt ℝ (midSurfaceNormal x) θ)
    (hlam3 : DifferentiableAt ℝ lam3 θ) (θ3 : ℝ) (α β : Fin 2) :
    shellInPlaneGreenLagrangeStrain xbar x lam3 θ θ3 α β =
      membraneStrain xbar x θ α β +
        θ3 * (-lam3 θ * secondFundamentalForm x θ α β + secondFundamentalForm xbar θ α β) +
        θ3 ^ 2 * shellQuadraticStrainRemainder xbar x lam3 θ α β := by
  have hd_α := surfPartial_smul hlam3 hn α
  have hd_β := surfPartial_smul hlam3 hn β
  have hwbar_αβ := secondFundamentalForm_eq_neg_inner_surfPartial_normal
    (diffAt_midSurfaceTangent_of_contDiffAt_two hxbar α) hnbar β
  have hwbar_βα := secondFundamentalForm_eq_neg_inner_surfPartial_normal
    (diffAt_midSurfaceTangent_of_contDiffAt_two hxbar β) hnbar α
  have hw_αβ := secondFundamentalForm_eq_neg_inner_surfPartial_normal
    (diffAt_midSurfaceTangent_of_contDiffAt_two hx α) hn β
  have hw_βα := secondFundamentalForm_eq_neg_inner_surfPartial_normal
    (diffAt_midSurfaceTangent_of_contDiffAt_two hx β) hn α
  have hsymm_bar := Matrix.IsSymm.ext_iff.mp (isSymm_secondFundamentalForm hxbar) β α
  have hsymm := Matrix.IsSymm.ext_iff.mp (isSymm_secondFundamentalForm hx) β α
  simp only [shellInPlaneGreenLagrangeStrain_apply, defShellMetric2D_apply,
    refShellMetric2D_apply, defShellMetric_apply, refShellMetric_apply,
    defShellBasis_castSucc, refShellBasis_castSucc, membraneStrain_apply,
    midSurfaceMetric2D_apply, shellQuadraticStrainRemainder_apply]
  have hd_inner_1 : inner ℝ (midSurfaceTangent x α θ) (surfPartial (shellDirector lam3 x) β θ) =
      -lam3 θ * secondFundamentalForm x θ α β := by
    rw [shellDirector_def, hd_β, inner_add_right, inner_smul_right, inner_smul_right,
      inner_midSurfaceTangent_midSurfaceNormal, hw_αβ]
    ring
  have hd_inner_2 : inner ℝ (surfPartial (shellDirector lam3 x) α θ) (midSurfaceTangent x β θ) =
      -lam3 θ * secondFundamentalForm x θ α β := by
    rw [real_inner_comm, shellDirector_def, hd_α, inner_add_right, inner_smul_right,
      inner_smul_right, inner_midSurfaceTangent_midSurfaceNormal, hsymm, hw_βα]
    ring
  have hbar_inner_1 : inner ℝ (midSurfaceTangent xbar α θ)
      (surfPartial (midSurfaceNormal xbar) β θ) = -secondFundamentalForm xbar θ α β := by
    linarith [hwbar_αβ]
  have hbar_inner_2 : inner ℝ (surfPartial (midSurfaceNormal xbar) α θ)
      (midSurfaceTangent xbar β θ) = -secondFundamentalForm xbar θ α β := by
    rw [real_inner_comm]; linarith [hwbar_βα, hsymm_bar]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hd_inner_1, hd_inner_2, hbar_inner_1, hbar_inner_2]
  ring

/-- Exact decomposition `Ẽ(θ³) = koiterInPlaneStrain ε κ θ³ + (θ³)² R` when `lam3 θ = 1`. -/
theorem shellInPlaneGreenLagrangeStrain_eq_koiter_add_sq
    {xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {lam3 : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hxbar : ContDiffAt ℝ 2 xbar θ) (hx : ContDiffAt ℝ 2 x θ)
    (hnbar : DifferentiableAt ℝ (midSurfaceNormal xbar) θ)
    (hn : DifferentiableAt ℝ (midSurfaceNormal x) θ)
    (hlam3 : DifferentiableAt ℝ lam3 θ) (hlam3_one : lam3 θ = 1) (θ3 : ℝ) :
    shellInPlaneGreenLagrangeStrain xbar x lam3 θ θ3 =
      koiterInPlaneStrain (membraneStrain xbar x θ) (bendingStrain xbar x θ) θ3 +
        (θ3 ^ 2) • shellQuadraticStrainRemainder xbar x lam3 θ := by
  ext α β
  rw [shellInPlaneGreenLagrangeStrain_quadratic_expansion hxbar hx hnbar hn hlam3 θ3 α β,
    hlam3_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, koiterInPlaneStrain_apply,
    bendingStrain_apply]
  ring

/-- Exact first-order agreement in `θ³` at `θ³ = 0` between the three-dimensional in-plane
Green–Lagrange strain and `koiterInPlaneStrain` when `lam3 θ = 1`. -/
theorem deriv_shellInPlaneGreenLagrangeStrain_zero
    {xbar x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {lam3 : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hxbar : ContDiffAt ℝ 2 xbar θ) (hx : ContDiffAt ℝ 2 x θ)
    (hnbar : DifferentiableAt ℝ (midSurfaceNormal xbar) θ)
    (hn : DifferentiableAt ℝ (midSurfaceNormal x) θ)
    (hlam3 : DifferentiableAt ℝ lam3 θ) (hlam3_one : lam3 θ = 1) (α β : Fin 2) :
    deriv (fun t ↦ shellInPlaneGreenLagrangeStrain xbar x lam3 θ t α β) 0 =
      deriv (fun t ↦
        koiterInPlaneStrain (membraneStrain xbar x θ) (bendingStrain xbar x θ) t α β) 0 := by
  have hfun : (fun t ↦ shellInPlaneGreenLagrangeStrain xbar x lam3 θ t α β) =
      fun t ↦ membraneStrain xbar x θ α β + t * bendingStrain xbar x θ α β +
        t ^ 2 * shellQuadraticStrainRemainder xbar x lam3 θ α β := by
    ext t
    have hq := congr_fun (congr_fun
      (shellInPlaneGreenLagrangeStrain_eq_koiter_add_sq hxbar hx hnbar hn hlam3 hlam3_one t) α) β
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc] using hq
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦
      membraneStrain xbar x θ α β + t * bendingStrain xbar x θ α β)
      (bendingStrain xbar x θ α β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bendingStrain xbar x θ α β)).const_add
      (membraneStrain xbar x θ α β)
  have hsq : HasDerivAt (fun t : ℝ ↦
      t ^ 2 * shellQuadraticStrainRemainder xbar x lam3 θ α β) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (shellQuadraticStrainRemainder xbar x lam3 θ α β))
  have hd1 : HasDerivAt (fun t : ℝ ↦
      membraneStrain xbar x θ α β + t * bendingStrain xbar x θ α β +
        t ^ 2 * shellQuadraticStrainRemainder xbar x lam3 θ α β)
      (bendingStrain xbar x θ α β) 0 := by
    simpa using hlin.fun_add hsq
  have hd2 : HasDerivAt (fun t : ℝ ↦
      koiterInPlaneStrain (membraneStrain xbar x θ) (bendingStrain xbar x θ) t α β)
      (bendingStrain xbar x θ α β) 0 := by
    simpa [koiterInPlaneStrain_apply] using hlin
  rw [hd1.deriv, hd2.deriv]

/-! ### Energetic formulation, plane-stress virtual work reduction, and stress resultants -/

/-- Total potential energy `Π_tot = Π_int + Π_ext` of the electroelastic shell system. -/
def totalPotentialEnergy (Pint Pext : ℝ) : ℝ := Pint + Pext
/-- Definitional sum formula for `totalPotentialEnergy`. -/
theorem totalPotentialEnergy_def (Pint Pext : ℝ) :
    totalPotentialEnergy Pint Pext = Pint + Pext := by rfl
/-- Stationary equilibrium weak form `δΠ_tot = 0 ↔ δΠ_int = -δΠ_ext`. -/
@[simp] theorem totalPotentialEnergy_eq_zero_iff {dPint dPext : ℝ} :
    totalPotentialEnergy dPint dPext = 0 ↔ dPint = -dPext := by
  rw [totalPotentialEnergy_def, add_eq_zero_iff_eq_neg]

/-- Three-dimensional electroelastic shell internal energy functional enforcing `J = 1` via
Lagrange multiplier `p0`. -/
def shellInternalEnergy (Ωbar : Set (EuclideanSpace ℝ (Fin 3)))
    (Wmech Welec p0 J : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ x in Ωbar, Wmech x) + (∫ x in Ωbar, Welec x) - (∫ x in Ωbar, p0 x * (J x - 1))
/-- Definitional formula for `shellInternalEnergy`. -/
theorem shellInternalEnergy_def (Ωbar : Set (EuclideanSpace ℝ (Fin 3)))
    (Wmech Welec p0 J : EuclideanSpace ℝ (Fin 3) → ℝ) :
    shellInternalEnergy Ωbar Wmech Welec p0 J =
      (∫ x in Ωbar, Wmech x) + (∫ x in Ωbar, Welec x) - (∫ x in Ωbar, p0 x * (J x - 1)) := by rfl

/-- Combination of `shellInternalEnergy` into a single domain integral over `Ωbar`. -/
theorem shellInternalEnergy_eq_integral {Ωbar : Set (EuclideanSpace ℝ (Fin 3))}
    {Wmech Welec p0 J : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmech : IntegrableOn Wmech Ωbar) (helec : IntegrableOn Welec Ωbar)
    (hp : IntegrableOn (fun x ↦ p0 x * (J x - 1)) Ωbar) :
    shellInternalEnergy Ωbar Wmech Welec p0 J =
      ∫ x in Ωbar, (Wmech x + Welec x - p0 x * (J x - 1)) := by
  have h1 : (∫ x in Ωbar, (Wmech x + Welec x - p0 x * (J x - 1))) =
      (∫ x in Ωbar, (Wmech x + Welec x)) - ∫ x in Ωbar, p0 x * (J x - 1) :=
    integral_sub (hmech.add helec) hp
  have h2 : (∫ x in Ωbar, (Wmech x + Welec x)) =
      (∫ x in Ωbar, Wmech x) + ∫ x in Ωbar, Welec x :=
    integral_add hmech helec
  rw [shellInternalEnergy_def, h1, h2]

/-- Reduction of `shellInternalEnergy` on incompressible states satisfying `∀ x ∈ Ωbar, J x = 1`. -/
theorem shellInternalEnergy_of_incompressible {Ωbar : Set (EuclideanSpace ℝ (Fin 3))}
    {Wmech Welec p0 J : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hJ : ∀ x ∈ Ωbar, J x = 1) :
    shellInternalEnergy Ωbar Wmech Welec p0 J =
      (∫ x in Ωbar, Wmech x) + (∫ x in Ωbar, Welec x) := by
  have hp0 : (∫ x in Ωbar, p0 x * (J x - 1)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hJ x hx]
  rw [shellInternalEnergy_def, hp0, sub_zero]

/-- Plane-stress Frobenius virtual work reduction: when `S^{33} = 0` and transverse shear
stresses `S^{α3} = S^{3α} = 0` vanish, `S : δE` reduces to the `2 × 2` in-plane contraction. -/
theorem frobInner_plane_stress_reduction (S δE : Matrix (Fin 3) (Fin 3) ℝ)
    (h33 : S 2 2 = 0)
    (hshear : ∀ α : Fin 2, S (Fin.castSucc α) 2 = 0 ∧ S 2 (Fin.castSucc α) = 0) :
    Matrix.frobInner S δE =
      Matrix.frobInner (S.submatrix Fin.castSucc Fin.castSucc)
        (δE.submatrix Fin.castSucc Fin.castSucc) := by
  have h0 := hshear 0; have h1 := hshear 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  rw [Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.submatrix_apply,
    Fin.castSucc_zero, Fin.castSucc_one, h33, h0.1, h0.2, h1.1, h1.2]
  ring

/-- Internal virtual work domain integral `∫_{Ω̄} S : δE dV`. -/
def shellInternalVirtualWork (Ωbar : Set (EuclideanSpace ℝ (Fin 3)))
    (S δE : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ x in Ωbar, Matrix.frobInner (S x) (δE x)
/-- Definitional formula for `shellInternalVirtualWork`. -/
theorem shellInternalVirtualWork_def (Ωbar : Set (EuclideanSpace ℝ (Fin 3)))
    (S δE : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    shellInternalVirtualWork Ωbar S δE = ∫ x in Ωbar, Matrix.frobInner (S x) (δE x) := by rfl

/-- Domain-integral plane-stress virtual work reduction `∫_{Ω̄} S : δE dV = ∫_{Ω̄} S̃ : δẼ dV`. -/
theorem shellInternalVirtualWork_plane_stress_reduction
    {Ωbar : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ωbar)
    (S δE : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (h33 : ∀ x ∈ Ωbar, S x 2 2 = 0)
    (hshear : ∀ x ∈ Ωbar, ∀ α : Fin 2,
      S x (Fin.castSucc α) 2 = 0 ∧ S x 2 (Fin.castSucc α) = 0) :
    shellInternalVirtualWork Ωbar S δE =
      ∫ x in Ωbar, Matrix.frobInner ((S x).submatrix Fin.castSucc Fin.castSucc)
        ((δE x).submatrix Fin.castSucc Fin.castSucc) := by
  rw [shellInternalVirtualWork_def]
  exact setIntegral_congr_fun hΩ fun x hx ↦
    frobInner_plane_stress_reduction (S x) (δE x) (h33 x hx) (hshear x hx)

/-- Through-thickness Jacobian volume correction factor
`J_c = |(ḡ₁ × ḡ₂) · ḡ₃| / |(ā₁ × ā₂) · ā₃|`. -/
def jacobianCorrection (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) : ℝ :=
  |inner ℝ (crossVec3 (refShellBasis xbar 0 θ θ3) (refShellBasis xbar 1 θ θ3))
      (refShellBasis xbar 2 θ θ3)| /
    |inner ℝ (crossVec3 (midSurfaceBasis xbar 0 θ) (midSurfaceBasis xbar 1 θ))
      (midSurfaceBasis xbar 2 θ)|
/-- Definitional ratio formula for `jacobianCorrection`. -/
theorem jacobianCorrection_def (xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (θ3 : ℝ) :
    jacobianCorrection xbar θ θ3 =
      |inner ℝ (crossVec3 (refShellBasis xbar 0 θ θ3) (refShellBasis xbar 1 θ θ3))
          (refShellBasis xbar 2 θ θ3)| /
        |inner ℝ (crossVec3 (midSurfaceBasis xbar 0 θ) (midSurfaceBasis xbar 1 θ))
          (midSurfaceBasis xbar 2 θ)| := by rfl

/-- Scalar triple product of the mid-surface basis equals `midSurfaceJacobian` when `J̄ ≠ 0`. -/
theorem inner_crossVec3_midSurfaceBasis_eq_jacobian
    {xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : midSurfaceJacobian xbar θ ≠ 0) :
    inner ℝ (crossVec3 (midSurfaceBasis xbar 0 θ) (midSurfaceBasis xbar 1 θ))
      (midSurfaceBasis xbar 2 θ) = midSurfaceJacobian xbar θ := by
  rw [midSurfaceBasis_zero, midSurfaceBasis_one, midSurfaceBasis_two, midSurfaceNormal_def,
    inner_smul_right, real_inner_self_eq_norm_sq, ← midSurfaceJacobian_def, sq,
    inv_mul_cancel_left₀ hJ]

/-- Normalization `jacobianCorrection xbar θ 0 = 1` at the shell mid-surface `θ³ = 0`. -/
@[simp] theorem jacobianCorrection_zero
    {xbar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < midSurfaceJacobian xbar θ) :
    jacobianCorrection xbar θ 0 = 1 := by
  rw [jacobianCorrection_def, refShellBasis_zero_thickness, refShellBasis_zero_thickness,
    refShellBasis_zero_thickness, inner_crossVec3_midSurfaceBasis_eq_jacobian (ne_of_gt hJ),
    abs_of_pos hJ, div_self (ne_of_gt hJ)]

/-- In-plane membrane force resultant `n^{αβ} = ∫_{-h̄/2}^{h̄/2} S̃^{αβ} J_c dθ³`. -/
def membraneResultant (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Jc : ℝ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * Jc θ3
/-- Definitional matrix-integral formula for `membraneResultant`. -/
theorem membraneResultant_def (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Jc : ℝ → ℝ) :
    membraneResultant hbar Stilde Jc =
      Matrix.of fun α β ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * Jc θ3 := by rfl
/-- Entrywise evaluation of `membraneResultant`. -/
@[simp, grind =] theorem membraneResultant_apply (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Jc : ℝ → ℝ) (α β : Fin 2) :
    membraneResultant hbar Stilde Jc α β =
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * Jc θ3 := by rfl

/-- Bending moment resultant `m^{αβ} = ∫_{-h̄/2}^{h̄/2} S̃^{αβ} θ³ J_c dθ³`. -/
def bendingResultant (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Jc : ℝ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * θ3 * Jc θ3
/-- Definitional matrix-integral formula for `bendingResultant`. -/
theorem bendingResultant_def (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Jc : ℝ → ℝ) :
    bendingResultant hbar Stilde Jc =
      Matrix.of fun α β ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * θ3 * Jc θ3 := by rfl
/-- Entrywise evaluation of `bendingResultant`. -/
@[simp, grind =] theorem bendingResultant_apply (hbar : ℝ) (Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Jc : ℝ → ℝ) (α β : Fin 2) :
    bendingResultant hbar Stilde Jc α β =
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Stilde θ3 α β * θ3 * Jc θ3 := by rfl

/-- Through-thickness integration of the in-plane internal virtual work density reduces to
`N : δε + M : δκ` in terms of `membraneResultant` and `bendingResultant`. -/
theorem integral_frobInner_koiterInPlaneStrain
    {hbar : ℝ} {Stilde : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Jc : ℝ → ℝ}
    (hN : ∀ α β : Fin 2,
      IntervalIntegrable (fun θ3 ↦ Stilde θ3 α β * Jc θ3) volume (-(hbar / 2)) (hbar / 2))
    (hM : ∀ α β : Fin 2,
      IntervalIntegrable (fun θ3 ↦ Stilde θ3 α β * θ3 * Jc θ3) volume (-(hbar / 2)) (hbar / 2))
    (δε δκ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∫ θ3 in -(hbar / 2)..(hbar / 2),
      Matrix.frobInner (Stilde θ3) (koiterInPlaneStrain δε δκ θ3) * Jc θ3) =
      Matrix.frobInner (membraneResultant hbar Stilde Jc) δε +
        Matrix.frobInner (bendingResultant hbar Stilde Jc) δκ := by
  let a := -(hbar / 2)
  let b := hbar / 2
  let f : Fin 2 → Fin 2 → ℝ → ℝ := fun α β θ3 ↦
    (Stilde θ3 α β * Jc θ3) * δε α β + (Stilde θ3 α β * θ3 * Jc θ3) * δκ α β
  have hf : ∀ α β : Fin 2, IntervalIntegrable (f α β) volume a b := fun α β ↦
    ((hN α β).mul_const (δε α β)).add ((hM α β).mul_const (δκ α β))
  have hint : ∀ α β : Fin 2, (∫ θ3 in a..b, f α β θ3) =
      membraneResultant hbar Stilde Jc α β * δε α β +
        bendingResultant hbar Stilde Jc α β * δκ α β := fun α β ↦ by
    dsimp [f]
    rw [intervalIntegral.integral_add ((hN α β).mul_const _) ((hM α β).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      membraneResultant_apply, bendingResultant_apply]
  have hpoint : (fun θ3 ↦ Matrix.frobInner (Stilde θ3) (koiterInPlaneStrain δε δκ θ3) * Jc θ3) =
      fun θ3 ↦ (f 0 0 θ3 + f 0 1 θ3) + (f 1 0 θ3 + f 1 1 θ3) := by
    ext θ3; simp only [Matrix.frobInner_fin_two, koiterInPlaneStrain_apply, f]; ring
  change (∫ θ3 in a..b, Matrix.frobInner (Stilde θ3) (koiterInPlaneStrain δε δκ θ3) * Jc θ3) = _
  rw [hpoint, intervalIntegral.integral_add ((hf 0 0).add (hf 0 1)) ((hf 1 0).add (hf 1 1)),
    intervalIntegral.integral_add (hf 0 0) (hf 0 1),
    intervalIntegral.integral_add (hf 1 0) (hf 1 1),
    hint 0 0, hint 0 1, hint 1 0, hint 1 1]
  simp only [Matrix.frobInner_fin_two]; ring

end

end Papers.arxiv_2606_30674

end
