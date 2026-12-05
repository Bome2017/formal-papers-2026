module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.Lagrangian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Motions, Separated Flows, and Equivalence with Affine Radial Flows

Formalization of Sections 5 and 6 (`\label{septd_aff}`, Subsection
`\label{septd_vs_aff}`) of Helge Kristian Jenssen, *Cumulative Euler flows* (`arXiv:2604.22073v1`).

We specialize the multi-dimensional Lagrangian equation of motion to radial motions
$\mathbf{X}(t, \mathbf{y}) = R(t, \|\mathbf{y}\|)\,\boldsymbol{\omega}(\mathbf{y})$, computing
the rank-one Jacobian matrix, its determinant $J(t, s) = (R/s)^{n-1} R_s$, and its inverse
transpose via the matrix determinant lemma and Sherman–Morrison formula from
`PaperLib.LinearAlgebra.Matrix.Woodbury`. We establish the equivalence between the
multi-dimensional Lagrangian EOM and the scalar radial EOM, verify that
smooth radial EOM solutions generate radial Euler flows, prove Remark 6.1, prove forward
separation of variables, and prove
Proposition 6.1 uniformly for both $\lambda \ne 0$ and $\lambda = 0$.

## Main declarations

- `radialMotion`, `radialJacobian`, `IsRadialEOM`: radial Lagrangian motion,
  radial Jacobian determinant, and radial EOM.
- `jacobianMatrix_radialMotion`, `jacobianDet_radialMotion`,
  `jacobianMatrix_radialMotion_inv_transpose`: rank-one Jacobian, determinant, and inverse
  transpose via Sherman–Morrison.
- `isLagrangianEOM_radialMotion_iff`, `radialEOM_generates_isRadialEulerFlow`: equivalence with
  the multi-D Lagrangian EOM and generation of radial Euler flows.
- `separated_velocity_eq`, `mcvittie_linear_velocity_separated`: linear Eulerian velocity and
  Remark 6.1.
- `sepHatPressure`, `sepTildePressure`, `sepRefDensity`, `radialJacobian_separated`,
  `separated_radialEOM_separates`, `separated_isRadialEOM_of_ode`: separated radial ansatz and
  forward/converse separation of variables.
- `proposition_septd_vs_affine`, `proposition_septd_vs_affine_ne_zero`,
  `proposition_septd_vs_affine_zero`: Proposition 6.1 — unified
  realization of any separated radial EOM solution by an affine radial EOM solution producing
  the identical Eulerian fields, together with pointwise $\lambda \ne 0$ and $\lambda = 0$
  field-matching corollaries.
- `erratum_separated_inverse_literal_counterexample`, `separated_inverse_repaired`: counterexample
  (on a non-quiescent $\lambda = 2$ separated solution of `IsRadialEOM`) and repair for the
  inverted quotient $f^{-1}(\alpha(t)/r)$ in line 827.

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Sections 5–6 (lines 623–908):
- `\label{rad_motn}`, `\label{eom_rad}`: `radialMotion`, `radialJacobian`,
  `jacobianMatrix_radialMotion`, `jacobianDet_radialMotion`,
  `jacobianMatrix_radialMotion_inv_transpose`, `IsRadialEOM`, `isLagrangianEOM_radialMotion_iff`,
  `radialEOM_generates_isRadialEulerFlow`.
- `\label{sep_rad}`, `\label{rad_aff}`: `separated_velocity_eq`.
- Remark `\label{mcvittie_approach}`: `mcvittie_linear_velocity_separated`.
- `\label{septd}`, `\label{constrctd_rho}`–`\label{constrctd_p_4}`, Proposition
  `\label{septd_vs_affine}`:
  `sepHatPressure`, `sepTildePressure`, `sepRefDensity`, `radialJacobian_separated`,
  `separated_radialEOM_separates`, `separated_isRadialEOM_of_ode`, `proposition_septd_vs_affine`,
  `proposition_septd_vs_affine_ne_zero`, `proposition_septd_vs_affine_zero`.

## Formalization Notes

- Line 827 (Subsection `\label{septd_vs_aff}`): the inverse position-to-label map of
  $R(t, s) = \alpha(t) f(s)$ is written $S(t, r) = f^{-1}(\alpha(t)/r)$ instead of
  $S(t, r) = f^{-1}(r/\alpha(t))$ (lines 839 and 846 subsequently use $r/\alpha(t)$). Witnessed on
  a genuine non-quiescent $\lambda = 2$ solution of `IsRadialEOM` by
  `erratum_separated_inverse_literal_counterexample` and repaired in `separated_inverse_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology MeasureTheory
open scoped Matrix

/-! ### Radial motions: Jacobian, determinant, inverse, and radial EOM (Section 5) -/

section RadialEOM

/-- Radial motion $\mathbf{X}(t, \mathbf{y}) = R(t, \|\mathbf{y}\|) \boldsymbol{\omega}(\mathbf{y})$
on `EuclideanSpace ℝ (Fin n)`. -/
def radialMotion {n : ℕ} (R : ℝ → ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  radialVectorField (R t) y

theorem radialMotion_def {n : ℕ} (R : ℝ → ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    radialMotion R t y = radialVectorField (R t) y := by rfl

/-- Radial Jacobian determinant $J(t, s) = (R(t, s) / s)^{n - 1} R_s(t, s)$. -/
def radialJacobian (n : ℕ) (R : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  (R t s / s) ^ (n - 1) * deriv (R t) s

theorem radialJacobian_def (n : ℕ) (R : ℝ → ℝ → ℝ) (t s : ℝ) :
    radialJacobian n R t s = (R t s / s) ^ (n - 1) * deriv (R t) s := by rfl

/-- Radial Lagrangian equation of motion:
$\ddot{R} = -\frac{1}{\bar{\rho}(s)} \left(\frac{R}{s}\right)^{n-1}
\frac{\partial}{\partial s}\left(\frac{s^{(n-1)\gamma}\bar{p}(s)}{(R_s R^{n-1})^\gamma}\right)$.
-/
def IsRadialEOM (n : ℕ) (γ : ℝ) (ρBar pBar : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t s : ℝ) : Prop :=
  deriv (fun τ ↦ deriv (fun σ ↦ R σ s) τ) t =
    -(ρBar s)⁻¹ * (R t s / s) ^ (n - 1) *
      deriv (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ) s

@[simp]
theorem isRadialEOM_iff (n : ℕ) (γ : ℝ) (ρBar pBar : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t s : ℝ) :
    IsRadialEOM n γ ρBar pBar R t s ↔
      deriv (fun τ ↦ deriv (fun σ ↦ R σ s) τ) t =
        -(ρBar s)⁻¹ * (R t s / s) ^ (n - 1) *
          deriv (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
            (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ) s :=
  Iff.rfl

private theorem deriv_div_id {f : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) (hf : DifferentiableAt ℝ f s) :
    deriv (fun σ ↦ f σ / σ) s = (deriv f s * s - f s) / s ^ 2 := by
  have h : HasDerivAt (fun σ ↦ f σ / σ) ((deriv f s * s - f s * 1) / s ^ 2) s :=
    hf.hasDerivAt.div (hasDerivAt_id s) hs
  simpa using h.deriv

/-- Rank-one representation of the spatial Jacobian matrix of a radial motion at $\mathbf{y} \ne 0$:
$D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y}) =
\frac{R}{s}\left(I + \frac{1}{R}\left(\frac{R}{s}\right)_s \mathbf{y}\mathbf{y}^T\right)$. -/
theorem jacobianMatrix_radialMotion {n : ℕ} {R : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (hR_ne : R t ‖y‖ ≠ 0)
    (hRs : DifferentiableAt ℝ (R t) ‖y‖) :
    jacobianMatrix (radialMotion R t) y =
      (R t ‖y‖ / ‖y‖) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
          (deriv (fun σ ↦ R t σ / σ) ‖y‖ / R t ‖y‖) • Matrix.vecMulVec y.ofLp y.ofLp) := by
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hq := deriv_div_id hs hRs
  have hrm : radialMotion (n := n) R t = radialVectorField (R t) :=
    funext fun z ↦ radialMotion_def R t z
  ext i j
  rw [jacobianMatrix_apply, hrm, radialVectorField_partial_entry hy hRs.hasDerivAt]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, radialUnitDir_def, PiLp.smul_apply, hq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    field_simp [hs, hR_ne]
    ring
  · simp only [hij, ↓reduceIte]
    field_simp [hs, hR_ne]
    ring

/-- Radial Jacobian determinant formula: for $n \ge 1$ and $\mathbf{y} \ne 0$,
$J(t, \mathbf{y}) = \det D_{\mathbf{y}} \mathbf{X}(t, \mathbf{y}) =
(R(t, s)/s)^{n-1} R_s(t, s)$ with $s = \|\mathbf{y}\|$. -/
theorem jacobianDet_radialMotion {n : ℕ} (hn : 1 ≤ n) {R : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (hR_ne : R t ‖y‖ ≠ 0)
    (hRs : DifferentiableAt ℝ (R t) ‖y‖) :
    jacobianDet (radialMotion R) t y = radialJacobian n R t ‖y‖ := by
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hq := deriv_div_id hs hRs
  have hdot : dotProduct y.ofLp y.ofLp = ‖y‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq y
    rw [PiLp.inner_apply] at h
    simpa [dotProduct, sq] using h
  have hone_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (one_mul (1 : Matrix (Fin n) (Fin n) ℝ))
  rw [jacobianDet_def, jacobianMatrix_radialMotion hy hR_ne hRs, Matrix.det_smul,
    Fintype.card_fin]
  set c := deriv (fun σ ↦ R t σ / σ) ‖y‖ / R t ‖y‖
  have hsmul_vec : c • Matrix.vecMulVec y.ofLp y.ofLp = Matrix.vecMulVec (c • y.ofLp) y.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul_vec, Matrix.det_add_vecMulVec (A := (1 : Matrix (Fin n) (Fin n) ℝ))
    (u := c • y.ofLp) (v := y.ofLp) (by simp)]
  simp only [Matrix.det_one, hone_inv, Matrix.one_mulVec, one_mul]
  rw [dotProduct_smul, smul_eq_mul, hdot]
  have hfactor : 1 + c * ‖y‖ ^ 2 = ‖y‖ * deriv (R t) ‖y‖ / R t ‖y‖ := by
    simp only [c, hq]
    field_simp [hs, hR_ne]
    ring
  rw [hfactor, radialJacobian_def]
  have hpow : (R t ‖y‖ / ‖y‖) ^ n = (R t ‖y‖ / ‖y‖) ^ (n - 1) * (R t ‖y‖ / ‖y‖) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp [hs, hR_ne]

/-- Inverse transpose of the Jacobian matrix of a radial motion at $\mathbf{y} \ne 0$:
$(D_{\mathbf{y}} \mathbf{X})^{-T} =
\frac{s}{R}\left(I - \frac{1}{s R_s}\left(\frac{R}{s}\right)_s \mathbf{y}\mathbf{y}^T\right)$. -/
theorem jacobianMatrix_radialMotion_inv_transpose {n : ℕ} {R : ℝ → ℝ → ℝ} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (hR_ne : R t ‖y‖ ≠ 0)
    (hRs_ne : deriv (R t) ‖y‖ ≠ 0) (hRs : DifferentiableAt ℝ (R t) ‖y‖) :
    ((jacobianMatrix (radialMotion R t) y)⁻¹)ᵀ =
      (‖y‖ / R t ‖y‖) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) -
          (deriv (fun σ ↦ R t σ / σ) ‖y‖ / (‖y‖ * deriv (R t) ‖y‖)) •
            Matrix.vecMulVec y.ofLp y.ofLp) := by
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hq := deriv_div_id hs hRs
  have hdot : dotProduct y.ofLp y.ofLp = ‖y‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq y
    rw [PiLp.inner_apply] at h
    simpa [dotProduct, sq] using h
  have hone_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (one_mul (1 : Matrix (Fin n) (Fin n) ℝ))
  set c := deriv (fun σ ↦ R t σ / σ) ‖y‖ / R t ‖y‖
  set A : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) +
    c • Matrix.vecMulVec y.ofLp y.ofLp
  set B : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) -
    (deriv (fun σ ↦ R t σ / σ) ‖y‖ / (‖y‖ * deriv (R t) ‖y‖)) •
      Matrix.vecMulVec y.ofLp y.ofLp
  have hM : jacobianMatrix (radialMotion R t) y = (R t ‖y‖ / ‖y‖) • A :=
    jacobianMatrix_radialMotion hy hR_ne hRs
  have hB_symm : Bᵀ = B := by
    ext i j
    simp only [B, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]
  have hcap : 1 + c * (y.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ y.ofLp)) =
      ‖y‖ * deriv (R t) ‖y‖ / R t ‖y‖ := by
    simp only [hone_inv, Matrix.one_mulVec, hdot, c, hq]
    field_simp [hs, hR_ne]; ring
  have hcap_ne : 1 + c * (y.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ y.ofLp)) ≠ 0 := by
    rw [hcap]
    exact div_ne_zero (mul_ne_zero hs hRs_ne) hR_ne
  have hAinv : A⁻¹ = B := by
    have hinv := Matrix.sherman_morrison_inv_add_smul_vecMulVec
      (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) c hcap_ne
    change A⁻¹ = _ at hinv
    rw [hinv, hcap]
    simp only [hone_inv, Matrix.one_mulVec, Matrix.vecMul_one]
    congr 2
    simp only [c]
    field_simp [hs, hR_ne, hRs_ne]
  have hdetA : IsUnit A.det := by
    have hunit : IsUnit A :=
      (Matrix.sherman_morrison_isUnit_add_smul_iff (A := (1 : Matrix (Fin n) (Fin n) ℝ))
        (by simp) c y.ofLp y.ofLp).mpr hcap_ne
    exact (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hAB : B * A = 1 := by
    rw [← hAinv, Matrix.nonsing_inv_mul _ hdetA]
  have hmul : ((‖y‖ / R t ‖y‖) • B) * jacobianMatrix (radialMotion R t) y = 1 := by
    rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAB]
    have h1 : ‖y‖ / R t ‖y‖ * (R t ‖y‖ / ‖y‖) = 1 := by field_simp [hs, hR_ne]
    rw [h1, one_smul]
  have hinv_eq : (jacobianMatrix (radialMotion R t) y)⁻¹ = (‖y‖ / R t ‖y‖) • B :=
    Matrix.inv_eq_left_inv hmul
  rw [hinv_eq, Matrix.transpose_smul, hB_symm]

/-- Action of $(D_{\mathbf{y}} \mathbf{X})^{-T}$ on the radial unit vector
$\boldsymbol{\omega}(\mathbf{y})$ equals $R_s(t, \|\mathbf{y}\|)^{-1}
\boldsymbol{\omega}(\mathbf{y})$. -/
theorem jacobianMatrix_radialMotion_inv_transpose_mulVec_radialUnitDir {n : ℕ}
    {R : ℝ → ℝ → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hR_ne : R t ‖y‖ ≠ 0) (hRs_ne : deriv (R t) ‖y‖ ≠ 0) (hRs : DifferentiableAt ℝ (R t) ‖y‖) :
    ((jacobianMatrix (radialMotion R t) y)⁻¹)ᵀ *ᵥ (radialUnitDir y).ofLp =
      (deriv (R t) ‖y‖)⁻¹ • (radialUnitDir y).ofLp := by
  have hs : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hq := deriv_div_id hs hRs
  have hdot : dotProduct y.ofLp (radialUnitDir y).ofLp = ‖y‖ := by
    have h := real_inner_self_eq_norm_sq y
    rw [PiLp.inner_apply] at h
    have hsum : ∑ i : Fin n, y.ofLp i * y.ofLp i = ‖y‖ ^ 2 := by
      simpa [sq] using h
    calc dotProduct y.ofLp (radialUnitDir y).ofLp
        = ∑ i : Fin n, y.ofLp i * (‖y‖⁻¹ * y.ofLp i) := by
          simp [dotProduct, radialUnitDir_def, PiLp.smul_apply]
      _ = ‖y‖⁻¹ * ∑ i : Fin n, y.ofLp i * y.ofLp i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ‖y‖⁻¹ * ‖y‖ ^ 2 := by rw [hsum]
      _ = ‖y‖ := by field_simp [hs]
  have hvmv : Matrix.vecMulVec y.ofLp y.ofLp *ᵥ (radialUnitDir y).ofLp = ‖y‖ • y.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin n, y.ofLp i * y.ofLp j * (radialUnitDir y).ofLp j
        = y.ofLp i * ∑ j : Fin n, y.ofLp j * (radialUnitDir y).ofLp j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = y.ofLp i * dotProduct y.ofLp (radialUnitDir y).ofLp := rfl
      _ = ‖y‖ * y.ofLp i := by rw [hdot]; ring
  rw [jacobianMatrix_radialMotion_inv_transpose hy hR_ne hRs_ne hRs, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvmv]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hq, radialUnitDir_def, PiLp.smul_apply]
  field_simp [hs, hR_ne, hRs_ne]
  ring

/-- Equivalence between the multi-dimensional Lagrangian EOM for a
radial motion and the scalar radial EOM at $\mathbf{y} \ne 0$. -/
theorem isLagrangianEOM_radialMotion_iff {n : ℕ} (hn : 1 ≤ n) {γ t : ℝ}
    {ρBar pBar : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hR_ev : ∀ᶠ σ in 𝓝 ‖y‖, 0 < R t σ ∧ 0 < deriv (R t) σ ∧ DifferentiableAt ℝ (R t) σ)
    (hRt_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (fun σ ↦ R σ ‖y‖) τ)
    (hquot_diff : DifferentiableAt ℝ
      (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ) ‖y‖) :
    IsLagrangianEOM γ (radialScalarField ρBar) (radialScalarField pBar) (radialMotion R) t y ↔
      IsRadialEOM n γ ρBar pBar R t ‖y‖ := by
  have hs_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs : ‖y‖ ≠ 0 := hs_pos.ne'
  have hR_pos : 0 < R t ‖y‖ := hR_ev.self_of_nhds.1
  have hRs_pos : 0 < deriv (R t) ‖y‖ := hR_ev.self_of_nhds.2.1
  have hR_ne : R t ‖y‖ ≠ 0 := hR_pos.ne'
  have hRs_ne : deriv (R t) ‖y‖ ≠ 0 := hRs_pos.ne'
  have hRs : DifferentiableAt ℝ (R t) ‖y‖ := hR_ev.self_of_nhds.2.2
  have hω_ne : radialUnitDir y ≠ 0 := by
    intro h0
    have h1 := norm_radialUnitDir hy
    rw [h0, norm_zero] at h1
    norm_num at h1
  -- Time second derivative of `radialMotion R τ y`.
  have hvel_ev : (fun τ ↦ deriv (fun σ ↦ radialMotion R σ y) τ) =ᶠ[𝓝 t]
      (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ • radialUnitDir y) := by
    filter_upwards [hRt_ev] with τ hτ
    have h : HasDerivAt (fun σ ↦ radialMotion R σ y)
        (deriv (fun σ ↦ R σ ‖y‖) τ • radialUnitDir y) τ := by
      simpa [radialMotion_def, radialVectorField_def] using
        hτ.hasDerivAt.smul_const (radialUnitDir y)
    exact h.deriv
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ radialMotion R σ y) τ) t =
      deriv (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ) t • radialUnitDir y := by
    rw [Filter.EventuallyEq.deriv_eq hvel_ev]
    by_cases hdiff : DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ) t
    · exact (hdiff.hasDerivAt.smul_const (radialUnitDir y)).deriv
    · have hndiff :
          ¬ DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ • radialUnitDir y) t := by
        intro h
        have hcomp := (innerSL ℝ (radialUnitDir y)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
        have hfun : (fun τ ↦ inner ℝ (radialUnitDir y)
            (deriv (fun σ ↦ R σ ‖y‖) τ • radialUnitDir y)) =
            (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ) := by
          ext τ; simp [real_inner_smul_right, norm_radialUnitDir hy]
        have h' : DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ) t := by
          have hd := hcomp.differentiableAt
          change DifferentiableAt ℝ (fun τ ↦ inner ℝ (radialUnitDir y)
            (deriv (fun σ ↦ R σ ‖y‖) τ • radialUnitDir y)) t at hd
          rwa [hfun] at hd
        exact hdiff h'
      rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff,
        zero_smul]
  -- Identify `z ↦ pBar ‖z‖ / (jacobianDet (radialMotion R) t z)^γ` near `y` as a radial scalar.
  let q : ℝ → ℝ := fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
    (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ
  have hq_ev : (fun z ↦ radialScalarField pBar z / (jacobianDet (radialMotion R) t z) ^ γ) =ᶠ[𝓝 y]
      radialScalarField q := by
    have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y :=
      continuous_norm.continuousAt
    have hne_ev : ∀ᶠ z in 𝓝 y, z ≠ 0 := isOpen_ne.mem_nhds hy
    filter_upwards [hne_ev, hcont.preimage_mem_nhds hR_ev] with z hz ⟨hRz_pos, hRsz_pos, hRz_diff⟩
    rw [radialScalarField_def, radialScalarField_def,
      jacobianDet_radialMotion hn hz hRz_pos.ne' hRz_diff, radialJacobian_def]
    simp only [q]
    have hsz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hdiv_pow : (R t ‖z‖ / ‖z‖) ^ (n - 1) = (R t ‖z‖) ^ (n - 1) / ‖z‖ ^ (n - 1) :=
      div_pow _ _ _
    have hsn_pos : 0 < ‖z‖ ^ (n - 1) := pow_pos hsz_pos (n - 1)
    have hnum_nonneg : 0 ≤ deriv (R t) ‖z‖ * (R t ‖z‖) ^ (n - 1) :=
      mul_nonneg hRsz_pos.le (pow_nonneg hRz_pos.le _)
    -- Rewrite `((R / s)^{n-1} * R_s)^γ = (R_s * R^{n-1})^γ / s^{(n-1)γ}`.
    have hrpow_div : ((R t ‖z‖ / ‖z‖) ^ (n - 1) * deriv (R t) ‖z‖) ^ γ =
        (deriv (R t) ‖z‖ * (R t ‖z‖) ^ (n - 1)) ^ γ / ‖z‖ ^ (((n - 1 : ℕ) : ℝ) * γ) := by
      have hrew : (R t ‖z‖ / ‖z‖) ^ (n - 1) * deriv (R t) ‖z‖ =
          (deriv (R t) ‖z‖ * (R t ‖z‖) ^ (n - 1)) * (‖z‖ ^ (n - 1))⁻¹ := by
        rw [hdiv_pow]; ring
      rw [hrew, Real.mul_rpow hnum_nonneg (inv_nonneg.mpr hsn_pos.le),
        Real.inv_rpow hsn_pos.le, ← Real.rpow_natCast ‖z‖ (n - 1), ← Real.rpow_mul hsz_pos.le,
        div_eq_mul_inv]
    rw [hrpow_div, div_div_eq_mul_div, mul_comm (pBar ‖z‖)]
  have hgrad_q : gradient (fun z ↦ radialScalarField pBar z /
      (jacobianDet (radialMotion R) t z) ^ γ) y = deriv q ‖y‖ • radialUnitDir y := by
    have h1 : gradient (fun z ↦ radialScalarField pBar z /
        (jacobianDet (radialMotion R) t z) ^ γ) y = gradient (radialScalarField q) y :=
      Filter.EventuallyEq.gradient hq_ev |>.self_of_nhds
    rw [h1, gradient_radialScalarField hy hquot_diff]
  rw [isLagrangianEOM_iff, isRadialEOM_iff, hacc,
    jacobianDet_radialMotion hn hy hR_ne hRs, radialJacobian_def, radialScalarField_def,
    hgrad_q]
  have hrhs : WithLp.toLp 2 (-((R t ‖y‖ / ‖y‖) ^ (n - 1) * deriv (R t) ‖y‖ / ρBar ‖y‖) •
      (((jacobianMatrix (radialMotion R t) y)⁻¹)ᵀ *ᵥ (deriv q ‖y‖ • radialUnitDir y).ofLp)) =
      (-(ρBar ‖y‖)⁻¹ * (R t ‖y‖ / ‖y‖) ^ (n - 1) * deriv q ‖y‖) • radialUnitDir y := by
    have hmv : ((jacobianMatrix (radialMotion R t) y)⁻¹)ᵀ *ᵥ (deriv q ‖y‖ • radialUnitDir y).ofLp =
        (deriv q ‖y‖ * (deriv (R t) ‖y‖)⁻¹) • (radialUnitDir y).ofLp := by
      change ((jacobianMatrix (radialMotion R t) y)⁻¹)ᵀ *ᵥ
        (deriv q ‖y‖ • (radialUnitDir y).ofLp) = _
      rw [Matrix.mulVec_smul,
        jacobianMatrix_radialMotion_inv_transpose_mulVec_radialUnitDir hy hR_ne hRs_ne hRs,
        smul_smul]
    rw [hmv, smul_smul]
    ext i
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hRs_ne]
  rw [hrhs]
  constructor
  · intro h
    have hsub : (deriv (fun τ ↦ deriv (fun σ ↦ R σ ‖y‖) τ) t -
        (-(ρBar ‖y‖)⁻¹ * (R t ‖y‖ / ‖y‖) ^ (n - 1) * deriv q ‖y‖)) • radialUnitDir y = 0 := by
      rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hω_ne)
  · intro h
    rw [h]

/-- Any smooth radial motion $R(t, s)$ solving the radial EOM with spatial
inverse $S(t, r)$ generates a radial Euler flow (`IsRadialEulerFlow`) via `\label{u1}`, and
`\label{p_formula}` (Section 5, lines 689–690). -/
theorem radialEOM_generates_isRadialEulerFlow {n : ℕ} (hn : 1 ≤ n) {γ t r : ℝ}
    {ρBar pBar : ℝ → ℝ} {R S : ℝ → ℝ → ℝ}
    (hs_pos : 0 < S t r) (hr_pos : 0 < r)
    (hρ_pos : 0 < ρBar (S t r))
    (hRs_pos : 0 < deriv (R t) (S t r))
    (hR_inv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r), R p.1 (S p.1 p.2) = p.2)
    (hR_c2 : ContDiffAt ℝ 2 (Function.uncurry R) (t, S t r))
    (hS_diff : DifferentiableAt ℝ (Function.uncurry S) (t, r))
    (hρBar_diff : DifferentiableAt ℝ ρBar (S t r))
    (hpBar_diff : DifferentiableAt ℝ pBar (S t r))
    (hEOM : IsRadialEOM n γ ρBar pBar R t (S t r)) :
    let u : ℝ → ℝ → ℝ := fun τ ξ ↦ deriv (fun σ ↦ R σ (S τ ξ)) τ
    let ρ : ℝ → ℝ → ℝ := fun τ ξ ↦ ρBar (S τ ξ) / radialJacobian n R τ (S τ ξ)
    let p : ℝ → ℝ → ℝ := fun τ ξ ↦ pBar (S τ ξ) / (radialJacobian n R τ (S τ ξ)) ^ γ
    IsRadialEulerFlow n γ ρ u p t r := by
  intro u ρ p
  set s := S t r
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hR_at : R t s = r := hR_inv.self_of_nhds
  have hRs_ne : deriv (R t) s ≠ 0 := hRs_pos.ne'
  have hJ_pos : 0 < radialJacobian n R t s := by
    rw [radialJacobian_def, hR_at]; positivity
  have hJ_ne : radialJacobian n R t s ≠ 0 := hJ_pos.ne'
  -- Set up partial derivatives of `R` at `(t, s)` and `S` at `(t, r)`.
  have hR_c1 : ContDiffAt ℝ 1 (Function.uncurry R) (t, s) := hR_c2.of_le (by norm_num)
  have hR_diff : DifferentiableAt ℝ (Function.uncurry R) (t, s) :=
    hR_c2.differentiableAt (by norm_num)
  have hR_diff_ev : ∀ᶠ q in 𝓝 (t, s), DifferentiableAt ℝ (Function.uncurry R) q :=
    (hR_c1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hR_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry R)) (t, s) :=
    (hR_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry R) (t, s) := hR_c2.isSymmSndFDerivAt (by simp)
  have hSt_diff : DifferentiableAt ℝ (fun τ ↦ S τ r) t :=
    show DifferentiableAt ℝ (Function.uncurry S ∘ fun τ ↦ (τ, r)) t from
      hS_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const r))
  have hSr_diff : DifferentiableAt ℝ (S t) r :=
    show DifferentiableAt ℝ (Function.uncurry S ∘ fun ξ ↦ (t, ξ)) r from
      hS_diff.comp r ((differentiableAt_const t).prodMk differentiableAt_id)
  have hRt_diff : DifferentiableAt ℝ (fun τ ↦ R τ s) t :=
    show DifferentiableAt ℝ (Function.uncurry R ∘ fun τ ↦ (τ, s)) t from
      hR_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const s))
  have hRs_diff : DifferentiableAt ℝ (R t) s :=
    show DifferentiableAt ℝ (Function.uncurry R ∘ fun σ ↦ (t, σ)) s from
      hR_diff.comp s ((differentiableAt_const t).prodMk differentiableAt_id)
  -- Differentiate `R τ (S τ r) = r` w.r.t. `τ` at `t`: `R_t + R_s * S_t = 0`.
  have hR_inv_t : (fun τ ↦ R τ (S τ r)) =ᶠ[𝓝 t] (fun _ ↦ r) := by
    have hcont : ContinuousAt (fun τ ↦ (τ, r)) t := continuousAt_id.prodMk continuousAt_const
    exact hcont.preimage_mem_nhds hR_inv
  have hdt_R : deriv (fun τ ↦ R τ s) t = fderiv ℝ (Function.uncurry R) (t, s) (1, 0) :=
    show deriv (Function.uncurry R ∘ fun τ ↦ (τ, s)) t = _ from
      (hR_diff.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t s))).deriv
  have hds_R : deriv (R t) s = fderiv ℝ (Function.uncurry R) (t, s) (0, 1) :=
    show deriv (Function.uncurry R ∘ fun σ ↦ (t, σ)) s = _ from
      (hR_diff.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id' s))).deriv
  have hchain_t : deriv (fun τ ↦ R τ s) t + deriv (R t) s * deriv (fun τ ↦ S τ r) t = 0 := by
    have hpair : HasDerivAt (fun τ ↦ (τ, S τ r)) (1, deriv (fun τ ↦ S τ r) t) t :=
      HasDerivAt.prodMk (hasDerivAt_id' t) hSt_diff.hasDerivAt
    have hcomp := hR_diff.hasFDerivAt.comp_hasDerivAt t hpair
    have h0 : HasDerivAt (fun τ ↦ R τ (S τ r)) 0 t :=
      (hasDerivAt_const t r).congr_of_eventuallyEq hR_inv_t
    have heq := hcomp.unique h0
    have hlin : fderiv ℝ (Function.uncurry R) (t, s) (1, deriv (fun τ ↦ S τ r) t) =
        deriv (fun τ ↦ R τ s) t + deriv (R t) s * deriv (fun τ ↦ S τ r) t := by
      have hsplit : (1, deriv (fun τ ↦ S τ r) t) =
          (1, 0) + deriv (fun τ ↦ S τ r) t • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, ← hdt_R, ← hds_R]
      ring
    rwa [hlin] at heq
  -- Differentiate `R t (S t ξ) = ξ` w.r.t. `ξ` at `r`: `R_s * S_r = 1`.
  have hR_inv_r : (fun ξ ↦ R t (S t ξ)) =ᶠ[𝓝 r] (fun ξ ↦ ξ) := by
    have hcont : ContinuousAt (fun ξ ↦ (t, ξ)) r := continuousAt_const.prodMk continuousAt_id
    exact hcont.preimage_mem_nhds hR_inv
  have hSr_val : deriv (S t) r = (deriv (R t) s)⁻¹ := by
    have hcomp := hRs_diff.hasDerivAt.comp r hSr_diff.hasDerivAt
    have h1 : HasDerivAt (fun ξ ↦ R t (S t ξ)) 1 r :=
      (hasDerivAt_id r).congr_of_eventuallyEq hR_inv_r
    have heq := hcomp.unique h1
    field_simp [hRs_ne]
    linarith
  have hSt_val : deriv (fun τ ↦ S τ r) t = -(u t r) * (deriv (R t) s)⁻¹ := by
    have hu_at : u t r = deriv (fun τ ↦ R τ s) t := rfl
    rw [hu_at]
    field_simp [hRs_ne]
    linarith
  -- Key convective-derivative identity for any scalar `g(τ, σ)` composed with `S`:
  -- `(g(τ, S(τ, r)))_t + u * (g(t, S(t, r)))_r = g_t(t, s)`.
  have hconv : ∀ (g : ℝ → ℝ → ℝ), DifferentiableAt ℝ (Function.uncurry g) (t, s) →
      deriv (fun τ ↦ g τ (S τ r)) t + u t r * deriv (fun ξ ↦ g t (S t ξ)) r =
        deriv (fun τ ↦ g τ s) t := by
    intro g hg
    have hgt : deriv (fun τ ↦ g τ s) t = fderiv ℝ (Function.uncurry g) (t, s) (1, 0) :=
      show deriv (Function.uncurry g ∘ fun τ ↦ (τ, s)) t = _ from
        (hg.hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t s))).deriv
    have hgs : deriv (g t) s = fderiv ℝ (Function.uncurry g) (t, s) (0, 1) :=
      show deriv (Function.uncurry g ∘ fun σ ↦ (t, σ)) s = _ from
        (hg.hasFDerivAt.comp_hasDerivAt s
          (HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id' s))).deriv
    have h1 : deriv (fun τ ↦ g τ (S τ r)) t =
        deriv (fun τ ↦ g τ s) t + deriv (g t) s * deriv (fun τ ↦ S τ r) t := by
      have hpair : HasDerivAt (fun τ ↦ (τ, S τ r)) (1, deriv (fun τ ↦ S τ r) t) t :=
        HasDerivAt.prodMk (hasDerivAt_id' t) hSt_diff.hasDerivAt
      have hc := hg.hasFDerivAt.comp_hasDerivAt t hpair
      change deriv (Function.uncurry g ∘ fun τ ↦ (τ, S τ r)) t = _
      rw [hc.deriv]
      have hsplit : (1, deriv (fun τ ↦ S τ r) t) =
          (1, 0) + deriv (fun τ ↦ S τ r) t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, ← hgt, ← hgs]; ring
    have h2 : deriv (fun ξ ↦ g t (S t ξ)) r = deriv (g t) s * deriv (S t) r := by
      have hgs_diff : DifferentiableAt ℝ (g t) s :=
        show DifferentiableAt ℝ (Function.uncurry g ∘ fun σ ↦ (t, σ)) s from
          hg.comp s ((differentiableAt_const t).prodMk differentiableAt_id)
      exact (hgs_diff.hasDerivAt.comp r hSr_diff.hasDerivAt).deriv
    rw [h1, h2, hSt_val, hSr_val]
    ring
  -- Express `R_t(τ, σ)` and `R_s(τ, σ)` via `fderiv ℝ (uncurry R)` near `(t, s)` so they are C^1.
  let Rt : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (fun τ' ↦ R τ' σ) τ
  let Rs : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (R τ) σ
  have hRt_ev : (Function.uncurry Rt) =ᶠ[𝓝 (t, s)]
      (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R) q (1, 0)) := by
    filter_upwards [hR_diff_ev] with q hq
    exact show deriv (Function.uncurry R ∘ fun τ' ↦ (τ', q.2)) q.1 = _ from
      (hq.hasFDerivAt.comp_hasDerivAt q.1
        (HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).deriv
  have hRs_ev : (Function.uncurry Rs) =ᶠ[𝓝 (t, s)]
      (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R) q (0, 1)) := by
    filter_upwards [hR_diff_ev] with q hq
    exact show deriv (Function.uncurry R ∘ fun σ ↦ (q.1, σ)) q.2 = _ from
      (hq.hasFDerivAt.comp_hasDerivAt q.2
        (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).deriv
  have hRt_c1 : DifferentiableAt ℝ (Function.uncurry Rt) (t, s) := by
    have h : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R) q (1, 0)) (t, s) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, s)
        hR_fderiv_diff.hasFDerivAt).differentiableAt
    exact h.congr_of_eventuallyEq hRt_ev
  have hRs_c1 : DifferentiableAt ℝ (Function.uncurry Rs) (t, s) := by
    have h : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R) q (0, 1)) (t, s) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, s)
        hR_fderiv_diff.hasFDerivAt).differentiableAt
    exact h.congr_of_eventuallyEq hRs_ev
  -- Equality of mixed partials: `deriv (fun τ ↦ Rs τ s) t = deriv (Rt t) s`.
  have hmixed : deriv (fun τ ↦ Rs τ s) t = deriv (Rt t) s := by
    have hL : HasDerivAt (fun τ ↦ Rs τ s)
        (fderiv ℝ (fderiv ℝ (Function.uncurry R)) (t, s) (1, 0) (0, 1)) t := by
      have hcont : ContinuousAt (fun τ ↦ (τ, s)) t := continuousAt_id.prodMk continuousAt_const
      have hev : (fun τ ↦ Rs τ s) =ᶠ[𝓝 t]
          (fun τ ↦ fderiv ℝ (Function.uncurry R) (τ, s) (0, 1)) :=
        hcont.preimage_mem_nhds hRs_ev
      have hpath : HasDerivAt (fun τ ↦ (τ, s)) (1, 0) t :=
        HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t s)
      have hc := hR_fderiv_diff.hasFDerivAt.comp_hasDerivAt t hpath
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
        hc).congr_of_eventuallyEq hev
    have hR' : HasDerivAt (Rt t)
        (fderiv ℝ (fderiv ℝ (Function.uncurry R)) (t, s) (0, 1) (1, 0)) s := by
      have hcont : ContinuousAt (fun σ ↦ (t, σ)) s := continuousAt_const.prodMk continuousAt_id
      have hev : Rt t =ᶠ[𝓝 s] (fun σ ↦ fderiv ℝ (Function.uncurry R) (t, σ) (1, 0)) :=
        hcont.preimage_mem_nhds hRt_ev
      have hpath : HasDerivAt (fun σ ↦ (t, σ)) (0, 1) s :=
        HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id' s)
      have hc := hR_fderiv_diff.hasFDerivAt.comp_hasDerivAt s hpath
      exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt s
        hc).congr_of_eventuallyEq hev
    rw [hL.deriv, hR'.deriv, hsymm.eq (1, 0) (0, 1)]
  -- Compute `u_r(t, r) = (Rt t)_s(s) / Rs(t, s)`.
  have hur : deriv (u t) r = deriv (Rt t) s / deriv (R t) s := by
    have hRt_s_diff : DifferentiableAt ℝ (Rt t) s :=
      show DifferentiableAt ℝ (Function.uncurry Rt ∘ fun σ ↦ (t, σ)) s from
        hRt_c1.comp s ((differentiableAt_const t).prodMk differentiableAt_id)
    have h := (hRt_s_diff.hasDerivAt.comp r hSr_diff.hasDerivAt).deriv
    change deriv (u t) r = _ at h
    rw [h, hSr_val, div_eq_mul_inv]
  -- Helper: quotient of two `DifferentiableAt ℝ _ (t, s)` functions on `ℝ × ℝ` is differentiable.
  have hdiv_pair : ∀ {f g : ℝ × ℝ → ℝ}, DifferentiableAt ℝ f (t, s) → DifferentiableAt ℝ g (t, s) →
      g (t, s) ≠ 0 → DifferentiableAt ℝ (fun q ↦ f q / g q) (t, s) := by
    intro f g hf hg hne
    have hinv : DifferentiableAt ℝ (fun q ↦ (g q)⁻¹) (t, s) :=
      ((hasDerivAt_inv hne).comp_hasFDerivAt (t, s) hg.hasFDerivAt).differentiableAt
    simpa [div_eq_mul_inv] using hf.fun_mul hinv
  -- Radial divergence: `u_r + (n - 1) u / r = J_t(t, s) / J(t, s)`.
  let Jf : ℝ → ℝ → ℝ := fun τ σ ↦ radialJacobian n R τ σ
  have hJf_diff : DifferentiableAt ℝ (Function.uncurry Jf) (t, s) := by
    have hdiv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Function.uncurry R q / q.2) (t, s) :=
      hdiv_pair hR_diff differentiableAt_snd hs_ne
    have hpow := hdiv.fun_pow (n - 1)
    exact hpow.fun_mul hRs_c1
  have hJt : deriv (fun τ ↦ Jf τ s) t =
      radialJacobian n R t s * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) := by
    have h1 : HasDerivAt (fun τ ↦ (R τ s / s) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (R t s / s) ^ (n - 2) * (deriv (fun τ ↦ R τ s) t / s)) t := by
      have hd := (hRt_diff.hasDerivAt.div_const s).fun_pow (n - 1)
      have hsub : n - 1 - 1 = n - 2 := rfl
      simpa [hsub] using hd
    have h2 : HasDerivAt (fun τ ↦ Rs τ s) (deriv (fun τ ↦ Rs τ s) t) t :=
      (show DifferentiableAt ℝ (Function.uncurry Rs ∘ fun τ ↦ (τ, s)) t from
        hRs_c1.comp t (differentiableAt_id.prodMk (differentiableAt_const s))).hasDerivAt
    have hprod := h1.mul h2
    have hJt_eq : deriv (fun τ ↦ Jf τ s) t =
        ((n - 1 : ℕ) : ℝ) * (R t s / s) ^ (n - 2) * (deriv (fun τ ↦ R τ s) t / s) * deriv (R t) s +
          (R t s / s) ^ (n - 1) * deriv (fun τ ↦ Rs τ s) t := hprod.deriv
    rw [hJt_eq, hmixed, hur, radialJacobian_def, hR_at]
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
    have hu_at : u t r = deriv (fun τ ↦ R τ s) t := rfl
    rw [hn_cast, hu_at]
    by_cases hn1 : n = 1
    · subst hn1; simp; field_simp [hRs_ne]
    · have hn2 : 2 ≤ n := by omega
      have hpow : (r / s) ^ (n - 1) = (r / s) ^ (n - 2) * (r / s) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [pow_succ]
      rw [hpow]
      field_simp [hs_ne, hr_ne, hRs_ne]
      ring
  -- Check the three radial Euler equations!
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Radial mass equation.
    let ρL : ℝ → ℝ → ℝ := fun τ σ ↦ ρBar σ / Jf τ σ
    have hρL_diff : DifferentiableAt ℝ (Function.uncurry ρL) (t, s) :=
      hdiv_pair (hρBar_diff.comp (t, s) differentiableAt_snd) hJf_diff hJ_ne
    have hconv_ρ := hconv ρL hρL_diff
    have hρL_t : deriv (fun τ ↦ ρL τ s) t =
        -(ρBar s / radialJacobian n R t s) * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) := by
      have hJf_t : HasDerivAt (fun τ ↦ Jf τ s)
          (radialJacobian n R t s * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) t := by
        rw [← hJt]
        exact (show DifferentiableAt ℝ (Function.uncurry Jf ∘ fun τ ↦ (τ, s)) t from
          hJf_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const s))).hasDerivAt
      have hdiv : HasDerivAt (fun τ ↦ ρL τ s)
          ((0 * Jf t s - ρBar s * (radialJacobian n R t s *
            (deriv (u t) r + ((n : ℝ) - 1) * u t r / r))) / (Jf t s) ^ 2) t :=
        (hasDerivAt_const t (ρBar s)).div hJf_t hJ_ne
      rw [hdiv.deriv]
      simp only [Jf]
      field_simp [hJ_ne]
      ring
    change deriv (fun τ ↦ ρL τ (S τ r)) t + u t r * deriv (fun ξ ↦ ρL t (S t ξ)) r +
      ρL t s * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0
    rw [hconv_ρ, hρL_t]
    simp only [ρL, Jf]
    ring
  · -- (2) Radial momentum equation.
    have hconv_u := hconv Rt hRt_c1
    -- `p_r(t, r) = (pL t)_s(s) / R_s(t, s)`.
    let pL : ℝ → ℝ → ℝ := fun τ σ ↦ pBar σ / (Jf τ σ) ^ γ
    have hpL_s_eq : pL t =ᶠ[𝓝 s] fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ := by
      have hR_pos_ev : ∀ᶠ σ in 𝓝 s, 0 < R t σ :=
        (show ContinuousAt (Function.uncurry R ∘ fun σ ↦ (t, σ)) s from
          hR_diff.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually
          (isOpen_Ioi.mem_nhds (by simpa [hR_at] using hr_pos))
      have hRs_pos_ev : ∀ᶠ σ in 𝓝 s, 0 < deriv (R t) σ :=
        (show ContinuousAt (Function.uncurry Rs ∘ fun σ ↦ (t, σ)) s from
          hRs_c1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually
          (isOpen_Ioi.mem_nhds hRs_pos)
      have hs_pos_ev : ∀ᶠ σ in 𝓝 s, 0 < σ := isOpen_Ioi.mem_nhds hs_pos
      filter_upwards [hR_pos_ev, hRs_pos_ev, hs_pos_ev] with σ hRσ hRsσ hσ
      simp only [pL, Jf, radialJacobian_def]
      have hsn_pos : 0 < σ ^ (n - 1) := pow_pos hσ (n - 1)
      have hnum_nonneg : 0 ≤ deriv (R t) σ * (R t σ) ^ (n - 1) :=
        mul_nonneg hRsσ.le (pow_nonneg hRσ.le _)
      have hrew : (R t σ / σ) ^ (n - 1) * deriv (R t) σ =
          (deriv (R t) σ * (R t σ) ^ (n - 1)) * (σ ^ (n - 1))⁻¹ := by
        rw [div_pow]; ring
      rw [hrew, Real.mul_rpow hnum_nonneg (inv_nonneg.mpr hsn_pos.le),
        Real.inv_rpow hsn_pos.le, ← Real.rpow_natCast σ (n - 1), ← Real.rpow_mul hσ.le,
        ← div_eq_mul_inv, div_div_eq_mul_div, mul_comm (pBar σ)]
    have hpL_s_diff : DifferentiableAt ℝ (pL t) s := by
      have hJf_s_diff : DifferentiableAt ℝ (Jf t) s :=
        show DifferentiableAt ℝ (Function.uncurry Jf ∘ fun σ ↦ (t, σ)) s from
          hJf_diff.comp s ((differentiableAt_const t).prodMk differentiableAt_id)
      exact hpBar_diff.div (hJf_s_diff.rpow_const (Or.inl hJ_ne))
        (Real.rpow_pos_of_pos hJ_pos γ).ne'
    have hpr : deriv (p t) r =
        deriv (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
          (deriv (R t) σ * (R t σ) ^ (n - 1)) ^ γ) s / deriv (R t) s := by
      have hc := (hpL_s_diff.hasDerivAt.comp r hSr_diff.hasDerivAt).deriv
      change deriv (p t) r = _ at hc
      rw [hc, Filter.EventuallyEq.deriv_eq hpL_s_eq, hSr_val, div_eq_mul_inv]
    rw [isRadialEOM_iff] at hEOM
    change deriv (fun τ ↦ Rt τ (S τ r)) t + u t r * deriv (fun ξ ↦ Rt t (S t ξ)) r +
      (ρBar s / radialJacobian n R t s)⁻¹ * deriv (p t) r = 0
    rw [hconv_u, hpr]
    change deriv (fun τ ↦ deriv (fun σ ↦ R σ s) τ) t + _ = 0
    rw [hEOM, radialJacobian_def, hR_at]
    field_simp [hρ_pos.ne', hRs_ne]
    ring
  · -- (3) Radial pressure equation.
    let pL : ℝ → ℝ → ℝ := fun τ σ ↦ pBar σ / (Jf τ σ) ^ γ
    have hpL_diff : DifferentiableAt ℝ (Function.uncurry pL) (t, s) :=
      hdiv_pair (hpBar_diff.comp (t, s) differentiableAt_snd)
        (hJf_diff.rpow_const (Or.inl hJ_ne)) (Real.rpow_pos_of_pos hJ_pos γ).ne'
    have hconv_p := hconv pL hpL_diff
    have hpL_t : deriv (fun τ ↦ pL τ s) t =
        -γ * (pBar s / (radialJacobian n R t s) ^ γ) *
          (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) := by
      have hJf_t : HasDerivAt (fun τ ↦ Jf τ s)
          (radialJacobian n R t s * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) t := by
        rw [← hJt]
        exact (show DifferentiableAt ℝ (Function.uncurry Jf ∘ fun τ ↦ (τ, s)) t from
          hJf_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const s))).hasDerivAt
      have hpow_t := hJf_t.rpow_const (p := γ) (Or.inl hJ_ne)
      have hdiv : HasDerivAt (fun τ ↦ pL τ s)
          ((0 * (Jf t s) ^ γ - pBar s * (radialJacobian n R t s *
            (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) * γ * (Jf t s) ^ (γ - 1))) /
            ((Jf t s) ^ γ) ^ 2) t :=
        (hasDerivAt_const t (pBar s)).div hpow_t (Real.rpow_pos_of_pos hJ_pos γ).ne'
      rw [hdiv.deriv]
      simp only [Jf]
      have hJpow_ne : (radialJacobian n R t s) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hJ_pos γ).ne'
      have hJpow_mul : radialJacobian n R t s * (radialJacobian n R t s) ^ (γ - 1) =
          (radialJacobian n R t s) ^ γ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (radialJacobian n R t s)]
        rw [← Real.rpow_add hJ_pos]
        congr 1; ring
      field_simp [hJpow_ne]
      calc _ = -(pBar s * (deriv (u t) r * r + ((n : ℝ) - 1) * u t r) * γ *
              (radialJacobian n R t s * (radialJacobian n R t s) ^ (γ - 1))) := by ring
        _ = -(pBar s * (deriv (u t) r * r + ((n : ℝ) - 1) * u t r) * γ *
              (radialJacobian n R t s) ^ γ) := by rw [hJpow_mul]
        _ = _ := by ring
    change deriv (fun τ ↦ pL τ (S τ r)) t + u t r * deriv (fun ξ ↦ pL t (S t ξ)) r +
      γ * pL t s * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0
    rw [hconv_p, hpL_t]
    simp only [pL, Jf]
    ring

end RadialEOM

/-! ### Separated and affine radial motions (Section 6) -/

section SeparatedVsAffine

/-- For a separated radial motion $R(t, s) = \alpha(t) f(s)$ with
$\alpha(t) \ne 0$, the particle velocity is linear in the Eulerian radius:
$\dot{R}(t, s) = \frac{\dot{\alpha}(t)}{\alpha(t)} R(t, s)$. -/
theorem separated_velocity_eq {α f : ℝ → ℝ} {t s : ℝ} (hα_ne : α t ≠ 0)
    (hα_diff : DifferentiableAt ℝ α t) :
    deriv (fun τ ↦ α τ * f s) t = deriv α t / α t * (α t * f s) := by
  have h := (hα_diff.hasDerivAt.mul_const (f s)).deriv
  rw [h]
  field_simp [hα_ne]

/-- Remark 6.1: any radial flow with Eulerian velocity linear in $r$,
$u(t, r) = \beta(t) r$, necessarily produces a separated particle motion
$R(t, s) = \exp(\int_0^t \beta(\tau)\,d\tau)\,R(0, s)$. -/
theorem mcvittie_linear_velocity_separated {β : ℝ → ℝ} {R : ℝ → ℝ → ℝ} (s : ℝ)
    (hβ : Continuous β)
    (hode : ∀ t, HasDerivAt (fun τ ↦ R τ s) (β t * R t s) t) :
    ∀ t, R t s = Real.exp (∫ τ in (0 : ℝ)..t, β τ) * R 0 s := by
  intro t
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(∫ σ in (0 : ℝ)..τ, β σ)) * R τ s
  have hg_deriv : ∀ τ, HasDerivAt g 0 τ := by
    intro τ
    have hint : HasDerivAt (fun x ↦ ∫ σ in (0 : ℝ)..x, β σ) (β τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hβ.intervalIntegrable 0 τ)
        (hβ.stronglyMeasurableAtFilter _ _) hβ.continuousAt
    have hexp : HasDerivAt (fun x ↦ Real.exp (-(∫ σ in (0 : ℝ)..x, β σ)))
        (Real.exp (-(∫ σ in (0 : ℝ)..τ, β σ)) * (-β τ)) τ :=
      hint.neg.exp
    have hprod := hexp.mul (hode τ)
    convert hprod using 1
    ring
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
    (fun τ ↦ (hg_deriv τ).deriv) t 0
  simp only [g, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hconst
  calc R t s
      = Real.exp (∫ τ in (0 : ℝ)..t, β τ) *
          (Real.exp (-(∫ τ in (0 : ℝ)..t, β τ)) * R t s) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ τ in (0 : ℝ)..t, β τ) * R 0 s := by rw [hconst]

/-- Radial Jacobian determinant for a separated motion $R(t, s) = \alpha(t) f(s)$:
$J(t, s) = \alpha(t)^n (f(s)/s)^{n-1} f'(s)$. -/
theorem radialJacobian_separated {n : ℕ} (hn : 1 ≤ n) {α f : ℝ → ℝ} {t s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    radialJacobian n (fun τ σ ↦ α τ * f σ) t s =
      (α t) ^ n * (f s / s) ^ (n - 1) * deriv f s := by
  rw [radialJacobian_def]
  have hds : deriv (fun σ ↦ α t * f σ) s = α t * deriv f s := (hf.hasDerivAt.const_mul (α t)).deriv
  rw [hds, mul_div_assoc, mul_pow]
  have hpow : (α t) ^ (n - 1) * α t = (α t) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  calc (α t) ^ (n - 1) * (f s / s) ^ (n - 1) * (α t * deriv f s)
      = ((α t) ^ (n - 1) * α t) * (f s / s) ^ (n - 1) * deriv f s := by ring
    _ = (α t) ^ n * (f s / s) ^ (n - 1) * deriv f s := by rw [hpow]

/-- Reduced pressure profile $\hat{p}(s) = \frac{s^{(n-1)\gamma} \bar{p}(s)}{(f(s)^{n-1}
f'(s))^\gamma}$. -/
def sepHatPressure (n : ℕ) (γ : ℝ) (pBar f : ℝ → ℝ) (s : ℝ) : ℝ :=
  s ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar s / ((f s) ^ (n - 1) * deriv f s) ^ γ

theorem sepHatPressure_def (n : ℕ) (γ : ℝ) (pBar f : ℝ → ℝ) (s : ℝ) :
    sepHatPressure n γ pBar f s =
      s ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar s / ((f s) ^ (n - 1) * deriv f s) ^ γ := by rfl

/-- Reparametrized pressure profile $\tilde{p}(\sigma) = \hat{p}(f^{-1}(\sigma))$. -/
def sepTildePressure (n : ℕ) (γ : ℝ) (pBar f fInv : ℝ → ℝ) (σ : ℝ) : ℝ :=
  sepHatPressure n γ pBar f (fInv σ)

theorem sepTildePressure_def (n : ℕ) (γ : ℝ) (pBar f fInv : ℝ → ℝ) (σ : ℝ) :
    sepTildePressure n γ pBar f fInv σ = sepHatPressure n γ pBar f (fInv σ) := by rfl

/-- Reference density profile $\bar{\rho}(s) = -\frac{1}{\lambda f(s)} (f(s)/s)^{n-1} \hat{p}'(s)$
determined by separation of variables for $\lambda \ne 0$. -/
def sepRefDensity (n : ℕ) (γ lam : ℝ) (pBar f : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(lam * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s

theorem sepRefDensity_def (n : ℕ) (γ lam : ℝ) (pBar f : ℝ → ℝ) (s : ℝ) :
    sepRefDensity n γ lam pBar f s =
      -(lam * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s := by rfl

/-- Pointwise equivalence between `IsRadialEOM` for a separated radial motion
$R(t, s) = \alpha(t) f(s)$ and the separated identity `\label{septd}`. -/
private lemma isRadialEOM_separated_iff {n : ℕ} (hn : 1 ≤ n) {γ t s : ℝ}
    {α f ρBar pBar : ℝ → ℝ} (hα_pos : 0 < α t) (hf_pos : 0 < f s)
    (hα_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ α τ)
    (hf_ev : ∀ᶠ σ in 𝓝 s, 0 < f σ ∧ 0 < deriv f σ ∧ DifferentiableAt ℝ f σ) :
    IsRadialEOM n γ ρBar pBar (fun τ σ ↦ α τ * f σ) t s ↔
      deriv (deriv α) t * (α t) ^ ((n : ℝ) * (γ - 1) + 1) =
        -(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s := by
  have hvel_ev : (fun τ ↦ deriv (fun σ ↦ α σ * f s) τ) =ᶠ[𝓝 t] (fun τ ↦ deriv α τ * f s) := by
    filter_upwards [hα_ev] with τ hτ
    exact (hτ.hasDerivAt.mul_const (f s)).deriv
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ α σ * f s) τ) t = deriv (deriv α) t * f s := by
    rw [Filter.EventuallyEq.deriv_eq hvel_ev]
    by_cases hd : DifferentiableAt ℝ (deriv α) t
    · exact (hd.hasDerivAt.mul_const (f s)).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun τ ↦ deriv α τ * f s) t := by
        intro h
        have h' := h.div_const (f s)
        have hfun : (fun τ ↦ deriv α τ * f s / f s) = deriv α := by
          ext τ; exact mul_div_cancel_right₀ _ hf_pos.ne'
        rw [hfun] at h'
        exact hd h'
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, zero_mul]
  have hquot_ev : (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (fun σ' ↦ α t * f σ') σ * (α t * f σ) ^ (n - 1)) ^ γ) =ᶠ[𝓝 s]
      (fun σ ↦ (α t) ^ (-(n : ℝ) * γ) * sepHatPressure n γ pBar f σ) := by
    filter_upwards [hf_ev] with σ ⟨hfσ_pos, hfsσ_pos, hfσ_diff⟩
    have hds : deriv (fun σ' ↦ α t * f σ') σ = α t * deriv f σ :=
      (hfσ_diff.hasDerivAt.const_mul (α t)).deriv
    rw [hds, mul_pow, sepHatPressure_def]
    have hαn : α t * (α t) ^ (n - 1) = (α t) ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    have hprod_eq : α t * deriv f σ * ((α t) ^ (n - 1) * (f σ) ^ (n - 1)) =
        (α t) ^ n * ((f σ) ^ (n - 1) * deriv f σ) := by
      rw [← hαn]; ring
    rw [hprod_eq, Real.mul_rpow (pow_nonneg hα_pos.le n) (mul_nonneg (pow_nonneg hfσ_pos.le _)
      hfsσ_pos.le), ← Real.rpow_natCast (α t) n, ← Real.rpow_mul hα_pos.le,
      neg_mul, Real.rpow_neg hα_pos.le]
    ring
  have hderiv_quot : deriv (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (fun σ' ↦ α t * f σ') σ * (α t * f σ) ^ (n - 1)) ^ γ) s =
      (α t) ^ (-(n : ℝ) * γ) * deriv (sepHatPressure n γ pBar f) s := by
    rw [Filter.EventuallyEq.deriv_eq hquot_ev, deriv_const_mul_field]
  have hpow_comb : (α t) ^ (n - 1) * (α t) ^ (-(n : ℝ) * γ) =
      (α t) ^ (-(n : ℝ) * (γ - 1) - 1) := by
    rw [← Real.rpow_natCast (α t) (n - 1), ← Real.rpow_add hα_pos, Nat.cast_sub hn]
    congr 1; ring
  have hpow_inv : (α t) ^ ((n : ℝ) * (γ - 1) + 1) * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) = 1 := by
    rw [← Real.rpow_add hα_pos, show ((n : ℝ) * (γ - 1) + 1) + (-(n : ℝ) * (γ - 1) - 1) = 0 by ring,
      Real.rpow_zero]
  rw [isRadialEOM_iff, hacc, hderiv_quot, mul_div_assoc, mul_pow]
  have hrhs : -(ρBar s)⁻¹ * ((α t) ^ (n - 1) * (f s / s) ^ (n - 1)) *
        ((α t) ^ (-(n : ℝ) * γ) * deriv (sepHatPressure n γ pBar f) s) =
      ((-(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s) *
        (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) * f s := by
    rw [mul_inv, ← hpow_comb]
    field_simp [hf_pos.ne']
  rw [hrhs]
  constructor
  · intro h
    have h1 : deriv (deriv α) t = (-(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) *
        deriv (sepHatPressure n γ pBar f) s) * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) :=
      mul_right_cancel₀ hf_pos.ne' h
    rw [h1, mul_assoc, mul_comm ((α t) ^ (-(n : ℝ) * (γ - 1) - 1)), hpow_inv, mul_one]
  · intro h
    have h1 : deriv (deriv α) t = (-(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) *
        deriv (sepHatPressure n γ pBar f) s) * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) := by
      have hm := congrArg (· * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) h
      rwa [mul_assoc, hpow_inv, mul_one] at hm
    rw [h1]

/-- Forward separation of variables in the radial EOM (`\label{septd}`, lines 780–789):
if a separated radial motion $R(t, s) = \alpha(t) f(s)$ solves `IsRadialEOM` on a nonempty product
domain $I \times J$, then there exists a separation constant $\lambda \in \mathbb{R}$ such that
$\ddot{\alpha}(t)\,\alpha(t)^{n(\gamma - 1) + 1} = \lambda$ (equivalently
$\ddot{\alpha}(t) = \lambda\,\alpha(t)^{-n(\gamma - 1) - 1}$) for all $t \in I$ and
$-(\bar{\rho}(s) f(s))^{-1} (f(s)/s)^{n - 1} \hat{p}'(s) = \lambda$ for all $s \in J$. -/
theorem separated_radialEOM_separates {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    {I J : Set ℝ} {α f ρBar pBar : ℝ → ℝ}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hα : ∀ t ∈ I, 0 < α t ∧ ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ α τ)
    (hf : ∀ s ∈ J, 0 < f s ∧ ∀ᶠ σ in 𝓝 s, 0 < f σ ∧ 0 < deriv f σ ∧ DifferentiableAt ℝ f σ)
    (hEOM : ∀ t ∈ I, ∀ s ∈ J, IsRadialEOM n γ ρBar pBar (fun τ σ ↦ α τ * f σ) t s) :
    ∃ lam : ℝ,
      (∀ t ∈ I, deriv (deriv α) t * (α t) ^ ((n : ℝ) * (γ - 1) + 1) = lam ∧
        deriv (deriv α) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) ∧
      (∀ s ∈ J, -(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) *
        deriv (sepHatPressure n γ pBar f) s = lam) := by
  obtain ⟨t₀, ht₀⟩ := hI
  obtain ⟨s₀, hs₀⟩ := hJ
  let lam : ℝ := deriv (deriv α) t₀ * (α t₀) ^ ((n : ℝ) * (γ - 1) + 1)
  have hsep : ∀ t ∈ I, ∀ s ∈ J, deriv (deriv α) t * (α t) ^ ((n : ℝ) * (γ - 1) + 1) =
      -(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s :=
    fun t ht s hs ↦
      (isRadialEOM_separated_iff hn (hα t ht).1 (hf s hs).1 (hα t ht).2 (hf s hs).2).mp
        (hEOM t ht s hs)
  have hs_eq : ∀ s ∈ J, -(ρBar s * f s)⁻¹ * (f s / s) ^ (n - 1) *
      deriv (sepHatPressure n γ pBar f) s = lam :=
    fun s hs ↦ (hsep t₀ ht₀ s hs).symm
  refine ⟨lam, fun t ht ↦ ?_, hs_eq⟩
  have ht_eq : deriv (deriv α) t * (α t) ^ ((n : ℝ) * (γ - 1) + 1) = lam :=
    (hsep t ht s₀ hs₀).trans (hs_eq s₀ hs₀)
  refine ⟨ht_eq, ?_⟩
  have hα_pos : 0 < α t := (hα t ht).1
  have hpow_inv : (α t) ^ ((n : ℝ) * (γ - 1) + 1) * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) = 1 := by
    rw [← Real.rpow_add hα_pos, show ((n : ℝ) * (γ - 1) + 1) + (-(n : ℝ) * (γ - 1) - 1) = 0 by ring,
      Real.rpow_zero]
  have hm := congrArg (· * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) ht_eq
  rwa [mul_assoc, hpow_inv, mul_one] at hm

/-- Separation of variables in the radial EOM: if $\alpha(t) > 0$ solves
$\ddot{\alpha} = \lambda \alpha^{-n(\gamma - 1) - 1}$ and $\bar{\rho}(s)$ satisfies
`\label{ref_dens}` (with $\lambda \ne 0$), then $R(t, s) = \alpha(t) f(s)$ solves `IsRadialEOM`.
-/
theorem separated_isRadialEOM_of_ode {n : ℕ} (hn : 1 ≤ n) {γ lam t s : ℝ}
    {α f pBar : ℝ → ℝ} (hα_pos : 0 < α t) (hf_pos : 0 < f s) (hlam : lam ≠ 0)
    (hα_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ α τ)
    (hf_ev : ∀ᶠ σ in 𝓝 s, 0 < f σ ∧ 0 < deriv f σ ∧ DifferentiableAt ℝ f σ)
    (hα_ode : deriv (deriv α) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1))
    (hρ_ne : sepRefDensity n γ lam pBar f s ≠ 0) :
    IsRadialEOM n γ (sepRefDensity n γ lam pBar f) pBar (fun τ σ ↦ α τ * f σ) t s := by
  rw [isRadialEOM_separated_iff hn hα_pos hf_pos hα_ev hf_ev, hα_ode]
  have hpow_inv : (α t) ^ (-(n : ℝ) * (γ - 1) - 1) * (α t) ^ ((n : ℝ) * (γ - 1) + 1) = 1 := by
    rw [← Real.rpow_add hα_pos, show (-(n : ℝ) * (γ - 1) - 1) + ((n : ℝ) * (γ - 1) + 1) = 0 by ring,
      Real.rpow_zero]
  rw [mul_assoc, hpow_inv, mul_one]
  have hρ_eq : sepRefDensity n γ lam pBar f s =
      -(lam * f s)⁻¹ * (f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s := rfl
  have hmul_ρ : sepRefDensity n γ lam pBar f s * (lam * f s) =
      -((f s / s) ^ (n - 1) * deriv (sepHatPressure n γ pBar f) s) := by
    rw [hρ_eq]; field_simp [hlam, hf_pos.ne']
  rw [mul_inv]
  field_simp [hρ_ne, hf_pos.ne']
  linarith [hmul_ρ]

/-- Erratum counterexample for line 827 of `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`,
Subsection `\label{septd_vs_aff}`): on the genuine non-quiescent $\lambda = 2$ separated solution
$n = 3$, $\gamma = 5/3$, $\alpha(t) = \sqrt{2 t^2 + 1}$, $f(s) = s$, $\bar{p}(s) = e^{-s^2}$,
$\bar{\rho}(s) = e^{-s^2}$ (which satisfies $\alpha(0) = 1$, $\alpha(1) \ne 1$, $\alpha(t) > 0$,
$\ddot{\alpha} = 2 \alpha^{-3}$, and `IsRadialEOM 3 (5 / 3)` for all $t \in \mathbb{R}$ and
$s > 0$), the literal inverse formula $S_{\mathrm{lit}}(t, r) = f^{-1}(\alpha(t)/r)$ fails to
invert $s \mapsto R(t, s)$ at both $t = 0$ and $t = 1$ with $r = 2$. -/
theorem erratum_separated_inverse_literal_counterexample :
    let α : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t ^ 2 + 1)
    let f : ℝ → ℝ := id
    let fInv : ℝ → ℝ := id
    let pBar : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2)
    let ρBar : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2)
    let R : ℝ → ℝ → ℝ := fun t s ↦ α t * f s
    let S_lit : ℝ → ℝ → ℝ := fun t r ↦ fInv (α t / r)
    α 0 = 1 ∧ α 1 ≠ 1 ∧ (∀ t : ℝ, 0 < α t) ∧
      (∀ t : ℝ, deriv (deriv α) t = 2 * (α t) ^ (-((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) - 1)) ∧
      (∀ t : ℝ, ∀ s > 0, 0 < ρBar s ∧ 0 < pBar s ∧ IsRadialEOM 3 (5 / 3) ρBar pBar R t s) ∧
      R 0 (S_lit 0 2) ≠ 2 ∧ R 1 (S_lit 1 2) ≠ 2 := by
  intro α f fInv pBar ρBar R S_lit
  have hq_pos : ∀ t : ℝ, 0 < 2 * t ^ 2 + 1 := fun t ↦ by nlinarith [sq_nonneg t]
  have hα_pos : ∀ t : ℝ, 0 < α t := fun t ↦ Real.sqrt_pos.mpr (hq_pos t)
  have hd1 : ∀ t : ℝ, HasDerivAt α (2 * t / α t) t := fun t ↦ by
    have hq : HasDerivAt (fun τ : ℝ ↦ 2 * τ ^ 2 + 1) (4 * t) t := by
      convert (((hasDerivAt_id' t).fun_pow 2).const_mul 2).add_const 1 using 1; ring
    convert hq.sqrt (hq_pos t).ne' using 1; ring
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv α) (2 / (α t) ^ 3) t := fun t ↦ by
    have hnum : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have hdiv := hnum.fun_div (hd1 t) (hα_pos t).ne'
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ (hd1 τ).deriv))
      |>.congr_deriv ?_
    have hsq : (α t) ^ 2 = 2 * t ^ 2 + 1 := Real.sq_sqrt (hq_pos t).le
    have hα_ne : α t ≠ 0 := (hα_pos t).ne'
    field_simp [hα_ne]
    nlinarith [hsq]
  have hα_ode : ∀ t : ℝ,
      deriv (deriv α) t = 2 * (α t) ^ (-((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) - 1) := fun t ↦ by
    rw [(hd2 t).deriv, show -((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) - 1 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hα_pos t).le, Real.rpow_natCast, div_eq_mul_inv]
  have hρ_eq : ∀ s > 0, sepRefDensity 3 (5 / 3) 2 pBar f s = ρBar s := fun s hs ↦ by
    have hhat : sepHatPressure 3 (5 / 3) pBar f =ᶠ[𝓝 s] pBar := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with σ hσ
      rw [sepHatPressure_def]
      have hid : deriv f σ = 1 := (hasDerivAt_id σ).deriv
      rw [hid, mul_one]
      simp only [f, id_eq]
      rw [← Real.rpow_natCast σ (3 - 1), ← Real.rpow_mul hσ.le]
      exact mul_div_cancel_left₀ (pBar σ) (Real.rpow_pos_of_pos hσ _).ne'
    have hp'_deriv : deriv pBar s = -2 * s * Real.exp (-s ^ 2) := by
      have hq : HasDerivAt (fun σ : ℝ ↦ -σ ^ 2) (-2 * s) s := by
        convert ((hasDerivAt_id' s).fun_pow 2).fun_neg using 1; ring
      have he := hq.exp.deriv
      change deriv pBar s = Real.exp (-s ^ 2) * (-2 * s) at he
      linarith
    rw [sepRefDensity_def, Filter.EventuallyEq.deriv_eq hhat, hp'_deriv]
    simp only [f, id_eq, ρBar, div_self hs.ne', one_pow, mul_one]
    field_simp [hs.ne']
  have hEOM : ∀ t : ℝ, ∀ s > 0, IsRadialEOM 3 (5 / 3) ρBar pBar R t s := fun t s hs ↦ by
    have hsep := separated_isRadialEOM_of_ode (n := 3) (by omega) (γ := 5 / 3) (lam := 2)
      (α := α) (f := f) (pBar := pBar) (hα_pos t) hs (by norm_num)
      (Filter.Eventually.of_forall fun τ ↦ (hd1 τ).differentiableAt)
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun σ hσ ↦
        ⟨hσ, by rw [(hasDerivAt_id σ).deriv]; norm_num, differentiableAt_id⟩)
      (hα_ode t) (by rw [hρ_eq s hs]; exact (Real.exp_pos _).ne')
    rw [isRadialEOM_iff] at hsep ⊢
    rwa [hρ_eq s hs] at hsep
  refine ⟨by norm_num [α], ?_, hα_pos, hα_ode,
    fun t s hs ↦ ⟨Real.exp_pos _, Real.exp_pos _, hEOM t s hs⟩, ?_, ?_⟩
  · intro h
    have hsq := congrArg (· ^ 2) h
    simp only [α, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * 1 ^ 2 + 1 by norm_num)] at hsq
    norm_num at hsq
  · simp only [R, S_lit, α, f, fInv, id_eq]
    norm_num
  · simp only [R, S_lit, α, f, fInv, id_eq]
    have hsq : Real.sqrt (2 * (1 : ℝ) ^ 2 + 1) * Real.sqrt (2 * (1 : ℝ) ^ 2 + 1) = 3 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    intro h
    have hm : Real.sqrt (2 * (1 : ℝ) ^ 2 + 1) * (Real.sqrt (2 * (1 : ℝ) ^ 2 + 1) / 2) = 3 / 2 := by
      rw [mul_div_assoc', hsq]
    linarith

/-- Repaired inverse position-to-label map for a separated radial motion $R(t, s) = \alpha(t) f(s)$:
$S(t, r) = f^{-1}(r / \alpha(t))$ inverts $s \mapsto R(t, s)$ whenever $\alpha(t) \ne 0$. -/
theorem separated_inverse_repaired {α f fInv : ℝ → ℝ} {t r : ℝ} (hα_ne : α t ≠ 0)
    (hinv : f (fInv (r / α t)) = r / α t) :
    α t * f (fInv (r / α t)) = r := by
  rw [hinv, mul_div_cancel₀ _ hα_ne]

/-- Shared algebraic identity for the separated Eulerian pressure:
$\bar{p}(s) / (\alpha^n (f(s)/s)^{n-1} f'(s))^\gamma = \alpha^{-n\gamma} \hat{p}(s)$. -/
private lemma separated_pressure_eq_hat_scaled {n : ℕ} {γ α_val s : ℝ} {f pBar : ℝ → ℝ}
    (hα_pos : 0 < α_val) (hs_pos : 0 < s) (hfs_pos : 0 < f s) (hf'_pos : 0 < deriv f s) :
    pBar s / (α_val ^ n * (f s / s) ^ (n - 1) * deriv f s) ^ γ =
      α_val ^ (-(n : ℝ) * γ) * sepHatPressure n γ pBar f s := by
  rw [sepHatPressure_def]
  have hαn_pos : 0 < α_val ^ n := pow_pos hα_pos n
  have hsn_pos : 0 < s ^ (n - 1) := pow_pos hs_pos (n - 1)
  have hfn_pos : 0 < (f s) ^ (n - 1) * deriv f s := mul_pos (pow_pos hfs_pos _) hf'_pos
  have hJ_split : α_val ^ n * (f s / s) ^ (n - 1) * deriv f s =
      α_val ^ n * (((f s) ^ (n - 1) * deriv f s) * (s ^ (n - 1))⁻¹) := by
    rw [div_pow]; ring
  rw [hJ_split,
    Real.mul_rpow hαn_pos.le (mul_nonneg hfn_pos.le (inv_nonneg.mpr hsn_pos.le)),
    Real.mul_rpow hfn_pos.le (inv_nonneg.mpr hsn_pos.le),
    Real.inv_rpow hsn_pos.le,
    ← Real.rpow_natCast α_val n, ← Real.rpow_mul hα_pos.le,
    ← Real.rpow_natCast s (n - 1), ← Real.rpow_mul hs_pos.le,
    neg_mul, Real.rpow_neg hα_pos.le]
  have h1 : α_val ^ ((n : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
  have h2 : s ^ (((n - 1 : ℕ) : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have h3 : ((f s) ^ (n - 1) * deriv f s) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hfn_pos _).ne'
  field_simp [h1, h2, h3]

/-- **Proposition 6.1** (`\label{septd_vs_affine}`, lines 873–878): any radial Euler flow generated
by a separated solution $R(t, s) = \alpha(t) f(s)$ (with $f$ $C^2$-invertible) of the radial EOM
`\label{eom_rad}` on a nonempty product domain $I \times J$ is realized by the radial affine
solution $R_{\mathrm{aff}}(t, \sigma) = \alpha(t) \sigma$ of `IsRadialEOM` on $I \times f(J)$ with
reparametrized reference pressure $\tilde{p}(\sigma) = \hat{p}(f^{-1}(\sigma))$
and reference density $\tilde{\rho}(\sigma) = \bar{\rho}(f^{-1}(\sigma)) /
((f(f^{-1}(\sigma)) / f^{-1}(\sigma))^{n - 1} f'(f^{-1}(\sigma)))$, producing the identical
Eulerian density, velocity, and pressure fields for both $\lambda \ne 0$ and $\lambda = 0$. -/
theorem proposition_septd_vs_affine {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    {I J : Set ℝ} {α f fInv ρBar pBar : ℝ → ℝ}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hα : ∀ t ∈ I, 0 < α t ∧ ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ α τ)
    (hf : ∀ s ∈ J, 0 < s ∧ 0 < f s ∧ ρBar s ≠ 0 ∧
      fInv (f s) = s ∧ (∀ᶠ σ in 𝓝 (f s), f (fInv σ) = σ) ∧
      DifferentiableAt ℝ fInv (f s) ∧
      DifferentiableAt ℝ (sepHatPressure n γ pBar f) s ∧
      ∀ᶠ σ in 𝓝 s, 0 < f σ ∧ 0 < deriv f σ ∧ DifferentiableAt ℝ f σ)
    (hEOM : ∀ t ∈ I, ∀ s ∈ J, IsRadialEOM n γ ρBar pBar (fun τ σ ↦ α τ * f σ) t s) :
    let R : ℝ → ℝ → ℝ := fun τ s ↦ α τ * f s
    let R_aff : ℝ → ℝ → ℝ := fun τ σ ↦ α τ * σ
    let pTilde : ℝ → ℝ := sepTildePressure n γ pBar f fInv
    let ρTilde : ℝ → ℝ := fun σ ↦
      ρBar (fInv σ) / ((f (fInv σ) / fInv σ) ^ (n - 1) * deriv f (fInv σ))
    (∃ lam : ℝ,
      (∀ t ∈ I, deriv (deriv α) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) ∧
      (∀ s ∈ J, lam ≠ 0 → ρTilde (f s) = -(lam * f s)⁻¹ * deriv pTilde (f s)) ∧
      (∀ s ∈ J, lam = 0 → deriv pTilde (f s) = 0)) ∧
    (∀ t ∈ I, ∀ s ∈ J, IsRadialEOM n γ ρTilde pTilde R_aff t (f s)) ∧
    (∀ t ∈ I, ∀ s ∈ J,
      let r := R t s
      let sSep := fInv (r / α t)
      let σAff := r / α t
      let JSep := radialJacobian n R t sSep
      let JAff := radialJacobian n R_aff t σAff
      ρBar sSep / JSep = ρTilde σAff / JAff ∧
        deriv (fun τ ↦ R τ sSep) t = deriv (fun τ ↦ R_aff τ σAff) t ∧
        pBar sSep / JSep ^ γ = pTilde σAff / JAff ^ γ) := by
  intro R R_aff pTilde ρTilde
  obtain ⟨lam, hlam_t, hlam_s⟩ := separated_radialEOM_separates hn hI hJ hα
    (fun s hs ↦ ⟨(hf s hs).2.1, (hf s hs).2.2.2.2.2.2.2⟩) hEOM
  -- Chain-rule derivative of `pTilde` at `f s`: `pTilde'(f s) = pHat'(s) / f'(s)`.
  have hpTilde_deriv : ∀ s ∈ J, deriv pTilde (f s) =
      deriv (sepHatPressure n γ pBar f) s / deriv f s := by
    intro s hs
    obtain ⟨_, _, _, hfInv_fs, hffInv_ev, hfInv_diff, hpHat_diff, hf_ev⟩ := hf s hs
    obtain ⟨_, hf'_pos, hf_diff⟩ := hf_ev.self_of_nhds
    have hfInv_deriv : deriv fInv (f s) = (deriv f s)⁻¹ := by
      have hc := (hfInv_fs.symm ▸ hf_diff).hasDerivAt.comp (f s) hfInv_diff.hasDerivAt
      have h1 : HasDerivAt (fun σ ↦ f (fInv σ)) 1 (f s) :=
        (hasDerivAt_id (f s)).congr_of_eventuallyEq hffInv_ev
      have heq : deriv f (fInv (f s)) * deriv fInv (f s) = 1 := hc.unique h1
      rw [hfInv_fs] at heq
      field_simp [hf'_pos.ne']
      linarith
    have hc := (hfInv_fs.symm ▸ hpHat_diff).hasDerivAt.comp (f s) hfInv_diff.hasDerivAt
    change HasDerivAt pTilde
      (deriv (sepHatPressure n γ pBar f) (fInv (f s)) * deriv fInv (f s)) (f s) at hc
    rw [hc.deriv, hfInv_fs, hfInv_deriv, div_eq_mul_inv]
  -- Spatial separation identity for `(ρTilde, pTilde)` at `σ = f s`.
  have haff_spatial : ∀ s ∈ J,
      -(ρTilde (f s) * f s)⁻¹ * (f s / f s) ^ (n - 1) * deriv pTilde (f s) = lam := by
    intro s hs
    obtain ⟨hs_pos, hfs_pos, hρ_ne, hfInv_fs, _, _, _, hf_ev⟩ := hf s hs
    obtain ⟨_, hf'_pos, _⟩ := hf_ev.self_of_nhds
    have hfac_ne : (f s / s) ^ (n - 1) * deriv f s ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (div_ne_zero hfs_pos.ne' hs_pos.ne')) hf'_pos.ne'
    have hρT_eq : ρTilde (f s) = ρBar s / ((f s / s) ^ (n - 1) * deriv f s) := by
      simp only [ρTilde, hfInv_fs]
    rw [hρT_eq, hpTilde_deriv s hs, div_self hfs_pos.ne', one_pow, mul_one, ← hlam_s s hs]
    field_simp [hρ_ne, hfs_pos.ne', hfac_ne, hf'_pos.ne']
  -- `sepHatPressure` for `id` equals `pTilde` locally near any `σ > 0`.
  have hhat_id : ∀ {σ : ℝ}, 0 < σ → sepHatPressure n γ pTilde id =ᶠ[𝓝 σ] pTilde := by
    intro σ hσ
    filter_upwards [isOpen_Ioi.mem_nhds hσ] with ξ hξ
    rw [sepHatPressure_def]
    have hid : deriv (id : ℝ → ℝ) ξ = 1 := (hasDerivAt_id ξ).deriv
    rw [hid, mul_one]
    simp only [id_eq]
    rw [← Real.rpow_natCast ξ (n - 1), ← Real.rpow_mul hξ.le]
    exact mul_div_cancel_left₀ (pTilde ξ) (Real.rpow_pos_of_pos hξ _).ne'
  refine ⟨⟨lam, fun t ht ↦ (hlam_t t ht).2, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs hlam_ne
    obtain ⟨hs_pos, hfs_pos, hρ_ne, hfInv_fs, _, _, _, hf_ev⟩ := hf s hs
    obtain ⟨_, hf'_pos, _⟩ := hf_ev.self_of_nhds
    have hρT_ne : ρTilde (f s) ≠ 0 := by
      simp only [ρTilde, hfInv_fs]
      exact div_ne_zero hρ_ne
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero hfs_pos.ne' hs_pos.ne')) hf'_pos.ne')
    have hsp := haff_spatial s hs
    rw [div_self hfs_pos.ne', one_pow, mul_one] at hsp
    have hm : ρTilde (f s) * f s * lam = -deriv pTilde (f s) := by
      rw [← hsp]; field_simp [hρT_ne, hfs_pos.ne']
    field_simp [hlam_ne, hfs_pos.ne']
    linarith
  · intro s hs hlam_zero
    obtain ⟨hs_pos, hfs_pos, hρ_ne, hfInv_fs, _, _, _, hf_ev⟩ := hf s hs
    obtain ⟨_, hf'_pos, _⟩ := hf_ev.self_of_nhds
    have hρT_ne : ρTilde (f s) ≠ 0 := by
      simp only [ρTilde, hfInv_fs]
      exact div_ne_zero hρ_ne
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero hfs_pos.ne' hs_pos.ne')) hf'_pos.ne')
    have hsp := haff_spatial s hs
    rw [hlam_zero, div_self hfs_pos.ne', one_pow, mul_one] at hsp
    have hne : -(ρTilde (f s) * f s)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hρT_ne
      hfs_pos.ne'))
    exact (mul_eq_zero.mp hsp).resolve_left hne
  · -- Affine motion `R_aff` solves `IsRadialEOM n γ ρTilde pTilde R_aff t (f s)`.
    intro t ht s hs
    have hfs_pos : 0 < f s := (hf s hs).2.1
    have hsep_aff := (isRadialEOM_separated_iff hn (γ := γ) (t := t) (s := f s)
      (α := α) (f := id) (ρBar := ρTilde) (pBar := pTilde) (hα t ht).1 hfs_pos (hα t ht).2
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hfs_pos) fun σ hσ ↦
        ⟨hσ, by rw [(hasDerivAt_id σ).deriv]; norm_num, differentiableAt_id⟩)).mpr
    rw [show R_aff = fun τ σ ↦ α τ * id σ from rfl]
    refine hsep_aff ?_
    simp only [id_eq]
    rw [Filter.EventuallyEq.deriv_eq (hhat_id hfs_pos), (hlam_t t ht).1, haff_spatial s hs]
  · -- Pointwise Eulerian field identity `(ρ, u, p)` at `r = R t s`.
    intro t ht s hs r sSep σAff JSep JAff
    have hα_pos : 0 < α t := (hα t ht).1
    obtain ⟨hs_pos, hfs_pos, _, hfInv_fs, _, _, _, hf_ev⟩ := hf s hs
    obtain ⟨_, hf'_pos, hf_diff⟩ := hf_ev.self_of_nhds
    have hσ_eq : σAff = f s := by
      dsimp only [σAff, r, R]
      exact mul_div_cancel_left₀ (f s) hα_pos.ne'
    have hsSep_eq : sSep = s := by change fInv σAff = s; rw [hσ_eq, hfInv_fs]
    have hJSep_eq : JSep = (α t) ^ n * (f s / s) ^ (n - 1) * deriv f s := by
      dsimp only [JSep, R]; rw [hsSep_eq]
      exact radialJacobian_separated hn hf_diff
    have hJAff_eq : JAff = (α t) ^ n := by
      dsimp only [JAff]
      have h := radialJacobian_separated (n := n) hn (α := α) (f := id) (t := t) (s := σAff)
        differentiableAt_id
      rw [show (fun τ σ ↦ α τ * id σ) = R_aff from rfl] at h
      rw [h, id_eq, (hasDerivAt_id σAff).deriv, hσ_eq, div_self hfs_pos.ne', one_pow, mul_one,
        mul_one]
    have hαn_pos : 0 < (α t) ^ n := pow_pos hα_pos n
    have hfac_ne : (f s / s) ^ (n - 1) * deriv f s ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (div_ne_zero hfs_pos.ne' hs_pos.ne')) hf'_pos.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [hsSep_eq, hσ_eq, hJSep_eq, hJAff_eq]
      dsimp only [ρTilde]
      rw [hfInv_fs]
      field_simp [hαn_pos.ne', hfac_ne]
    · rw [hsSep_eq, hσ_eq]
    · rw [hsSep_eq, hσ_eq, hJSep_eq, hJAff_eq,
        separated_pressure_eq_hat_scaled hα_pos hs_pos hfs_pos hf'_pos]
      dsimp only [pTilde]
      rw [sepTildePressure_def, hfInv_fs, ← Real.rpow_natCast (α t) n, ← Real.rpow_mul hα_pos.le,
        neg_mul, Real.rpow_neg hα_pos.le, inv_mul_eq_div]

/-- Proposition 6.1 (`\label{septd_vs_affine}`, pointwise $\lambda \ne 0$ field identity):
the radial Euler fields $(\rho, u, p)$ generated by a separated motion $R(t, s) = \alpha(t) f(s)$
via `\label{constrctd_rho}`–`\label{J_sep}` with `sepRefDensity` coincide identically with the
radial affine formulas `\label{constrctd_rho_4}`–`\label{constrctd_p_4}` for
$\tilde{p}(\sigma) = \hat{p}(f^{-1}(\sigma))$. -/
theorem proposition_septd_vs_affine_ne_zero {n : ℕ} (hn : 1 ≤ n) {γ lam t r : ℝ}
    {α f fInv pBar : ℝ → ℝ}
    (hα_pos : 0 < α t) (hr_pos : 0 < r) (hlam : lam ≠ 0)
    (hα_diff : DifferentiableAt ℝ α t)
    (hf_inv : ∀ᶠ σ in 𝓝 (r / α t), f (fInv σ) = σ)
    (hf_diff : DifferentiableAt ℝ f (fInv (r / α t)))
    (hfInv_diff : DifferentiableAt ℝ fInv (r / α t))
    (hpHat_diff : DifferentiableAt ℝ (sepHatPressure n γ pBar f) (fInv (r / α t)))
    (hs_pos : 0 < fInv (r / α t))
    (hf'_pos : 0 < deriv f (fInv (r / α t))) :
    let R : ℝ → ℝ → ℝ := fun τ s ↦ α τ * f s
    let s : ℝ := fInv (r / α t)
    let J : ℝ := radialJacobian n R t s
    let ρSep : ℝ := sepRefDensity n γ lam pBar f s / J
    let uSep : ℝ := deriv (fun τ ↦ R τ s) t
    let pSep : ℝ := pBar s / J ^ γ
    let pTilde : ℝ → ℝ := sepTildePressure n γ pBar f fInv
    let ρAff : ℝ := -((α t) ^ (1 - (n : ℝ)) / (lam * r)) * deriv pTilde (r / α t)
    let uAff : ℝ := deriv α t / α t * r
    let pAff : ℝ := (α t) ^ (-(n : ℝ) * γ) * pTilde (r / α t)
    ρSep = ρAff ∧ uSep = uAff ∧ pSep = pAff := by
  intro R s J ρSep uSep pSep pTilde ρAff uAff pAff
  have hα_ne : α t ≠ 0 := hα_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hf'_ne : deriv f s ≠ 0 := hf'_pos.ne'
  have hfs_eq : f s = r / α t := hf_inv.self_of_nhds
  have hfs_pos : 0 < f s := by rw [hfs_eq]; positivity
  -- Chain rule on `f (fInv σ) = σ` gives `fInv'(r/α) = (f'(s))⁻¹`.
  have hfInv_deriv : deriv fInv (r / α t) = (deriv f s)⁻¹ := by
    have hc := hf_diff.hasDerivAt.comp (r / α t) hfInv_diff.hasDerivAt
    have h1 : HasDerivAt (fun σ ↦ f (fInv σ)) 1 (r / α t) :=
      (hasDerivAt_id (r / α t)).congr_of_eventuallyEq hf_inv
    have heq : deriv f s * deriv fInv (r / α t) = 1 := hc.unique h1
    field_simp [hf'_ne]; linarith
  -- Derivative of `pTilde`: `pTilde'(r/α) = pHat'(s) / f'(s)`.
  have hpTilde_deriv : deriv pTilde (r / α t) =
      deriv (sepHatPressure n γ pBar f) s / deriv f s := by
    have hc := hpHat_diff.hasDerivAt.comp (r / α t) hfInv_diff.hasDerivAt
    change HasDerivAt pTilde (deriv (sepHatPressure n γ pBar f) s * deriv fInv (r / α t))
      (r / α t) at hc
    rw [hc.deriv, hfInv_deriv, div_eq_mul_inv]
  have hJ_eq : J = (α t) ^ n * (f s / s) ^ (n - 1) * deriv f s :=
    radialJacobian_separated hn hf_diff
  refine ⟨?_, ?_, ?_⟩
  · -- Density match (`\label{constrctd_rho_2}`–`\label{constrctd_rho_4}`).
    simp only [ρSep, ρAff, sepRefDensity_def, hJ_eq, hpTilde_deriv]
    have hpow_neg : (α t) ^ (1 - (n : ℝ)) = α t / (α t) ^ n := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one, Real.rpow_natCast]
    rw [hpow_neg, hfs_eq]
    have hfs_div_ne : (r / α t / s) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (div_ne_zero hr_ne hα_ne) hs_ne)
    field_simp [hlam, hα_ne, hr_ne, hs_ne, hf'_ne, hfs_div_ne]
  · -- Velocity match (`\label{constrctd_u_3}`–`\label{constrctd_u_4}`).
    simp only [uSep, uAff, R]
    rw [separated_velocity_eq hα_ne hα_diff, hfs_eq, mul_div_cancel₀ _ hα_ne]
  · -- Pressure match (`\label{constrctd_p_2}`–`\label{constrctd_p_4}`).
    simp only [pSep, pAff, pTilde, sepTildePressure_def, hJ_eq]
    exact separated_pressure_eq_hat_scaled hα_pos hs_pos hfs_pos hf'_pos

/-- Proposition 6.1 (`\label{septd_vs_affine}`, pointwise $\lambda = 0$ field identity):
the radial Euler fields $(\rho, u, p)$ generated by a separated motion $R(t, s) = \alpha(t) f(s)$
with constant reduced pressure $\hat{p}(s) = p_0$ coincide identically with the radial affine
fields for $R_{\mathrm{aff}}(t, \sigma) = \alpha(t)\sigma$ with constant pressure $p_0$ and
reparametrized density $\tilde{\rho}(\sigma) = \bar{\rho}(f^{-1}(\sigma)) /
((f(f^{-1}(\sigma))/f^{-1}(\sigma))^{n-1} f'(f^{-1}(\sigma)))$. -/
theorem proposition_septd_vs_affine_zero {n : ℕ} (hn : 1 ≤ n) {γ p₀ t r : ℝ}
    {α f fInv ρBar pBar : ℝ → ℝ}
    (hα_pos : 0 < α t) (hr_pos : 0 < r)
    (hα_diff : DifferentiableAt ℝ α t)
    (hf_inv : f (fInv (r / α t)) = r / α t)
    (hf_diff : DifferentiableAt ℝ f (fInv (r / α t)))
    (hs_pos : 0 < fInv (r / α t))
    (hf'_pos : 0 < deriv f (fInv (r / α t)))
    (hpHat_const : sepHatPressure n γ pBar f (fInv (r / α t)) = p₀) :
    let R : ℝ → ℝ → ℝ := fun τ s ↦ α τ * f s
    let s : ℝ := fInv (r / α t)
    let J : ℝ := radialJacobian n R t s
    let ρSep : ℝ := ρBar s / J
    let uSep : ℝ := deriv (fun τ ↦ R τ s) t
    let pSep : ℝ := pBar s / J ^ γ
    let ρTilde : ℝ → ℝ := fun σ ↦
      ρBar (fInv σ) / ((f (fInv σ) / fInv σ) ^ (n - 1) * deriv f (fInv σ))
    let ρAff : ℝ := (α t) ^ (-(n : ℝ)) * ρTilde (r / α t)
    let uAff : ℝ := deriv α t / α t * r
    let pAff : ℝ := (α t) ^ (-(n : ℝ) * γ) * p₀
    ρSep = ρAff ∧ uSep = uAff ∧ pSep = pAff := by
  intro R s J ρSep uSep pSep ρTilde ρAff uAff pAff
  have hα_ne : α t ≠ 0 := hα_pos.ne'
  have hfs_pos : 0 < f s := by rw [hf_inv]; positivity
  have hJ_eq : J = (α t) ^ n * (f s / s) ^ (n - 1) * deriv f s :=
    radialJacobian_separated hn hf_diff
  refine ⟨?_, ?_, ?_⟩
  · simp only [ρSep, ρAff, ρTilde, hJ_eq]
    rw [Real.rpow_neg hα_pos.le, Real.rpow_natCast]
    have hαn_ne : (α t) ^ n ≠ 0 := pow_ne_zero n hα_ne
    have hfac_ne : (f s / s) ^ (n - 1) * deriv f s ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (div_ne_zero hfs_pos.ne' hs_pos.ne')) hf'_pos.ne'
    change ρBar s / ((α t) ^ n * (f s / s) ^ (n - 1) * deriv f s) =
      ((α t) ^ n)⁻¹ * (ρBar s / ((f s / s) ^ (n - 1) * deriv f s))
    field_simp [hαn_ne, hfac_ne]
  · simp only [uSep, uAff, R]
    rw [separated_velocity_eq hα_ne hα_diff, hf_inv, mul_div_cancel₀ _ hα_ne]
  · simp only [pSep, pAff, ← hpHat_const, hJ_eq]
    exact separated_pressure_eq_hat_scaled hα_pos hs_pos hfs_pos hf'_pos

end SeparatedVsAffine

end Papers.arxiv_2604_22073
