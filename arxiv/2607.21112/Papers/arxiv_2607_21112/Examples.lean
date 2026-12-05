module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "Exact ensemble
   controllability for neural differential equations via neural interpolation",
   arXiv:2607.21112, https://arxiv.org/abs/2607.21112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21112.Interpolation

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Explicit Ensemble Examples and First-Order Neumann Preconditioning (`arXiv:2607.21112`)

Formalization of the explicit two- and three-element ensemble examples and first-order Neumann
preconditioning analysis from Martin Gugat, *"Exact ensemble controllability for neural differential
equations via neural interpolation"* (`arXiv:2607.21112`).

We specialize the decay parameters $\kappa(\gamma_1)$, $h_2$, and the Gershgorin decay condition to
the symmetric two-element parameter regime $(N, \lambda, \mu) = (2, 1 / 2, 2)$, derive closed-form
expressions for the $2 \times 2$ collocation matrix $P$, its determinant $1 - G_0(z^1, z^2)^2$, its
strict positivity and invertibility for any distinct pair of nodes $z^1 \neq z^2$ under arbitrary
positive parameters $(\gamma_1, h_1, \gamma_2, h_2)$, its inverse $P^{-1}$, the linear-system
controls $w^1, w^2$, and the two-node neural interpolant $F$. We then formalize the concrete
counter-moving planar ensemble $(y^{\mathrm{desi}, 1}(t), y^{\mathrm{desi}, 2}(t))$ with opposing
horizontal velocities $(1, 0)$ and $(-1, 0)$, establishing closed-form rational expressions for the
controls and neural vector field, exact neural ODE satisfaction `IsNeuralODESolution 0 F T` for both
trajectories whenever they remain pointwise distinct on $[0, T]$, and a non-collision criterion and
explicit planar witness. Finally, we derive the $3 \times 3$ collocation matrix, determinant,
adjugate/cofactor inverse formula, and the general $N \times N$ first-order Neumann preconditioner
$M = 2 I - P$, proving the exact algebraic residual identity $I - M P = (P - I)^2$ and quantitative
quadratic-closeness bounds $|(M P - I)_{i j}| \le (N - 1) \delta^2 \le N \delta^2$ for unit-diagonal
matrices with off-diagonal bound $\delta$.

## Main declarations

- `Papers.arxiv_2607_21112.kappaParam_two_half`,
  `Papers.arxiv_2607_21112.h2Param_half`, and
  `Papers.arxiv_2607_21112.gershgorin_two_half_iff`: specialization of $\kappa(\gamma_1)$,
  $h_2$, and the Gershgorin decay inequality to $N = 2$, $\lambda = 1 / 2$, $\mu = 2$.
- `Papers.arxiv_2607_21112.symmUnitDiag2`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_eq_symmUnitDiag2`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_two`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_two_pos`,
  `Papers.arxiv_2607_21112.isUnit_interpolationMatrix_two`, and
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv`: explicit $2 \times 2$ collocation
  matrix, determinant $1 - G_0(z^1, z^2)^2$, strict positivity and invertibility for distinct nodes,
  and closed-form inverse entries.
- `Papers.arxiv_2607_21112.interpolationWeights_two_col_eq_inv_mulVec`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_zero_apply`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_one_apply`, and
  `Papers.arxiv_2607_21112.neuralInterpolant_two`: explicit $N = 2$ control formulas and
  two-term kernel expansion of `neuralInterpolant`.
- `Papers.arxiv_2607_21112.counterMovingTraj`,
  `Papers.arxiv_2607_21112.counterMovingDeriv`,
  `Papers.arxiv_2607_21112.hasDerivAt_counterMovingTraj`,
  `Papers.arxiv_2607_21112.counterMoving_weight_zero_zero`,
  `Papers.arxiv_2607_21112.counterMoving_weight_one_zero`,
  `Papers.arxiv_2607_21112.counterMoving_interpolant_zero`,
  `Papers.arxiv_2607_21112.counterMoving_interpolant_one`,
  `Papers.arxiv_2607_21112.isNeuralODESolution_counterMovingTraj`, and
  `Papers.arxiv_2607_21112.exists_counterMoving_planar_witness`: counter-moving planar
  ensemble trajectories, exact rational controls and vector field, neural ODE tracking on $[0, T]$,
  and explicit non-vacuity witness.
- `Papers.arxiv_2607_21112.symmUnitDiag3`,
  `Papers.arxiv_2607_21112.symmUnitDiag3Cofactor`,
  `Papers.arxiv_2607_21112.interpolationMatrix_three_eq_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.det_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_three`, and
  `Papers.arxiv_2607_21112.symmUnitDiag3_inv`: $3 \times 3$ collocation matrix, determinant
  $1 + 2 a b c - (a^2 + b^2 + c^2)$, and exact cofactor inverse formula.
- `Papers.arxiv_2607_21112.neumannPreconditioner`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_mul_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.one_sub_neumannPreconditioner_mul`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_mul_sub_one`,
  `Papers.arxiv_2607_21112.abs_neumannPreconditioner_mul_sub_one_le_pred`, and
  `Papers.arxiv_2607_21112.abs_neumannPreconditioner_mul_sub_one_le`: general $N \times N$
  first-order Neumann preconditioner $M = 2 I - P$, $3 \times 3$ specialization and product
  formula, exact residual identity $I - M P = (P - I)^2$, and quadratic off-diagonal error bounds.

## Source correspondence

- `\label{sec:exa}`, `\label{gershgorinvosaussetzungwdh}`:
  `Papers.arxiv_2607_21112.kappaParam_two_half`,
  `Papers.arxiv_2607_21112.h2Param_half`,
  `Papers.arxiv_2607_21112.gershgorin_two_half_iff`.
- Two-element collocation matrix, inverse, controls, and interpolant (`main__5_.tex`):
  `Papers.arxiv_2607_21112.symmUnitDiag2`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_eq_symmUnitDiag2`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_zero_zero`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_one_one`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_zero_one`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_one_zero`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_two`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_two_pos`,
  `Papers.arxiv_2607_21112.isUnit_interpolationMatrix_two`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv_zero_zero`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv_one_one`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv_zero_one`,
  `Papers.arxiv_2607_21112.interpolationMatrix_two_inv_one_zero`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_col_eq_inv_mulVec`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_deriv_eq_inv_mulVec`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_zero_apply`,
  `Papers.arxiv_2607_21112.interpolationWeights_two_one_apply`,
  `Papers.arxiv_2607_21112.neuralInterpolant_two`.
- Counter-moving planar ensemble (`main__5_.tex`):
  `Papers.arxiv_2607_21112.counterMovingTraj`,
  `Papers.arxiv_2607_21112.counterMovingDeriv`,
  `Papers.arxiv_2607_21112.hasDerivAt_counterMovingTraj`,
  `Papers.arxiv_2607_21112.counterMoving_weight_zero_zero_unreduced`,
  `Papers.arxiv_2607_21112.counterMoving_weight_zero_zero`,
  `Papers.arxiv_2607_21112.counterMoving_weight_zero_one`,
  `Papers.arxiv_2607_21112.counterMoving_weight_one_zero_unreduced`,
  `Papers.arxiv_2607_21112.counterMoving_weight_one_zero`,
  `Papers.arxiv_2607_21112.counterMoving_weight_one_one`,
  `Papers.arxiv_2607_21112.counterMoving_interpolant_zero`,
  `Papers.arxiv_2607_21112.counterMoving_interpolant_one`,
  `Papers.arxiv_2607_21112.isNeuralODESolution_counterMovingTraj`,
  `Papers.arxiv_2607_21112.counterMovingTraj_ne_of_snd_ne`,
  `Papers.arxiv_2607_21112.counterMovingTraj_ne_iff`,
  `Papers.arxiv_2607_21112.exists_counterMoving_planar_witness`.
- Three-element collocation matrix and higher-dimensional Neumann preconditioner (`main__5_.tex`):
  `Papers.arxiv_2607_21112.symmUnitDiag3`,
  `Papers.arxiv_2607_21112.symmUnitDiag3Cofactor`,
  `Papers.arxiv_2607_21112.interpolationMatrix_three_eq_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.det_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.det_interpolationMatrix_three`,
  `Papers.arxiv_2607_21112.adjugate_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.symmUnitDiag3_inv`,
  `Papers.arxiv_2607_21112.interpolationMatrix_three_inv`,
  `Papers.arxiv_2607_21112.neumannPreconditioner`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_mul_symmUnitDiag3`,
  `Papers.arxiv_2607_21112.one_sub_neumannPreconditioner_mul`,
  `Papers.arxiv_2607_21112.neumannPreconditioner_mul_sub_one`,
  `Papers.arxiv_2607_21112.abs_neumannPreconditioner_mul_sub_one_le_pred`,
  `Papers.arxiv_2607_21112.abs_neumannPreconditioner_mul_sub_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_21112

open scoped Matrix

/-! ### Part 1: Parameter specializations for $N = 2$, $\lambda = 1 / 2$, $\mu = 2$ -/

/-- Specialization of `kappaParam` to $\mu = 2$ and $\lambda = 1 / 2$:
$$\kappa(\gamma_1) = \frac{d + 1}{d} \frac{1}{1 - d / \cosh(\Delta \gamma_1)}
\bigl(1 - 4 \exp(-\Delta \gamma_1)\bigr) - 1.$$ -/
theorem kappaParam_two_half (d : ℕ) (Δ γ₁ : ℝ) :
    kappaParam d 2 (1 / 2) Δ γ₁ =
      (((d : ℝ) + 1) / (d : ℝ)) * (1 / (1 - (d : ℝ) / Real.cosh (Δ * γ₁))) *
        (1 - 4 * Real.exp (-Δ * γ₁)) - 1 := by
  rw [kappaParam_def]
  have h1 : 2 * (1 / 2 : ℝ) * Δ * γ₁ = Δ * γ₁ := by ring
  have h2 : -2 * ((2 : ℝ) - 1) * (1 / 2 : ℝ) * Δ * γ₁ = -Δ * γ₁ := by ring
  rw [h1, h2]

/-- Specialization of `h2Param` to $\lambda = 1 / 2$:
$$h_2 = \frac{d}{d + 1}\left(1 - \frac{d}{\cosh(\Delta \gamma_1)}\right)\gamma_2.$$ -/
theorem h2Param_half (d : ℕ) (Δ γ₁ γ₂ : ℝ) :
    h2Param d (1 / 2) Δ γ₁ γ₂ =
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (Δ * γ₁)) * γ₂ := by
  rw [h2Param_def]
  have h1 : 2 * (1 / 2 : ℝ) * Δ * γ₁ = Δ * γ₁ := by ring
  rw [h1]

/-- Equivalence between the general Gershgorin decay condition at $N = 2$, $\lambda = 1 / 2$ and
its specialized two-element form
$$4 \exp\!\left(-2 \kappa(\gamma_1) \frac{d}{d + 1}
\left(1 - \frac{d}{\cosh(\Delta \gamma_1)}\right) \gamma_2\right) < 1 - \varepsilon.$$ -/
theorem gershgorin_two_half_iff (d : ℕ) (Δ γ₁ γ₂ ε : ℝ) :
    4 * (((2 : ℕ) : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / (1 / 2 : ℝ)) (1 / 2) Δ γ₁ *
          h2Param d (1 / 2) Δ γ₁ γ₂) < 1 - ε ↔
      4 * Real.exp (-2 * kappaParam d 2 (1 / 2) Δ γ₁ *
        (((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (Δ * γ₁)) * γ₂)) < 1 - ε := by
  have hmu : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have hN : (4 : ℝ) * (((2 : ℕ) : ℝ) - 1) = 4 := by norm_num
  rw [hmu, hN, h2Param_half]

/-! ### Part 2: $N = 2$ collocation matrix, determinant, inverse, controls, and interpolant -/

/-- Symmetric $2 \times 2$ matrix $\begin{pmatrix} 1 & a \\ a & 1 \end{pmatrix}$ with unit diagonal
and off-diagonal entry $a$, constructed via `Matrix.of`. -/
def symmUnitDiag2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ if k = j then 1 else a

/-- Definitional unfolding of `symmUnitDiag2`. -/
theorem symmUnitDiag2_def (a : ℝ) :
    symmUnitDiag2 a = Matrix.of fun k j ↦ if k = j then 1 else a :=
  rfl

@[simp, grind =]
theorem symmUnitDiag2_apply (a : ℝ) (k j : Fin 2) :
    symmUnitDiag2 a k j = if k = j then 1 else a :=
  rfl

/-- Explicit $(0, 0)$ diagonal entry of `interpolationMatrix` for $N = 2$ when $h_1, h_2 \neq 0$. -/
theorem interpolationMatrix_two_zero_zero {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 2 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z 0 0 = 1 :=
  interpolationMatrix_diag hh₁ hh₂ z 0

/-- Explicit $(1, 1)$ diagonal entry of `interpolationMatrix` for $N = 2$ when $h_1, h_2 \neq 0$. -/
theorem interpolationMatrix_two_one_one {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 2 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z 1 1 = 1 :=
  interpolationMatrix_diag hh₁ hh₂ z 1

/-- Explicit $(0, 1)$ off-diagonal entry of `interpolationMatrix` for $N = 2$. -/
theorem interpolationMatrix_two_zero_one {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z : Fin 2 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z 0 1 = kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) :=
  interpolationMatrix_apply γ₁ h₁ γ₂ h₂ z 0 1

/-- Explicit $(1, 0)$ off-diagonal entry of `interpolationMatrix` for $N = 2$, written symmetrically
in terms of $G_0(z^0, z^1)$. -/
theorem interpolationMatrix_two_one_zero {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z : Fin 2 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z 1 0 = kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) := by
  rw [interpolationMatrix_apply, kernelG0_comm]

/-- For $N = 2$ and $h_1, h_2 \neq 0$, `interpolationMatrix` equals
`symmUnitDiag2 (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1))`. -/
theorem interpolationMatrix_two_eq_symmUnitDiag2 {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 2 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z =
      symmUnitDiag2 (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) := by
  ext k j
  fin_cases k <;> fin_cases j <;>
    simp [kernelG0_self hh₁ hh₂, kernelG0_comm]

/-- Determinant of `symmUnitDiag2 a`: $\det \begin{pmatrix} 1 & a \\ a & 1 \end{pmatrix} = 1 -
a^2$. -/
@[simp]
theorem det_symmUnitDiag2 (a : ℝ) : (symmUnitDiag2 a).det = 1 - a ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- Explicit determinant of `interpolationMatrix` for $N = 2$ when $h_1, h_2 \neq 0$:
$$\det P = 1 - G_0(z^0, z^1)^2.$$ -/
theorem det_interpolationMatrix_two {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 2 → Fin d → ℝ) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det =
      1 - (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) ^ 2 := by
  rw [interpolationMatrix_two_eq_symmUnitDiag2 hh₁ hh₂, det_symmUnitDiag2]

/-- Strict positivity of the $2 \times 2$ collocation determinant $\det P > 0$ for any positive
parameters $\gamma_1, h_1, \gamma_2, h_2 > 0$ and any distinct nodes $z^0 \neq z^1$. -/
theorem det_interpolationMatrix_two_pos {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    0 < (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det := by
  rw [det_interpolationMatrix_two hh₁.ne' hh₂.ne']
  have hg_nonneg : 0 ≤ kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) :=
    kernelG0_nonneg hh₂ (z 0) (z 1)
  have hg_lt : kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) < 1 :=
    kernelG0_lt_one_of_ne hγ₁ hh₁ hγ₂ hh₂ hne
  nlinarith

/-- Unconditional invertibility (`IsUnit`) of the $2 \times 2$ collocation matrix for any positive
parameters $\gamma_1, h_1, \gamma_2, h_2 > 0$ and any distinct nodes $z^0 \neq z^1$. -/
theorem isUnit_interpolationMatrix_two {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ z) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_interpolationMatrix_two_pos hγ₁ hh₁ hγ₂ hh₂ hne).ne'.isUnit

/-- Adjugate of `symmUnitDiag2 a`: $\mathrm{adj}\begin{pmatrix} 1 & a \\ a & 1 \end{pmatrix} =
\begin{pmatrix} 1 & -a \\ -a & 1 \end{pmatrix}$. -/
theorem adjugate_symmUnitDiag2 (a : ℝ) :
    (symmUnitDiag2 a).adjugate = symmUnitDiag2 (-a) := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Inverse of `symmUnitDiag2 a` whenever $\det(\mathrm{symmUnitDiag2}\, a) \neq 0$:
$$\begin{pmatrix} 1 & a \\ a & 1 \end{pmatrix}^{-1} = (1 - a^2)^{-1}
\begin{pmatrix} 1 & -a \\ -a & 1 \end{pmatrix}.$$ -/
theorem symmUnitDiag2_inv {a : ℝ} (hdet : (symmUnitDiag2 a).det ≠ 0) :
    (symmUnitDiag2 a)⁻¹ = ((symmUnitDiag2 a).det)⁻¹ • symmUnitDiag2 (-a) := by
  have hunit : IsUnit (symmUnitDiag2 a).det := hdet.isUnit
  have hmul : symmUnitDiag2 a *
      (((symmUnitDiag2 a).det)⁻¹ • symmUnitDiag2 (-a)) = 1 := by
    rw [← adjugate_symmUnitDiag2, Algebra.mul_smul_comm, Matrix.mul_adjugate,
      smul_smul, inv_mul_cancel₀ hunit.ne_zero, one_smul]
  rw [← one_mul (((symmUnitDiag2 a).det)⁻¹ • symmUnitDiag2 (-a)),
    ← Matrix.nonsing_inv_mul _ hunit, mul_assoc, hmul, mul_one]

/-- Closed-form $2 \times 2$ inverse matrix formula for `interpolationMatrix` when $\gamma_1, h_1,
\gamma_2, h_2 > 0$ and $z^0 \neq z^1$:
$$P^{-1} = (\det P)^{-1}
\begin{pmatrix} 1 & -G_0(z^0, z^1) \\ -G_0(z^0, z^1) & 1 \end{pmatrix}.$$ -/
theorem interpolationMatrix_two_inv {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ =
      ((interpolationMatrix γ₁ h₁ γ₂ h₂ z).det)⁻¹ •
        symmUnitDiag2 (-kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) := by
  have hdet : (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det ≠ 0 :=
    (det_interpolationMatrix_two_pos hγ₁ hh₁ hγ₂ hh₂ hne).ne'
  have heq : interpolationMatrix γ₁ h₁ γ₂ h₂ z =
      symmUnitDiag2 (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) :=
    interpolationMatrix_two_eq_symmUnitDiag2 hh₁.ne' hh₂.ne' z
  rw [heq] at hdet ⊢
  exact symmUnitDiag2_inv hdet

/-- Explicit $(0, 0)$ entry of $P^{-1}$ for $N = 2$: $(P^{-1})_{0 0} = 1 / \det P$. -/
theorem interpolationMatrix_two_inv_zero_zero {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ 0 0 =
      1 / (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det := by
  rw [interpolationMatrix_two_inv hγ₁ hh₁ hγ₂ hh₂ hne]
  simp [one_div]

/-- Explicit $(1, 1)$ entry of $P^{-1}$ for $N = 2$: $(P^{-1})_{1 1} = 1 / \det P$. -/
theorem interpolationMatrix_two_inv_one_one {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ 1 1 =
      1 / (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det := by
  rw [interpolationMatrix_two_inv hγ₁ hh₁ hγ₂ hh₂ hne]
  simp [one_div]

/-- Explicit $(0, 1)$ entry of $P^{-1}$ for $N = 2$:
$(P^{-1})_{0 1} = -G_0(z^0, z^1) / \det P$. -/
theorem interpolationMatrix_two_inv_zero_one {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ 0 1 =
      -kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) / (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det := by
  rw [interpolationMatrix_two_inv hγ₁ hh₁ hγ₂ hh₂ hne]
  simp [div_eq_inv_mul]

/-- Explicit $(1, 0)$ entry of $P^{-1}$ for $N = 2$:
$(P^{-1})_{1 0} = -G_0(z^0, z^1) / \det P$. -/
theorem interpolationMatrix_two_inv_one_zero {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ 1 0 =
      -kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) / (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det := by
  rw [interpolationMatrix_two_inv hγ₁ hh₁ hγ₂ hh₂ hne]
  simp [div_eq_inv_mul]

/-- Matrix-vector representation of the $i$-th coordinate column of `interpolationWeights` for
$N = 2$: $(w^0_i, w^1_i)^\top = P^{-1} (\mathrm{rhs}^0_i, \mathrm{rhs}^1_i)^\top$. -/
theorem interpolationWeights_two_col_eq_inv_mulVec {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z rhs : Fin 2 → Fin d → ℝ) (i : Fin d) :
    (fun j : Fin 2 ↦ interpolationWeights γ₁ h₁ γ₂ h₂ z rhs j i) =
      (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ *ᵥ (fun j : Fin 2 ↦ rhs j i) := by
  ext j
  exact interpolationWeights_apply γ₁ h₁ γ₂ h₂ z rhs j i

/-- Specialization of `interpolationWeights_two_col_eq_inv_mulVec` to trajectory velocity targets
$\mathrm{rhs}^j(t) = (y^{\mathrm{desi}, j})'(t)$ when $L = 0$:
$$(w^0_i(t), w^1_i(t))^\top = P(t)^{-1} \bigl((y^{\mathrm{desi}, 0}_i)'(t),
(y^{\mathrm{desi}, 1}_i)'(t)\bigr)^\top.$$ -/
theorem interpolationWeights_two_deriv_eq_inv_mulVec {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (yDesi : Fin 2 → ℝ → Fin d → ℝ) (t : ℝ) (i : Fin d) :
    (fun j : Fin 2 ↦
        interpolationWeights γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)
          (fun k ↦ deriv (yDesi k) t) j i) =
      (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t))⁻¹ *ᵥ
        (fun j : Fin 2 ↦ deriv (yDesi j) t i) :=
  interpolationWeights_two_col_eq_inv_mulVec γ₁ h₁ γ₂ h₂
    (fun k ↦ yDesi k t) (fun k ↦ deriv (yDesi k) t) i

/-- Closed-form formula for the first control weight $w^0_i$ when $N = 2$, $\gamma_1, h_1,
\gamma_2, h_2 > 0$, and $z^0 \neq z^1$:
$$w^0_i = \frac{\mathrm{rhs}^0_i - G_0(z^0, z^1)\, \mathrm{rhs}^1_i}{1 - G_0(z^0, z^1)^2}.$$ -/
theorem interpolationWeights_two_zero_apply {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) (rhs : Fin 2 → Fin d → ℝ) (i : Fin d) :
    interpolationWeights γ₁ h₁ γ₂ h₂ z rhs 0 i =
      (rhs 0 i - kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) * rhs 1 i) /
        (1 - (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) ^ 2) := by
  rw [interpolationWeights_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    interpolationMatrix_two_inv_zero_zero hγ₁ hh₁ hγ₂ hh₂ hne,
    interpolationMatrix_two_inv_zero_one hγ₁ hh₁ hγ₂ hh₂ hne,
    det_interpolationMatrix_two hh₁.ne' hh₂.ne']
  ring

/-- Closed-form formula for the second control weight $w^1_i$ when $N = 2$, $\gamma_1, h_1,
\gamma_2, h_2 > 0$, and $z^0 \neq z^1$:
$$w^1_i = \frac{-G_0(z^0, z^1)\, \mathrm{rhs}^0_i + \mathrm{rhs}^1_i}{1 - G_0(z^0, z^1)^2}.$$ -/
theorem interpolationWeights_two_one_apply {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {z : Fin 2 → Fin d → ℝ} (hne : z 0 ≠ z 1) (rhs : Fin 2 → Fin d → ℝ) (i : Fin d) :
    interpolationWeights γ₁ h₁ γ₂ h₂ z rhs 1 i =
      (-kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) * rhs 0 i + rhs 1 i) /
        (1 - (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) ^ 2) := by
  rw [interpolationWeights_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    interpolationMatrix_two_inv_one_zero hγ₁ hh₁ hγ₂ hh₂ hne,
    interpolationMatrix_two_inv_one_one hγ₁ hh₁ hγ₂ hh₂ hne,
    det_interpolationMatrix_two hh₁.ne' hh₂.ne']
  ring

/-- Explicit two-term expansion of `neuralInterpolant` for $N = 2$:
$$F(y) = G_0(y, z^0)\, w^0 + G_0(y, z^1)\, w^1.$$ -/
theorem neuralInterpolant_two {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin 2 → Fin d → ℝ) (y : Fin d → ℝ) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ z w y =
      kernelG0 γ₁ h₁ γ₂ h₂ y (z 0) • w 0 + kernelG0 γ₁ h₁ γ₂ h₂ y (z 1) • w 1 := by
  rw [neuralInterpolant_def, Fin.sum_univ_two]

/-! ### Part 3: Counter-moving planar ensemble example -/

/-- Desired planar trajectories for the counter-moving two-element ensemble:
$y^{\mathrm{desi}, 0}(t) = (y_0^0{}_0 + t, y_0^0{}_1)$ and
$y^{\mathrm{desi}, 1}(t) = (y_0^1{}_0 - t, y_0^1{}_1)$. -/
def counterMovingTraj (y₀ : Fin 2 → Fin 2 → ℝ) (j : Fin 2) (t : ℝ) (i : Fin 2) : ℝ :=
  if j = 0 then (if i = 0 then y₀ 0 0 + t else y₀ 0 1)
  else (if i = 0 then y₀ 1 0 - t else y₀ 1 1)

/-- Definitional unfolding of `counterMovingTraj`. -/
theorem counterMovingTraj_def (y₀ : Fin 2 → Fin 2 → ℝ) (j : Fin 2) (t : ℝ) (i : Fin 2) :
    counterMovingTraj y₀ j t i =
      if j = 0 then (if i = 0 then y₀ 0 0 + t else y₀ 0 1)
      else (if i = 0 then y₀ 1 0 - t else y₀ 1 1) :=
  rfl

@[simp, grind =]
theorem counterMovingTraj_zero_zero (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    counterMovingTraj y₀ 0 t 0 = y₀ 0 0 + t :=
  rfl

@[simp, grind =]
theorem counterMovingTraj_zero_one (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    counterMovingTraj y₀ 0 t 1 = y₀ 0 1 :=
  rfl

@[simp, grind =]
theorem counterMovingTraj_one_zero (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    counterMovingTraj y₀ 1 t 0 = y₀ 1 0 - t :=
  rfl

@[simp, grind =]
theorem counterMovingTraj_one_one (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    counterMovingTraj y₀ 1 t 1 = y₀ 1 1 :=
  rfl

/-- Initial-value property of `counterMovingTraj`: $y^{\mathrm{desi}, j}(0) = y_0^j$. -/
@[simp]
theorem counterMovingTraj_at_zero (y₀ : Fin 2 → Fin 2 → ℝ) (j : Fin 2) :
    counterMovingTraj y₀ j 0 = y₀ j := by
  ext i
  fin_cases j <;> fin_cases i <;> simp

/-- Constant velocity vectors of `counterMovingTraj`: $(1, 0)$ for $j = 0$ and $(-1, 0)$ for
$j = 1$. -/
def counterMovingDeriv (j : Fin 2) (i : Fin 2) : ℝ :=
  if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then -1 else 0)

/-- Definitional unfolding of `counterMovingDeriv`. -/
theorem counterMovingDeriv_def (j : Fin 2) (i : Fin 2) :
    counterMovingDeriv j i =
      if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then -1 else 0) :=
  rfl

@[simp, grind =]
theorem counterMovingDeriv_zero_zero : counterMovingDeriv 0 0 = 1 := rfl

@[simp, grind =]
theorem counterMovingDeriv_zero_one : counterMovingDeriv 0 1 = 0 := rfl

@[simp, grind =]
theorem counterMovingDeriv_one_zero : counterMovingDeriv 1 0 = -1 := rfl

@[simp, grind =]
theorem counterMovingDeriv_one_one : counterMovingDeriv 1 1 = 0 := rfl

/-- Time derivative of `counterMovingTraj y₀ j`: for every $j \in \mathrm{Fin}\, 2$ and
$t \in \mathbb{R}$, `HasDerivAt (counterMovingTraj y₀ j) (counterMovingDeriv j) t`. -/
theorem hasDerivAt_counterMovingTraj (y₀ : Fin 2 → Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    HasDerivAt (counterMovingTraj y₀ j) (counterMovingDeriv j) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases j <;> fin_cases i
  · simpa using (hasDerivAt_id t).const_add (y₀ 0 0)
  · simpa using hasDerivAt_const t (y₀ 0 1)
  · simpa using (hasDerivAt_id t).const_sub (y₀ 1 0)
  · simpa using hasDerivAt_const t (y₀ 1 1)

/-- Evaluation of `deriv (counterMovingTraj y₀ j) t`. -/
@[simp]
theorem deriv_counterMovingTraj (y₀ : Fin 2 → Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    deriv (counterMovingTraj y₀ j) t = counterMovingDeriv j :=
  (hasDerivAt_counterMovingTraj y₀ j t).deriv

/-- Unreduced rational formula for $w^0_0(t)$ in the counter-moving planar ensemble:
$$w^0_0(t) = \frac{1 + G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))}
{1 - G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))^2}.$$ -/
theorem counterMoving_weight_zero_zero_unreduced {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hne : counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 0 0 =
      (1 + kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) /
        (1 - (kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) ^ 2) := by
  rw [interpolationWeights_two_zero_apply hγ₁ hh₁ hγ₂ hh₂ hne]
  simp only [counterMovingDeriv_zero_zero, counterMovingDeriv_one_zero]
  ring

/-- Simplified rational formula for $w^0_0(t)$ in the counter-moving planar ensemble:
$$w^0_0(t) = \frac{1}{1 - G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))}.$$ -/
theorem counterMoving_weight_zero_zero {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hne : counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 0 0 =
      1 / (1 - kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) := by
  rw [counterMoving_weight_zero_zero_unreduced hγ₁ hh₁ hγ₂ hh₂ hne]
  set g := kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)
  have hg_nonneg : 0 ≤ g := kernelG0_nonneg hh₂ _ _
  have hg_lt : g < 1 := kernelG0_lt_one_of_ne hγ₁ hh₁ hγ₂ hh₂ hne
  have h1_add_ne : 1 + g ≠ 0 := by linarith
  have h1_sub_ne : 1 - g ≠ 0 := by linarith
  have hfac : 1 - g ^ 2 = (1 - g) * (1 + g) := by ring
  rw [hfac]
  field_simp [h1_add_ne, h1_sub_ne]

/-- Vanishing vertical control component $w^0_1(t) = 0$ in the counter-moving planar ensemble. -/
theorem counterMoving_weight_zero_one (γ₁ h₁ γ₂ h₂ : ℝ) (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 0 1 =
      0 := by
  simp [interpolationWeights_apply, Matrix.mulVec, dotProduct]

/-- Unreduced rational formula for $w^1_0(t)$ in the counter-moving planar ensemble:
$$w^1_0(t) = -\frac{1 + G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))}
{1 - G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))^2}.$$ -/
theorem counterMoving_weight_one_zero_unreduced {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hne : counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 1 0 =
      -(1 + kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) /
        (1 - (kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) ^ 2) := by
  rw [interpolationWeights_two_one_apply hγ₁ hh₁ hγ₂ hh₂ hne]
  simp only [counterMovingDeriv_zero_zero, counterMovingDeriv_one_zero]
  ring

/-- Simplified rational formula for $w^1_0(t)$ in the counter-moving planar ensemble:
$$w^1_0(t) = -\frac{1}{1 - G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))}.$$ -/
theorem counterMoving_weight_one_zero {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hne : counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 1 0 =
      -1 / (1 - kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) := by
  rw [counterMoving_weight_one_zero_unreduced hγ₁ hh₁ hγ₂ hh₂ hne]
  set g := kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)
  have hg_nonneg : 0 ≤ g := kernelG0_nonneg hh₂ _ _
  have hg_lt : g < 1 := kernelG0_lt_one_of_ne hγ₁ hh₁ hγ₂ hh₂ hne
  have h1_add_ne : 1 + g ≠ 0 := by linarith
  have h1_sub_ne : 1 - g ≠ 0 := by linarith
  have hfac : 1 - g ^ 2 = (1 - g) * (1 + g) := by ring
  rw [hfac]
  field_simp [h1_add_ne, h1_sub_ne]

/-- Vanishing vertical control component $w^1_1(t) = 0$ in the counter-moving planar ensemble. -/
theorem counterMoving_weight_one_one (γ₁ h₁ γ₂ h₂ : ℝ) (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv 1 1 =
      0 := by
  simp [interpolationWeights_apply, Matrix.mulVec, dotProduct]

/-- Closed-form horizontal component $F_0(t, y)$ of the neural vector field for the counter-moving
planar ensemble:
$$F_0(t, y) = \frac{G_0(y, y^{\mathrm{desi}, 0}(t)) - G_0(y, y^{\mathrm{desi}, 1}(t))}
{1 - G_0(y^{\mathrm{desi}, 0}(t), y^{\mathrm{desi}, 1}(t))}.$$ -/
theorem counterMoving_interpolant_zero {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hne : counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) (y : Fin 2 → ℝ) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t)
        (interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv)
        y 0 =
      (kernelG0 γ₁ h₁ γ₂ h₂ y (counterMovingTraj y₀ 0 t) -
          kernelG0 γ₁ h₁ γ₂ h₂ y (counterMovingTraj y₀ 1 t)) /
        (1 - kernelG0 γ₁ h₁ γ₂ h₂ (counterMovingTraj y₀ 0 t) (counterMovingTraj y₀ 1 t)) := by
  rw [neuralInterpolant_apply, Fin.sum_univ_two,
    counterMoving_weight_zero_zero hγ₁ hh₁ hγ₂ hh₂ hne,
    counterMoving_weight_one_zero hγ₁ hh₁ hγ₂ hh₂ hne]
  ring

/-- Vanishing vertical component $F_1(t, y) = 0$ of the neural vector field for the counter-moving
planar ensemble. -/
theorem counterMoving_interpolant_one (γ₁ h₁ γ₂ h₂ : ℝ)
    (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) (y : Fin 2 → ℝ) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t)
        (interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ counterMovingTraj y₀ j t) counterMovingDeriv)
        y 1 = 0 := by
  rw [neuralInterpolant_apply, Fin.sum_univ_two,
    counterMoving_weight_zero_one, counterMoving_weight_one_one]
  ring

/-- Exact neural ODE tracking for the counter-moving planar ensemble: for any positive parameters
$\gamma_1, h_1, \gamma_2, h_2 > 0$, if $y^{\mathrm{desi}, 0}(t) \neq y^{\mathrm{desi}, 1}(t)$ for
all $t \in [0, T]$, then both trajectories solve $y'(t) = F(t, y(t))$ (`IsNeuralODESolution 0 F T`)
on $[0, T]$. -/
theorem isNeuralODESolution_counterMovingTraj {γ₁ h₁ γ₂ h₂ T : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {y₀ : Fin 2 → Fin 2 → ℝ}
    (hdisj : ∀ t ∈ Set.Icc 0 T, counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t)
    (j : Fin 2) :
    IsNeuralODESolution 0
      (fun t y ↦ neuralInterpolant γ₁ h₁ γ₂ h₂ (fun k ↦ counterMovingTraj y₀ k t)
        (interpolationWeights γ₁ h₁ γ₂ h₂ (fun k ↦ counterMovingTraj y₀ k t) counterMovingDeriv)
        y)
      T (counterMovingTraj y₀ j) := by
  rw [isNeuralODESolution_iff]
  intro t ht
  have hunit : IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ counterMovingTraj y₀ k t)) :=
    isUnit_interpolationMatrix_two hγ₁ hh₁ hγ₂ hh₂ (hdisj t ht)
  have hinterp :
      neuralInterpolant γ₁ h₁ γ₂ h₂ (fun k ↦ counterMovingTraj y₀ k t)
        (interpolationWeights γ₁ h₁ γ₂ h₂ (fun k ↦ counterMovingTraj y₀ k t) counterMovingDeriv)
        (counterMovingTraj y₀ j t) = counterMovingDeriv j :=
    neuralInterpolant_interpolationWeights_of_isUnit hunit counterMovingDeriv j
  rw [LinearMap.zero_apply, zero_add, hinterp]
  exact (hasDerivAt_counterMovingTraj y₀ j t).hasDerivWithinAt

/-- Exact collision characterization for `counterMovingTraj`: $y^{\mathrm{desi}, 0}(t) \neq
y^{\mathrm{desi}, 1}(t)$ if and only if either $y_0^0{}_0 + 2 t \neq y_0^1{}_0$ or
$y_0^0{}_1 \neq y_0^1{}_1$. -/
theorem counterMovingTraj_ne_iff (y₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) :
    counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t ↔
      y₀ 0 0 + 2 * t ≠ y₀ 1 0 ∨ y₀ 0 1 ≠ y₀ 1 1 := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext i
    fin_cases i
    · change counterMovingTraj y₀ 0 t 0 = counterMovingTraj y₀ 1 t 0
      rw [counterMovingTraj_zero_zero, counterMovingTraj_one_zero]
      linarith [h.1]
    · change counterMovingTraj y₀ 0 t 1 = counterMovingTraj y₀ 1 t 1
      rw [counterMovingTraj_zero_one, counterMovingTraj_one_one, h.2]
  · intro h heq
    rcases h with h0 | h1
    · have hc0 := congr_fun heq 0
      simp only [counterMovingTraj_zero_zero, counterMovingTraj_one_zero] at hc0
      exact h0 (by linarith)
    · have hc1 := congr_fun heq 1
      simp only [counterMovingTraj_zero_one, counterMovingTraj_one_one] at hc1
      exact h1 hc1

/-- Sufficient global non-collision condition: if the initial vertical coordinates differ
($y_0^0{}_1 \neq y_0^1{}_1$), then `counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t` holds for
every $t \in \mathbb{R}$. -/
theorem counterMovingTraj_ne_of_snd_ne {y₀ : Fin 2 → Fin 2 → ℝ} (hy : y₀ 0 1 ≠ y₀ 1 1) (t : ℝ) :
    counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t :=
  (counterMovingTraj_ne_iff y₀ t).mpr (Or.inr hy)

/-- Concrete initial configuration $y_0^0 = (0, 0)$, $y_0^1 = (0, 1)$ in $\mathrm{Fin}\, 2 \to
\mathbb{R}$ for the counter-moving planar ensemble. -/
def counterMovingWitnessInit : Fin 2 → Fin 2 → ℝ :=
  fun j i ↦ if j = 1 ∧ i = 1 then 1 else 0

/-- Concrete intended-domain non-vacuity witness for the counter-moving planar ensemble on $[0, 1]$
with unit kernel parameters $\gamma_1 = h_1 = \gamma_2 = h_2 = 1$: the trajectories starting from
$(0, 0)$ and $(0, 1)$ remain distinct at all $t \in \mathbb{R}$, steer $(0, 0) \mapsto (1, 0)$ and
$(0, 1) \mapsto (-1, 1)$ at $T = 1$, and jointly satisfy `IsNeuralODESolution 0 F 1` with $F$
realized by `depth2InterpolantArch`. -/
theorem exists_counterMoving_planar_witness :
    ∃ (y₀ : Fin 2 → Fin 2 → ℝ) (F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      y₀ 0 ≠ y₀ 1 ∧
      (∀ t : ℝ, counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t) ∧
      counterMovingTraj y₀ 0 1 = ![1, 0] ∧
      counterMovingTraj y₀ 1 1 = ![-1, 1] ∧
      (∀ t y, F t y =
        (depth2InterpolantArch 1 1 1 1 (fun k ↦ counterMovingTraj y₀ k t)
          (interpolationWeights 1 1 1 1 (fun k ↦ counterMovingTraj y₀ k t)
            counterMovingDeriv)).eval Real.tanh y) ∧
      (∀ j : Fin 2, IsNeuralODESolution 0 F 1 (counterMovingTraj y₀ j)) := by
  let y₀ := counterMovingWitnessInit
  let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y ↦
    neuralInterpolant 1 1 1 1 (fun k ↦ counterMovingTraj y₀ k t)
      (interpolationWeights 1 1 1 1 (fun k ↦ counterMovingTraj y₀ k t) counterMovingDeriv) y
  have hy_snd : y₀ 0 1 ≠ y₀ 1 1 := by
    simp [y₀, counterMovingWitnessInit]
  have hne_all : ∀ t : ℝ, counterMovingTraj y₀ 0 t ≠ counterMovingTraj y₀ 1 t :=
    counterMovingTraj_ne_of_snd_ne hy_snd
  have hy0_ne : y₀ 0 ≠ y₀ 1 := by
    simpa using hne_all 0
  have hT0 : counterMovingTraj y₀ 0 1 = ![1, 0] := by
    ext i
    fin_cases i <;> simp [y₀, counterMovingWitnessInit]
  have hT1 : counterMovingTraj y₀ 1 1 = ![-1, 1] := by
    ext i
    fin_cases i <;> simp [y₀, counterMovingWitnessInit]
  refine ⟨y₀, F, hy0_ne, hne_all, hT0, hT1, ?_, ?_⟩
  · intro t y
    exact (depth2InterpolantArch_eval 1 1 1 1 _ _ y).symm
  · intro j
    exact isNeuralODESolution_counterMovingTraj zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (fun t _ ↦ hne_all t) j

/-! ### Part 4: $N = 3$ collocation matrix, determinant, inverse, and Neumann preconditioner -/

/-- Symmetric $3 \times 3$ matrix with unit diagonal and off-diagonal entries $a, b, c$:
$$\begin{pmatrix} 1 & a & b \\ a & 1 & c \\ b & c & 1 \end{pmatrix},$$
constructed via `Matrix.of`. -/
def symmUnitDiag3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1
    | 0, 1 => a
    | 0, 2 => b
    | 1, 0 => a
    | 1, 1 => 1
    | 1, 2 => c
    | 2, 0 => b
    | 2, 1 => c
    | 2, 2 => 1

/-- Definitional unfolding of `symmUnitDiag3`. -/
theorem symmUnitDiag3_def (a b c : ℝ) :
    symmUnitDiag3 a b c =
      Matrix.of fun k j ↦
        match k, j with
        | 0, 0 => 1
        | 0, 1 => a
        | 0, 2 => b
        | 1, 0 => a
        | 1, 1 => 1
        | 1, 2 => c
        | 2, 0 => b
        | 2, 1 => c
        | 2, 2 => 1 :=
  rfl

@[simp, grind =] theorem symmUnitDiag3_zero_zero (a b c : ℝ) : symmUnitDiag3 a b c 0 0 = 1 := rfl
@[simp, grind =] theorem symmUnitDiag3_zero_one (a b c : ℝ) : symmUnitDiag3 a b c 0 1 = a := rfl
@[simp, grind =] theorem symmUnitDiag3_zero_two (a b c : ℝ) : symmUnitDiag3 a b c 0 2 = b := rfl
@[simp, grind =] theorem symmUnitDiag3_one_zero (a b c : ℝ) : symmUnitDiag3 a b c 1 0 = a := rfl
@[simp, grind =] theorem symmUnitDiag3_one_one (a b c : ℝ) : symmUnitDiag3 a b c 1 1 = 1 := rfl
@[simp, grind =] theorem symmUnitDiag3_one_two (a b c : ℝ) : symmUnitDiag3 a b c 1 2 = c := rfl
@[simp, grind =] theorem symmUnitDiag3_two_zero (a b c : ℝ) : symmUnitDiag3 a b c 2 0 = b := rfl
@[simp, grind =] theorem symmUnitDiag3_two_one (a b c : ℝ) : symmUnitDiag3 a b c 2 1 = c := rfl
@[simp, grind =] theorem symmUnitDiag3_two_two (a b c : ℝ) : symmUnitDiag3 a b c 2 2 = 1 := rfl

/-- For $N = 3$ and $h_1, h_2 \neq 0$, the collocation matrix `interpolationMatrix` equals
`symmUnitDiag3 (G_0(z^0, z^1)) (G_0(z^0, z^2)) (G_0(z^1, z^2))`. -/
theorem interpolationMatrix_three_eq_symmUnitDiag3 {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 3 → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z =
      symmUnitDiag3
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1))
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 2))
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 1) (z 2)) := by
  ext k j
  fin_cases k <;> fin_cases j
  · simp [kernelG0_self hh₁ hh₂]
  · simp
  · simp
  · simpa using kernelG0_comm γ₁ h₁ γ₂ h₂ (z 1) (z 0)
  · simp [kernelG0_self hh₁ hh₂]
  · simp
  · simpa using kernelG0_comm γ₁ h₁ γ₂ h₂ (z 2) (z 0)
  · simpa using kernelG0_comm γ₁ h₁ γ₂ h₂ (z 2) (z 1)
  · simp [kernelG0_self hh₁ hh₂]

/-- Exact $3 \times 3$ determinant formula for `symmUnitDiag3 a b c`:
$$\det \begin{pmatrix} 1 & a & b \\ a & 1 & c \\ b & c & 1 \end{pmatrix}
= 1 + 2 a b c - (a^2 + b^2 + c^2).$$ -/
@[simp]
theorem det_symmUnitDiag3 (a b c : ℝ) :
    (symmUnitDiag3 a b c).det = 1 + 2 * (a * b * c) - (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [symmUnitDiag3_zero_zero, symmUnitDiag3_zero_one, symmUnitDiag3_zero_two,
    symmUnitDiag3_one_zero, symmUnitDiag3_one_one, symmUnitDiag3_one_two,
    symmUnitDiag3_two_zero, symmUnitDiag3_two_one, symmUnitDiag3_two_two]
  ring

/-- Exact $3 \times 3$ determinant formula for `interpolationMatrix` when $h_1, h_2 \neq 0$:
$$\det P = 1 + 2 G_0(z^0, z^1) G_0(z^0, z^2) G_0(z^1, z^2)
- \bigl(G_0(z^0, z^1)^2 + G_0(z^0, z^2)^2 + G_0(z^1, z^2)^2\bigr).$$ -/
theorem det_interpolationMatrix_three {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin 3 → Fin d → ℝ) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det =
      1 + 2 * (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1) *
          kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 2) *
          kernelG0 γ₁ h₁ γ₂ h₂ (z 1) (z 2)) -
        ((kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1)) ^ 2 +
          (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 2)) ^ 2 +
          (kernelG0 γ₁ h₁ γ₂ h₂ (z 1) (z 2)) ^ 2) := by
  rw [interpolationMatrix_three_eq_symmUnitDiag3 hh₁ hh₂, det_symmUnitDiag3]

/-- Symmetric $3 \times 3$ cofactor/adjugate matrix associated with `symmUnitDiag3 a b c`:
$$\begin{pmatrix}
1 - c^2 & -a + b c & -b + a c \\
-a + b c & 1 - b^2 & -c + a b \\
-b + a c & -c + a b & 1 - a^2
\end{pmatrix},$$
constructed via `Matrix.of`. -/
def symmUnitDiag3Cofactor (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1 - c ^ 2
    | 0, 1 => -a + b * c
    | 0, 2 => -b + a * c
    | 1, 0 => -a + b * c
    | 1, 1 => 1 - b ^ 2
    | 1, 2 => -c + a * b
    | 2, 0 => -b + a * c
    | 2, 1 => -c + a * b
    | 2, 2 => 1 - a ^ 2

/-- Definitional unfolding of `symmUnitDiag3Cofactor`. -/
theorem symmUnitDiag3Cofactor_def (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c =
      Matrix.of fun k j ↦
        match k, j with
        | 0, 0 => 1 - c ^ 2
        | 0, 1 => -a + b * c
        | 0, 2 => -b + a * c
        | 1, 0 => -a + b * c
        | 1, 1 => 1 - b ^ 2
        | 1, 2 => -c + a * b
        | 2, 0 => -b + a * c
        | 2, 1 => -c + a * b
        | 2, 2 => 1 - a ^ 2 :=
  rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_zero_zero (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 0 0 = 1 - c ^ 2 := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_zero_one (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 0 1 = -a + b * c := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_zero_two (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 0 2 = -b + a * c := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_one_zero (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 1 0 = -a + b * c := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_one_one (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 1 1 = 1 - b ^ 2 := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_one_two (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 1 2 = -c + a * b := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_two_zero (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 2 0 = -b + a * c := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_two_one (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 2 1 = -c + a * b := rfl

@[simp, grind =]
theorem symmUnitDiag3Cofactor_two_two (a b c : ℝ) :
    symmUnitDiag3Cofactor a b c 2 2 = 1 - a ^ 2 := rfl

/-- Exact adjugate formula for `symmUnitDiag3 a b c`:
`(symmUnitDiag3 a b c).adjugate = symmUnitDiag3Cofactor a b c`. -/
theorem adjugate_symmUnitDiag3 (a b c : ℝ) :
    (symmUnitDiag3 a b c).adjugate = symmUnitDiag3Cofactor a b c := by
  ext k j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three] <;> ring

/-- Exact $3 \times 3$ inverse formula for `symmUnitDiag3 a b c` whenever its determinant is
nonzero:
$$(\mathrm{symmUnitDiag3}\, a\, b\, c)^{-1}
= \bigl(\det(\mathrm{symmUnitDiag3}\, a\, b\, c)\bigr)^{-1} \cdot
\mathrm{symmUnitDiag3Cofactor}\, a\, b\, c.$$ -/
theorem symmUnitDiag3_inv {a b c : ℝ} (hdet : (symmUnitDiag3 a b c).det ≠ 0) :
    (symmUnitDiag3 a b c)⁻¹ =
      ((symmUnitDiag3 a b c).det)⁻¹ • symmUnitDiag3Cofactor a b c := by
  have hunit : IsUnit (symmUnitDiag3 a b c).det := hdet.isUnit
  have hmul : symmUnitDiag3 a b c *
      (((symmUnitDiag3 a b c).det)⁻¹ • symmUnitDiag3Cofactor a b c) = 1 := by
    rw [← adjugate_symmUnitDiag3, Algebra.mul_smul_comm, Matrix.mul_adjugate,
      smul_smul, inv_mul_cancel₀ hunit.ne_zero, one_smul]
  rw [← one_mul (((symmUnitDiag3 a b c).det)⁻¹ • symmUnitDiag3Cofactor a b c),
    ← Matrix.nonsing_inv_mul _ hunit, mul_assoc, hmul, mul_one]

/-- Exact $3 \times 3$ cofactor inverse formula for `interpolationMatrix` whenever $h_1, h_2 \neq 0$
and $\det P \neq 0$. -/
theorem interpolationMatrix_three_inv {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) {z : Fin 3 → Fin d → ℝ}
    (hdet : (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det ≠ 0) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ =
      ((interpolationMatrix γ₁ h₁ γ₂ h₂ z).det)⁻¹ •
        symmUnitDiag3Cofactor
          (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1))
          (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 2))
          (kernelG0 γ₁ h₁ γ₂ h₂ (z 1) (z 2)) := by
  have heq : interpolationMatrix γ₁ h₁ γ₂ h₂ z =
      symmUnitDiag3
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 1))
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 0) (z 2))
        (kernelG0 γ₁ h₁ γ₂ h₂ (z 1) (z 2)) :=
    interpolationMatrix_three_eq_symmUnitDiag3 hh₁ hh₂ z
  rw [heq] at hdet ⊢
  exact symmUnitDiag3_inv hdet

/-- General $N \times N$ first-order Neumann preconditioner $M = 2 I - P$ approximating $P^{-1}$
for matrices $P$ close to the identity. -/
def neumannPreconditioner {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - P

/-- Definitional unfolding of `neumannPreconditioner`. -/
theorem neumannPreconditioner_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    neumannPreconditioner P = (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - P :=
  rfl

/-- Entrywise evaluation of `neumannPreconditioner P`. -/
theorem neumannPreconditioner_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    neumannPreconditioner P i j =
      2 * (1 : Matrix (Fin N) (Fin N) ℝ) i j - P i j := by
  simp [neumannPreconditioner_def]

/-- Diagonal entry of `neumannPreconditioner P`: $(2 I - P)_{i i} = 2 - P_{i i}$. -/
@[simp, grind =]
theorem neumannPreconditioner_diag {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    neumannPreconditioner P i i = 2 - P i i := by
  rw [neumannPreconditioner_apply, Matrix.one_apply_eq, mul_one]

/-- Whenever $P_{i i} = 1$, the $i$-th diagonal entry of `neumannPreconditioner P` equals $1$. -/
theorem neumannPreconditioner_diag_of_eq_one {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    {i : Fin N} (hi : P i i = 1) :
    neumannPreconditioner P i i = 1 := by
  rw [neumannPreconditioner_diag, hi]
  norm_num

/-- Every off-diagonal entry ($i \neq j$) of `neumannPreconditioner P` equals $-P_{i j}$. -/
@[simp, grind =]
theorem neumannPreconditioner_offDiag {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    neumannPreconditioner P i j = -P i j := by
  rw [neumannPreconditioner_apply, Matrix.one_apply_ne hij, mul_zero, zero_sub]

/-- For $N = 3$, `neumannPreconditioner (symmUnitDiag3 a b c)` reproduces
`symmUnitDiag3 (-a) (-b) (-c)`. -/
@[simp]
theorem neumannPreconditioner_symmUnitDiag3 (a b c : ℝ) :
    neumannPreconditioner (symmUnitDiag3 a b c) = symmUnitDiag3 (-a) (-b) (-c) := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp <;> norm_num

/-- Explicit $3 \times 3$ product matrix for $M P$ where $P = \mathrm{symmUnitDiag3}\, a\, b\, c$
and $M = \mathrm{neumannPreconditioner}\, P$:
$$\begin{pmatrix}
1 - a^2 - b^2 & -b c & -c a \\
-b c & 1 - a^2 - c^2 & -a b \\
-a c & -a b & 1 - b^2 - c^2
\end{pmatrix},$$
constructed via `Matrix.of`. -/
def symmUnitDiag3NeumannProd (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦
    match k, j with
    | 0, 0 => 1 - a ^ 2 - b ^ 2
    | 0, 1 => -b * c
    | 0, 2 => -c * a
    | 1, 0 => -b * c
    | 1, 1 => 1 - a ^ 2 - c ^ 2
    | 1, 2 => -a * b
    | 2, 0 => -a * c
    | 2, 1 => -a * b
    | 2, 2 => 1 - b ^ 2 - c ^ 2

/-- Definitional unfolding of `symmUnitDiag3NeumannProd`. -/
theorem symmUnitDiag3NeumannProd_def (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c =
      Matrix.of fun k j ↦
        match k, j with
        | 0, 0 => 1 - a ^ 2 - b ^ 2
        | 0, 1 => -b * c
        | 0, 2 => -c * a
        | 1, 0 => -b * c
        | 1, 1 => 1 - a ^ 2 - c ^ 2
        | 1, 2 => -a * b
        | 2, 0 => -a * c
        | 2, 1 => -a * b
        | 2, 2 => 1 - b ^ 2 - c ^ 2 :=
  rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_zero_zero (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 0 0 = 1 - a ^ 2 - b ^ 2 := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_zero_one (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 0 1 = -b * c := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_zero_two (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 0 2 = -c * a := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_one_zero (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 1 0 = -b * c := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_one_one (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 1 1 = 1 - a ^ 2 - c ^ 2 := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_one_two (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 1 2 = -a * b := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_two_zero (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 2 0 = -a * c := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_two_one (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 2 1 = -a * b := rfl

@[simp, grind =]
theorem symmUnitDiag3NeumannProd_two_two (a b c : ℝ) :
    symmUnitDiag3NeumannProd a b c 2 2 = 1 - b ^ 2 - c ^ 2 := rfl

/-- Exact $3 \times 3$ Neumann preconditioned product formula:
$$\mathrm{neumannPreconditioner}(\mathrm{symmUnitDiag3}\, a\, b\, c) \cdot
\mathrm{symmUnitDiag3}\, a\, b\, c = \mathrm{symmUnitDiag3NeumannProd}\, a\, b\, c.$$ -/
theorem neumannPreconditioner_mul_symmUnitDiag3 (a b c : ℝ) :
    neumannPreconditioner (symmUnitDiag3 a b c) * symmUnitDiag3 a b c =
      symmUnitDiag3NeumannProd a b c := by
  rw [neumannPreconditioner_symmUnitDiag3]
  ext k j
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact higher-dimensional algebraic residual identity for the first-order Neumann preconditioner:
for every $N \in \mathbb{N}$ and $P \in \mathrm{Matrix}\, (\mathrm{Fin}\, N)\, (\mathrm{Fin}\, N)\,
\mathbb{R}$,
$$I - (2 I - P) P = (P - I)^2.$$ -/
theorem one_sub_neumannPreconditioner_mul {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    (1 : Matrix (Fin N) (Fin N) ℝ) - neumannPreconditioner P * P = (P - 1) ^ 2 := by
  rw [neumannPreconditioner_def, sub_mul, smul_mul_assoc, one_mul, sq, sub_mul, mul_sub,
    one_mul, mul_one, two_smul]
  abel

/-- Equivalent residual form $(2 I - P) P - I = -(P - I)^2$ for every $N \in \mathbb{N}$ and
$P \in \mathrm{Matrix}\, (\mathrm{Fin}\, N)\, (\mathrm{Fin}\, N)\, \mathbb{R}$. -/
theorem neumannPreconditioner_mul_sub_one {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    neumannPreconditioner P * P - 1 = -((P - 1) ^ 2) := by
  rw [← neg_sub, one_sub_neumannPreconditioner_mul]

/-- Sharp entrywise quadratic-closeness bound for $N \ge 1$: if $P$ has unit diagonal ($P_{i i} =
1$) and off-diagonal entries bounded by $|P_{i j}| \le \delta$ ($\delta \ge 0$), then for all
$i, j \in \mathrm{Fin}\, N$,
$$|(M P - I)_{i j}| \le (N - 1) \delta^2.$$ -/
theorem abs_neumannPreconditioner_mul_sub_one_le_pred {N : ℕ} (hN : 1 ≤ N)
    {P : Matrix (Fin N) (Fin N) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ i : Fin N, P i i = 1)
    (hoff : ∀ i j : Fin N, i ≠ j → |P i j| ≤ δ) (i j : Fin N) :
    |(neumannPreconditioner P * P - 1) i j| ≤ ((N : ℝ) - 1) * δ ^ 2 := by
  let Q : Matrix (Fin N) (Fin N) ℝ := P - 1
  have hQ_diag : ∀ k : Fin N, Q k k = 0 := by
    intro k
    simp [Q, hdiag k]
  have hQ_le : ∀ r s : Fin N, |Q r s| ≤ δ := by
    intro r s
    rcases eq_or_ne r s with rfl | hrs
    · rw [hQ_diag r, abs_zero]
      exact hδ
    · simpa [Q, Matrix.one_apply_ne hrs] using hoff r s hrs
  rw [neumannPreconditioner_mul_sub_one, Matrix.neg_apply, abs_neg]
  change |(Q ^ 2) i j| ≤ ((N : ℝ) - 1) * δ ^ 2
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hQ_diag i, zero_mul, zero_add]
  calc
    |∑ k ∈ Finset.univ.erase i, Q i k * Q k j|
      ≤ ∑ k ∈ Finset.univ.erase i, |Q i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.univ.erase i, δ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, sq]
        exact mul_le_mul (hQ_le i k) (hQ_le k j) (abs_nonneg _) hδ
    _ = ((N : ℝ) - 1) * δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

/-- Uniform entrywise quadratic-closeness bound valid for all $N \in \mathbb{N}$: if $P$ has unit
diagonal ($P_{i i} = 1$) and off-diagonal entries bounded by $|P_{i j}| \le \delta$ ($\delta \ge
0$), then $|(M P - I)_{i j}| \le N \delta^2$ for all $i, j \in \mathrm{Fin}\, N$. -/
theorem abs_neumannPreconditioner_mul_sub_one_le {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ i : Fin N, P i i = 1)
    (hoff : ∀ i j : Fin N, i ≠ j → |P i j| ≤ δ) (i j : Fin N) :
    |(neumannPreconditioner P * P - 1) i j| ≤ (N : ℝ) * δ ^ 2 := by
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt i.pos
  refine (abs_neumannPreconditioner_mul_sub_one_le_pred hN1 hδ hdiag hoff i j).trans ?_
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

end Papers.arxiv_2607_21112
