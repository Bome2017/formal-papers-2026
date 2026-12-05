module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Frenet Frame, Arclength Calculus, and Closed-Loop Reconstruction

This module formalizes the planar Frenet frame, material-to-arclength differential operators,
curve reconstruction from intrinsic stretch and curvature, global closure and turning-number
constraints, and global concentration integrals for a closed planar elastic filament from H. Wang,
R. Adhikari, and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed Elastic
Curve: Free Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».unitTangentVec`, `Papers.«arxiv-2602.22977».unitNormalVec`,
  `Papers.«arxiv-2602.22977».rot90`: the planar Frenet frame vectors
  $\mathbf{T}(\theta) = (\cos\theta, \sin\theta)$ and
  $\mathbf{N}(\theta) = (-\sin\theta, \cos\theta)$ in `EuclideanSpace ℝ (Fin 2)`, together with
  counterclockwise $90^\circ$ rotation, orthonormality, Frenet decomposition, Parseval identity,
  $2\pi\mathbb{Z}$-periodicity, continuity, $C^n$ smoothness, and angle derivatives.
* `Papers.«arxiv-2602.22977».curveStretch`, `Papers.«arxiv-2602.22977».curveMetric`,
  `Papers.«arxiv-2602.22977».metricFactor`, `Papers.«arxiv-2602.22977».loopLength`,
  `Papers.«arxiv-2602.22977».arcDeriv`, `Papers.«arxiv-2602.22977».arcDeriv2`,
  `Papers.«arxiv-2602.22977».arcDerivVec`: embedding stretch $h = |\partial_\sigma \mathbf{x}|$,
  metric $g = h^2$, loop length $L = \int_0^{2\pi} h\,d\sigma$, scalar and vector arclength
  derivative operators $\partial_s = h^{-1}\partial_\sigma$, scaling/periodicity/variational
  lemmas, and the planar Frenet-Serret relations $\partial_s \mathbf{T} = \kappa \mathbf{N}$ and
  $\partial_s \mathbf{N} = -\kappa \mathbf{T}$.
* `Papers.«arxiv-2602.22977».reconstructAngle`, `Papers.«arxiv-2602.22977».reconstructCurve`,
  `Papers.«arxiv-2602.22977».closureVector`, `Papers.«arxiv-2602.22977».IsClosedLoop`,
  `Papers.«arxiv-2602.22977».totalTurning`, `Papers.«arxiv-2602.22977».HasTurningNumber`,
  `Papers.«arxiv-2602.22977».totalConcentration`,
  `Papers.«arxiv-2602.22977».dimensionlessCoverage`: curve reconstruction from stretch and
  curvature, global loop closure, integer turning number, conserved total concentration,
  dimensionless coverage, and the circular loop benchmark.

## Source correspondence

* Section II.B (`sec: kinematics`, `sec: recon`, lines 131–232; Figure 2, `fig:curve-mapping`,
  `figures/curve_mapping.tex`; `eq: theta`, `eq:reconstruction`, `eq:closure`, `eq: turning`):
  parametrization, stretch $h = |\partial_\sigma \mathbf{x}|$, metric $g = h^2$, loop length $L$,
  arclength derivative $\partial_s = h^{-1}\partial_\sigma$, Frenet-Serret equations, curve
  reconstruction, geometric closure constraint, and topological turning number constraint.
* Section II.C (`sec: fieldcurve`, lines 259–266; `eq:c_total_nd`) and Appendix B (`eq:mass_nd`,
  line 1114): global total concentration $C_0$ and dimensionless coverage $C$.
* Section II.E (`sec: nondim`, lines 442–455; `eq:reconstruction_sigma`, line 454):
  material-coordinate curve reconstruction
  $\mathbf{x}(\sigma) = \mathbf{x}_0 + \int_0^\sigma h(s)\mathbf{T}(\theta(s))\,ds$.
* Appendix A.1 (`secapp: variation`, lines 784–794): Frenet frame equations
  $\partial_s \mathbf{T} = \kappa \mathbf{N}$ and $\partial_s \mathbf{N} = -\kappa \mathbf{T}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

/-! ### Section 1: Planar Frenet Frame and 90-Degree Rotation -/

private noncomputable def stdBasisZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def stdBasisOne : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- The planar unit tangent vector $\mathbf{T}(\theta) = (\cos\theta, \sin\theta)$ in
$\mathbb{R}^2$ associated with tangent angle $\theta$. -/
noncomputable def unitTangentVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- The planar inward unit normal vector $\mathbf{N}(\theta) = (-\sin\theta, \cos\theta)$ in
$\mathbb{R}^2$ obtained by rotating the unit tangent vector counterclockwise by $\pi / 2$. -/
noncomputable def unitNormalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- The counterclockwise $90^\circ$ linear rotation $(x, y) \mapsto (-y, x)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  map_add' u v := by
    ext i; fin_cases i <;> simp
    ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp

/-- Coordinate `0` of `unitTangentVec θ` equals $\cos\theta$. -/
@[simp, grind =]
theorem unitTangentVec_apply_zero (θ : ℝ) : unitTangentVec θ 0 = Real.cos θ := by rfl

/-- Coordinate `1` of `unitTangentVec θ` equals $\sin\theta$. -/
@[simp, grind =]
theorem unitTangentVec_apply_one (θ : ℝ) : unitTangentVec θ 1 = Real.sin θ := by rfl

/-- Coordinate `0` of `unitNormalVec θ` equals $-\sin\theta$. -/
@[simp, grind =]
theorem unitNormalVec_apply_zero (θ : ℝ) : unitNormalVec θ 0 = -Real.sin θ := by rfl

/-- Coordinate `1` of `unitNormalVec θ` equals $\cos\theta$. -/
@[simp, grind =]
theorem unitNormalVec_apply_one (θ : ℝ) : unitNormalVec θ 1 = Real.cos θ := by rfl

/-- Coordinate `0` of `rot90 v` equals `-v 1`. -/
@[simp, grind =]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by rfl

/-- Coordinate `1` of `rot90 v` equals `v 0`. -/
@[simp, grind =]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by rfl

private theorem unitTangentVec_eq_basis (θ : ℝ) :
    unitTangentVec θ = Real.cos θ • stdBasisZero + Real.sin θ • stdBasisOne := by
  ext i; fin_cases i <;> simp [unitTangentVec, stdBasisZero, stdBasisOne]

private theorem unitNormalVec_eq_basis (θ : ℝ) :
    unitNormalVec θ = (-Real.sin θ) • stdBasisZero + Real.cos θ • stdBasisOne := by
  ext i; fin_cases i <;> simp [unitNormalVec, stdBasisZero, stdBasisOne]

/-- Rotating the unit tangent vector counterclockwise by $90^\circ$ yields the unit normal
vector. -/
@[simp]
theorem rot90_unitTangentVec (θ : ℝ) : rot90 (unitTangentVec θ) = unitNormalVec θ := by
  ext i; fin_cases i <;> rfl

/-- Rotating the unit normal vector counterclockwise by $90^\circ$ yields the negative unit
tangent vector. -/
@[simp]
theorem rot90_unitNormalVec (θ : ℝ) : rot90 (unitNormalVec θ) = -unitTangentVec θ := by
  ext i; fin_cases i <;> simp

/-- Any planar vector is orthogonal to its $90^\circ$ rotation. -/
@[simp]
theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 v, v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Any planar vector is orthogonal to its $90^\circ$ rotation in the right argument. -/
@[simp]
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

/-- The $90^\circ$ rotation on $\mathbb{R}^2$ is an isometry. -/
@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
    norm_sq_eq_re_inner (𝕜 := ℝ)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.re_to_real,
    real_inner_self_eq_norm_mul_norm, rot90_apply_zero, rot90_apply_one, norm_neg]
  ring

/-- The unit tangent vector has unit inner product with itself. -/
theorem inner_unitTangentVec_self (θ : ℝ) : ⟪unitTangentVec θ, unitTangentVec θ⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, ← sq, sq_abs,
    unitTangentVec_apply_zero, unitTangentVec_apply_one]
  exact Real.cos_sq_add_sin_sq θ

/-- The unit normal vector has unit inner product with itself. -/
theorem inner_unitNormalVec_self (θ : ℝ) : ⟪unitNormalVec θ, unitNormalVec θ⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, ← sq, sq_abs,
    unitNormalVec_apply_zero, unitNormalVec_apply_one, neg_sq]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- The unit tangent and unit normal vectors are mutually orthogonal. -/
@[simp]
theorem inner_unitTangentVec_unitNormalVec (θ : ℝ) :
    ⟪unitTangentVec θ, unitNormalVec θ⟫ = 0 := by
  rw [← rot90_unitTangentVec, inner_self_rot90]

/-- The unit normal and unit tangent vectors are mutually orthogonal. -/
@[simp]
theorem inner_unitNormalVec_unitTangentVec (θ : ℝ) :
    ⟪unitNormalVec θ, unitTangentVec θ⟫ = 0 := by
  rw [← rot90_unitTangentVec, inner_rot90_self]

/-- The planar unit tangent vector has norm $1$. -/
@[simp]
theorem norm_unitTangentVec (θ : ℝ) : ‖unitTangentVec θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_unitTangentVec_self, Real.sqrt_one]

/-- The planar unit normal vector has norm $1$. -/
@[simp]
theorem norm_unitNormalVec (θ : ℝ) : ‖unitNormalVec θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_unitNormalVec_self, Real.sqrt_one]

private theorem inner_unitTangentVec_eq (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, unitTangentVec θ⟫ = v 0 * Real.cos θ + v 1 * Real.sin θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private theorem inner_unitNormalVec_eq (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, unitNormalVec θ⟫ = -v 0 * Real.sin θ + v 1 * Real.cos θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Orthonormal expansion of any planar vector in the Frenet frame
$(\mathbf{T}(\theta), \mathbf{N}(\theta))$. -/
theorem frenet_decomp (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, unitTangentVec θ⟫ • unitTangentVec θ +
      ⟪v, unitNormalVec θ⟫ • unitNormalVec θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [inner_unitTangentVec_eq, inner_unitNormalVec_eq]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitTangentVec_apply_zero, unitNormalVec_apply_zero]
    linear_combination -(v 0) * hcs
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitTangentVec_apply_one, unitNormalVec_apply_one]
    linear_combination -(v 1) * hcs

/-- Parseval identity for the squared Euclidean norm in the planar Frenet frame. -/
theorem norm_sq_eq_frenet (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪v, unitTangentVec θ⟫ ^ 2 + ⟪v, unitNormalVec θ⟫ ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, ← sq, sq_abs]
  rw [hnorm, inner_unitTangentVec_eq, inner_unitNormalVec_eq]
  linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hcs

/-- Equality of planar vectors expanded in the Frenet frame implies equality of their tangential
components. -/
theorem eq_of_frenet_eq_left {θ a₁ b₁ a₂ b₂ : ℝ}
    (h : a₁ • unitTangentVec θ + b₁ • unitNormalVec θ =
      a₂ • unitTangentVec θ + b₂ • unitNormalVec θ) :
    a₁ = a₂ := by
  have hinner := congr_arg (fun w ↦ ⟪w, unitTangentVec θ⟫) h
  simpa [inner_add_left, inner_smul_left, inner_unitTangentVec_self] using hinner

/-- Equality of planar vectors expanded in the Frenet frame implies equality of their normal
components. -/
theorem eq_of_frenet_eq_right {θ a₁ b₁ a₂ b₂ : ℝ}
    (h : a₁ • unitTangentVec θ + b₁ • unitNormalVec θ =
      a₂ • unitTangentVec θ + b₂ • unitNormalVec θ) :
    b₁ = b₂ := by
  have hinner := congr_arg (fun w ↦ ⟪w, unitNormalVec θ⟫) h
  simpa [inner_add_left, inner_smul_left, inner_unitNormalVec_self] using hinner

/-- Periodicity of the unit tangent vector under integer multiples of $2\pi$. -/
@[simp]
theorem unitTangentVec_add_two_pi_zsmul (θ : ℝ) (m : ℤ) :
    unitTangentVec (θ + 2 * Real.pi * (m : ℝ)) = unitTangentVec θ := by
  ext i
  have hcos : Real.cos (θ + (m : ℝ) * (2 * Real.pi)) = Real.cos θ :=
    Real.cos_add_int_mul_two_pi θ m
  have hsin : Real.sin (θ + (m : ℝ) * (2 * Real.pi)) = Real.sin θ :=
    Real.sin_add_int_mul_two_pi θ m
  have heq : θ + 2 * Real.pi * (m : ℝ) = θ + (m : ℝ) * (2 * Real.pi) := by ring
  fin_cases i <;> simp [heq, hcos, hsin]

/-- Periodicity of the unit normal vector under integer multiples of $2\pi$. -/
@[simp]
theorem unitNormalVec_add_two_pi_zsmul (θ : ℝ) (m : ℤ) :
    unitNormalVec (θ + 2 * Real.pi * (m : ℝ)) = unitNormalVec θ := by
  rw [← rot90_unitTangentVec, ← rot90_unitTangentVec θ, unitTangentVec_add_two_pi_zsmul]

/-- Continuity of the planar unit tangent map $\theta \mapsto \mathbf{T}(\theta)$. -/
@[fun_prop]
theorem continuous_unitTangentVec : Continuous unitTangentVec := by
  have hfn : unitTangentVec =
      fun s ↦ Real.cos s • stdBasisZero + Real.sin s • stdBasisOne := by
    ext s i
    rw [unitTangentVec_eq_basis]
  rw [hfn]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- Continuity of the planar unit normal map $\theta \mapsto \mathbf{N}(\theta)$. -/
@[fun_prop]
theorem continuous_unitNormalVec : Continuous unitNormalVec := by
  have hfn : unitNormalVec =
      fun s ↦ (-Real.sin s) • stdBasisZero + Real.cos s • stdBasisOne := by
    ext s i
    rw [unitNormalVec_eq_basis]
  rw [hfn]
  exact (Real.continuous_sin.neg.smul continuous_const).add
    (Real.continuous_cos.smul continuous_const)

/-- Smoothness ($C^n$ for any $n \in \mathbb{N}\cup\{\infty,\omega\}$) of the planar unit tangent
map $\theta \mapsto \mathbf{T}(\theta)$. -/
@[fun_prop]
theorem contDiff_unitTangentVec {n : WithTop ℕ∞} : ContDiff ℝ n unitTangentVec := by
  have hfn : unitTangentVec =
      fun s ↦ Real.cos s • stdBasisZero + Real.sin s • stdBasisOne := by
    ext s i
    rw [unitTangentVec_eq_basis]
  rw [hfn]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Smoothness ($C^n$ for any $n \in \mathbb{N}\cup\{\infty,\omega\}$) of the planar unit normal
map $\theta \mapsto \mathbf{N}(\theta)$. -/
@[fun_prop]
theorem contDiff_unitNormalVec {n : WithTop ℕ∞} : ContDiff ℝ n unitNormalVec := by
  have hfn : unitNormalVec =
      fun s ↦ (-Real.sin s) • stdBasisZero + Real.cos s • stdBasisOne := by
    ext s i
    rw [unitNormalVec_eq_basis]
  rw [hfn]
  exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-- Derivative of the unit tangent vector with respect to the tangent angle $\theta$ is the
unit normal vector $\mathbf{N}(\theta)$. -/
theorem hasDerivAt_unitTangentVec (θ : ℝ) :
    HasDerivAt unitTangentVec (unitNormalVec θ) θ := by
  have hfn : unitTangentVec =
      fun s ↦ Real.cos s • stdBasisZero + Real.sin s • stdBasisOne := by
    ext s i
    rw [unitTangentVec_eq_basis]
  rw [hfn, unitNormalVec_eq_basis]
  exact ((Real.hasDerivAt_cos θ).smul_const stdBasisZero).add
    ((Real.hasDerivAt_sin θ).smul_const stdBasisOne)

/-- Derivative of the unit normal vector with respect to the tangent angle $\theta$ is the
negative unit tangent vector $-\mathbf{T}(\theta)$. -/
theorem hasDerivAt_unitNormalVec (θ : ℝ) :
    HasDerivAt unitNormalVec (-unitTangentVec θ) θ := by
  have hfn : unitNormalVec =
      fun s ↦ (-Real.sin s) • stdBasisZero + Real.cos s • stdBasisOne := by
    ext s i
    rw [unitNormalVec_eq_basis]
  have hval : -unitTangentVec θ =
      (-Real.cos θ) • stdBasisZero + (-Real.sin θ) • stdBasisOne := by
    ext i
    fin_cases i <;> simp [unitTangentVec, stdBasisZero, stdBasisOne]
  rw [hfn, hval]
  exact ((Real.hasDerivAt_sin θ).neg.smul_const stdBasisZero).add
    ((Real.hasDerivAt_cos θ).smul_const stdBasisOne)

/-- The derivative of `unitTangentVec` with respect to $\theta$ is `unitNormalVec θ`. -/
@[simp]
theorem deriv_unitTangentVec (θ : ℝ) : deriv unitTangentVec θ = unitNormalVec θ :=
  (hasDerivAt_unitTangentVec θ).deriv

/-- The derivative of `unitNormalVec` with respect to $\theta$ is `-unitTangentVec θ`. -/
@[simp]
theorem deriv_unitNormalVec (θ : ℝ) : deriv unitNormalVec θ = -unitTangentVec θ :=
  (hasDerivAt_unitNormalVec θ).deriv

/-! ### Section 2: Embedding Stretch, Metric, Arclength Derivatives, and Frenet-Serret Laws -/

/-- The local stretching factor $h(\sigma) = |\partial_\sigma \mathbf{x}(\sigma)|$ induced by a
planar curve embedding $\mathbf{x} : \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def curveStretch (x : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) : ℝ :=
  ‖deriv x σ‖

/-- The embedding stretch factor $h(\sigma) = |\partial_\sigma \mathbf{x}(\sigma)|$ is everywhere
nonnegative. -/
theorem curveStretch_nonneg (x : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    0 ≤ curveStretch x σ :=
  norm_nonneg _

/-- If $\partial_\sigma \mathbf{x}(\sigma) = h(\sigma)\mathbf{T}(\theta(\sigma))$, then the
embedding stretch equals $|h(\sigma)|$. -/
theorem curveStretch_of_deriv_eq_smul {x : ℝ → EuclideanSpace ℝ (Fin 2)} {h θ : ℝ → ℝ} {σ : ℝ}
    (hd : deriv x σ = h σ • unitTangentVec (θ σ)) : curveStretch x σ = |h σ| := by
  unfold curveStretch
  rw [hd, norm_smul, norm_unitTangentVec, mul_one, Real.norm_eq_abs]

/-- The one-dimensional metric factor $g(\sigma) = h(\sigma)^2$ induced by the local stretching
factor $h(\sigma)$. -/
abbrev metricFactor (h : ℝ → ℝ) (σ : ℝ) : ℝ := (h σ) ^ 2

/-- The one-dimensional metric $g(\sigma) = |\partial_\sigma \mathbf{x}(\sigma)|^2$ induced by a
planar curve embedding $\mathbf{x} : \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def curveMetric (x : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) : ℝ :=
  ‖deriv x σ‖ ^ 2

/-- If $\partial_\sigma \mathbf{x}(\sigma) = h(\sigma)\mathbf{T}(\theta(\sigma))$, then the
embedding metric equals `metricFactor h σ`. -/
theorem curveMetric_of_deriv_eq_smul {x : ℝ → EuclideanSpace ℝ (Fin 2)} {h θ : ℝ → ℝ} {σ : ℝ}
    (hd : deriv x σ = h σ • unitTangentVec (θ σ)) : curveMetric x σ = metricFactor h σ := by
  unfold curveMetric
  rw [hd, norm_smul, norm_unitTangentVec, mul_one, Real.norm_eq_abs, sq_abs]

/-- The metric factor $g(\sigma) = h(\sigma)^2$ is everywhere nonnegative. -/
theorem metricFactor_nonneg (h : ℝ → ℝ) (σ : ℝ) : 0 ≤ metricFactor h σ :=
  sq_nonneg (h σ)

/-- The metric factor $g(\sigma) = h(\sigma)^2$ is strictly positive when $h(\sigma) \neq 0$. -/
theorem metricFactor_pos {h : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0) : 0 < metricFactor h σ :=
  sq_pos_of_ne_zero hh

/-- Variational derivative of the metric factor $g = h^2$ when $h(t, \sigma)$ varies smoothly in
$t$. -/
theorem hasDerivAt_metricFactor {h : ℝ → ℝ → ℝ} {dh t₀ σ : ℝ}
    (hh : HasDerivAt (fun t ↦ h t σ) dh t₀) :
    HasDerivAt (fun t ↦ metricFactor (h t) σ) (2 * h t₀ σ * dh) t₀ := by
  have hmul : HasDerivAt (fun t ↦ h t σ * h t σ) (dh * h t₀ σ + h t₀ σ * dh) t₀ := hh.mul hh
  have hfn : (fun t ↦ h t σ * h t σ) = fun t ↦ metricFactor (h t) σ :=
    funext fun t ↦ (sq (h t σ)).symm
  have hval : dh * h t₀ σ + h t₀ σ * dh = 2 * h t₀ σ * dh := by ring
  rw [hfn, hval] at hmul
  exact hmul

/-- The embedding metric equals the squared embedding stretch factor $g = h^2$. -/
theorem metricFactor_curveStretch (x : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    metricFactor (curveStretch x) σ = curveMetric x σ := by rfl

/-- The total physical perimeter length $L = \int_0^{2\pi} h(\sigma)\,d\sigma$ of the closed
filament. -/
noncomputable def loopLength (h : ℝ → ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..(2 * Real.pi), h σ

/-- Scaling the stretch factor by a constant $c$ scales `loopLength` by $c$. -/
theorem loopLength_mul_const (c : ℝ) (h : ℝ → ℝ) :
    loopLength (fun σ ↦ c * h σ) = c * loopLength h := by
  rw [show loopLength (fun σ ↦ c * h σ) = ∫ σ in (0 : ℝ)..(2 * Real.pi), c * h σ from rfl,
    intervalIntegral.integral_const_mul]
  rfl

/-- The loop length of a unit-stretch filament $h \equiv 1$ is $2\pi$. -/
theorem loopLength_const_one : loopLength (fun _ ↦ 1) = 2 * Real.pi := by
  rw [show loopLength (fun _ ↦ 1) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) from rfl,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- The scalar physical arclength derivative operator
$\partial_s f = h(\sigma)^{-1}\partial_\sigma f(\sigma)$. -/
noncomputable def arcDeriv (h f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (h σ)⁻¹ * deriv f σ

/-- The second physical arclength derivative operator $\partial_s^2 f = \partial_s(\partial_s f)$.
-/
noncomputable def arcDeriv2 (h f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  arcDeriv h (arcDeriv h f) σ

/-- The vector physical arclength derivative operator
$\partial_s \mathbf{F} = h(\sigma)^{-1}\partial_\sigma \mathbf{F}(\sigma)$ in $\mathbb{R}^2$. -/
noncomputable def arcDerivVec (h : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (h σ)⁻¹ • deriv F σ

/-- Multiplying the arclength derivative by a nonvanishing stretch factor $h(\sigma)$ recovers
the material derivative $\partial_\sigma f(\sigma)$. -/
theorem mul_arcDeriv_eq_deriv (h f : ℝ → ℝ) {σ : ℝ} (hh : h σ ≠ 0) :
    h σ * arcDeriv h f σ = deriv f σ := by
  simp [arcDeriv, mul_inv_cancel_left₀ hh]

/-- Multiplying the second arclength derivative by $h(\sigma) \neq 0$ recovers
$\partial_\sigma(\partial_s f)(\sigma)$. -/
theorem mul_arcDeriv2_eq_deriv (h f : ℝ → ℝ) {σ : ℝ} (hh : h σ ≠ 0) :
    h σ * arcDeriv2 h f σ = deriv (arcDeriv h f) σ := by
  unfold arcDeriv2
  exact mul_arcDeriv_eq_deriv h (arcDeriv h f) hh

/-- Scaling the vector arclength derivative by a nonvanishing stretch factor $h(\sigma)$ recovers
the material derivative $\partial_\sigma \mathbf{F}(\sigma)$. -/
theorem smul_arcDerivVec_eq_deriv (h : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 2)) {σ : ℝ}
    (hh : h σ ≠ 0) : h σ • arcDerivVec h F σ = deriv F σ := by
  simp [arcDerivVec, smul_smul, mul_inv_cancel₀ hh]

/-- When the stretch factor vanishes at $\sigma$, the arclength derivative vanishes by junk-value
convention. -/
theorem arcDeriv_of_stretch_eq_zero {h f : ℝ → ℝ} {σ : ℝ} (hh : h σ = 0) :
    arcDeriv h f σ = 0 := by
  simp [arcDeriv, hh]

/-- The arclength derivative of a constant function is zero. -/
theorem arcDeriv_const (h : ℝ → ℝ) (c σ : ℝ) : arcDeriv h (fun _ ↦ c) σ = 0 := by
  simp [arcDeriv]

/-- The second arclength derivative of a constant function is zero. -/
@[simp]
theorem arcDeriv2_const (h : ℝ → ℝ) (c σ : ℝ) : arcDeriv2 h (fun _ ↦ c) σ = 0 := by
  unfold arcDeriv2
  rw [funext (arcDeriv_const h c), arcDeriv_const]

/-- The arclength derivative of the identity coordinate $\sigma \mapsto \sigma$ is $h(\sigma)^{-1}$.
-/
theorem arcDeriv_id (h : ℝ → ℝ) (σ : ℝ) : arcDeriv h id σ = (h σ)⁻¹ := by
  simp [arcDeriv]

/-- The arclength derivative of a shifted coordinate $\sigma \mapsto \sigma + c$ is
$h(\sigma)^{-1}$. -/
theorem arcDeriv_id_add_const (h : ℝ → ℝ) (c σ : ℝ) :
    arcDeriv h (fun s ↦ s + c) σ = (h σ)⁻¹ := by
  simp [arcDeriv]

/-- Adding a constant to $f$ leaves its arclength derivative unchanged. -/
theorem arcDeriv_add_const (h f : ℝ → ℝ) (c σ : ℝ) :
    arcDeriv h (fun s ↦ f s + c) σ = arcDeriv h f σ := by
  simp [arcDeriv, deriv_add_const]

/-- Linearity of the arclength derivative under addition. -/
theorem arcDeriv_add {h f g : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f σ)
    (hg : DifferentiableAt ℝ g σ) :
    arcDeriv h (fun s ↦ f s + g s) σ = arcDeriv h f σ + arcDeriv h g σ := by
  have hd : HasDerivAt (fun s ↦ f s + g s) (deriv f σ + deriv g σ) σ :=
    hf.hasDerivAt.add hg.hasDerivAt
  unfold arcDeriv
  rw [hd.deriv, mul_add]

/-- Linearity of the arclength derivative under subtraction. -/
theorem arcDeriv_sub {h f g : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f σ)
    (hg : DifferentiableAt ℝ g σ) :
    arcDeriv h (fun s ↦ f s - g s) σ = arcDeriv h f σ - arcDeriv h g σ := by
  have hd : HasDerivAt (fun s ↦ f s - g s) (deriv f σ - deriv g σ) σ :=
    hf.hasDerivAt.sub hg.hasDerivAt
  unfold arcDeriv
  rw [hd.deriv, mul_sub]

/-- Homogeneity of the arclength derivative under constant scalar multiplication. -/
theorem arcDeriv_const_mul (h f : ℝ → ℝ) (c σ : ℝ) :
    arcDeriv h (fun s ↦ c * f s) σ = c * arcDeriv h f σ := by
  unfold arcDeriv
  rw [deriv_const_mul_field]
  ring

/-- Negation commutes with the arclength derivative operator. -/
theorem arcDeriv_neg (h f : ℝ → ℝ) (σ : ℝ) :
    arcDeriv h (fun s ↦ -f s) σ = -arcDeriv h f σ := by
  have hfn : (fun s ↦ -f s) = fun s ↦ (-1) * f s := funext fun s ↦ by ring
  rw [hfn, arcDeriv_const_mul]
  ring

/-- Homogeneity of the second arclength derivative under constant scalar multiplication. -/
theorem arcDeriv2_const_mul (h f : ℝ → ℝ) (c σ : ℝ) :
    arcDeriv2 h (fun s ↦ c * f s) σ = c * arcDeriv2 h f σ := by
  unfold arcDeriv2
  rw [funext (fun s ↦ arcDeriv_const_mul h f c s), arcDeriv_const_mul]

/-- Dividing by a constant commutes with the arclength derivative operator. -/
theorem arcDeriv_div_const (h f : ℝ → ℝ) (c σ : ℝ) :
    arcDeriv h (fun s ↦ f s / c) σ = arcDeriv h f σ / c := by
  unfold arcDeriv
  rw [deriv_div_const, mul_div_assoc]

/-- The arclength derivative of $c\,\partial_s f$ equals $c\,\partial_s^2 f$. -/
theorem arcDeriv_const_mul_arcDeriv (c : ℝ) (h f : ℝ → ℝ) (σ : ℝ) :
    arcDeriv h (fun s ↦ c * arcDeriv h f s) σ = c * arcDeriv2 h f σ :=
  arcDeriv_const_mul h (arcDeriv h f) c σ

/-- Linearity of `arcDeriv` when the left summand is itself an arclength derivative. -/
theorem arcDeriv_add_arcDeriv_left {h f g : ℝ → ℝ} {σ : ℝ}
    (hf : DifferentiableAt ℝ (arcDeriv h f) σ) (hg : DifferentiableAt ℝ g σ) :
    arcDeriv h (fun s ↦ arcDeriv h f s + g s) σ = arcDeriv2 h f σ + arcDeriv h g σ :=
  arcDeriv_add hf hg

/-- Scaling the stretch factor $h$ by a constant $c$ rescales the arclength derivative by $c^{-1}$.
-/
theorem arcDeriv_scale (c : ℝ) (h f : ℝ → ℝ) (σ : ℝ) :
    arcDeriv (fun s ↦ c * h s) f σ = c⁻¹ * arcDeriv h f σ := by
  unfold arcDeriv
  rw [mul_inv_rev]
  ring

/-- Scaling the stretch factor $h$ by a constant $c$ rescales the second arclength derivative by
$c^{-2}$. -/
theorem arcDeriv2_scale (c : ℝ) (h f : ℝ → ℝ) (σ : ℝ) :
    arcDeriv2 (fun s ↦ c * h s) f σ = c⁻¹ ^ 2 * arcDeriv2 h f σ := by
  unfold arcDeriv2
  rw [funext (arcDeriv_scale c h f), arcDeriv_scale, arcDeriv_const_mul]
  ring

/-- Leibniz product rule for the arclength derivative operator
$\partial_s(fg) = (\partial_s f)g + f(\partial_s g)$. -/
theorem arcDeriv_mul {h f g : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f σ)
    (hg : DifferentiableAt ℝ g σ) :
    arcDeriv h (fun s ↦ f s * g s) σ = arcDeriv h f σ * g σ + f σ * arcDeriv h g σ := by
  have hd : HasDerivAt (fun s ↦ f s * g s) (deriv f σ * g σ + f σ * deriv g σ) σ :=
    hf.hasDerivAt.mul hg.hasDerivAt
  unfold arcDeriv
  rw [hd.deriv]
  ring

/-- Chain rule for the arclength derivative operator
$\partial_s(f \circ g) = f'(g)\,\partial_s g$. -/
theorem arcDeriv_comp {h f g : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f (g σ))
    (hg : DifferentiableAt ℝ g σ) :
    arcDeriv h (f ∘ g) σ = deriv f (g σ) * arcDeriv h g σ := by
  unfold arcDeriv
  rw [deriv_comp σ hf hg]
  ring

/-- Leibniz product rule for the vector arclength derivative operator
$\partial_s(f\mathbf{F}) = (\partial_s f)\mathbf{F} + f\,\partial_s\mathbf{F}$. -/
theorem arcDerivVec_smul {h f : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ}
    (hf : DifferentiableAt ℝ f σ) (hF : DifferentiableAt ℝ F σ) :
    arcDerivVec h (fun s ↦ f s • F s) σ = arcDeriv h f σ • F σ + f σ • arcDerivVec h F σ := by
  have hd : HasDerivAt (fun s ↦ f s • F s) (f σ • deriv F σ + deriv f σ • F σ) σ :=
    hf.hasDerivAt.smul hF.hasDerivAt
  unfold arcDerivVec arcDeriv
  rw [hd.deriv, smul_add, smul_smul, smul_smul, smul_smul, mul_comm (h σ)⁻¹ (f σ), add_comm]

private theorem periodic_deriv {f : ℝ → ℝ} {P : ℝ} (hf : f.Periodic P) :
    (deriv f).Periodic P :=
  fun x ↦ by rw [← deriv_comp_add_const, funext hf]

/-- Periodicity of `arcDeriv h f` for $P$-periodic `h` and `f`. -/
theorem periodic_arcDeriv {h f : ℝ → ℝ} {P : ℝ} (hh : h.Periodic P) (hf : f.Periodic P) :
    (arcDeriv h f).Periodic P :=
  fun x ↦ by
    unfold arcDeriv
    rw [hh x, periodic_deriv hf x]

/-- Periodicity of `arcDeriv2 h f` for $P$-periodic `h` and `f`. -/
theorem periodic_arcDeriv2 {h f : ℝ → ℝ} {P : ℝ} (hh : h.Periodic P) (hf : f.Periodic P) :
    (arcDeriv2 h f).Periodic P :=
  fun x ↦ by
    unfold arcDeriv2
    exact periodic_arcDeriv hh (periodic_arcDeriv hh hf) x

/-- Continuity of `arcDeriv h f` when $h$ is continuous and nonvanishing and $\partial_\sigma f$
is continuous. -/
@[fun_prop]
theorem continuous_arcDeriv {h f : ℝ → ℝ} (hh : Continuous h) (hh_ne : ∀ σ, h σ ≠ 0)
    (hdf : Continuous (deriv f)) : Continuous (arcDeriv h f) :=
  show Continuous fun σ ↦ (h σ)⁻¹ * deriv f σ from (hh.inv₀ hh_ne).mul hdf

/-- Pointwise differentiability of `arcDeriv h f` at $\sigma$ when $h$ is differentiable and
nonvanishing at $\sigma$ and $\partial_\sigma f$ is differentiable at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_arcDeriv {h f : ℝ → ℝ} {σ : ℝ} (hh : DifferentiableAt ℝ h σ)
    (hh_ne : h σ ≠ 0) (hf : DifferentiableAt ℝ (deriv f) σ) :
    DifferentiableAt ℝ (arcDeriv h f) σ :=
  show DifferentiableAt ℝ (fun s ↦ (h s)⁻¹ * deriv f s) σ from (hh.inv hh_ne).mul hf

/-- Higher-order smoothness ($C^k$) of `arcDeriv h f` when $h$ is $C^k$ and nonvanishing and $f$ is
$C^{k+1}$. -/
@[fun_prop]
theorem contDiff_arcDeriv {h f : ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ k h) (hh_ne : ∀ σ, h σ ≠ 0)
    (hf : ContDiff ℝ ↑(k + 1) f) : ContDiff ℝ k (arcDeriv h f) :=
  show ContDiff ℝ k fun σ ↦ (h σ)⁻¹ * deriv f σ from
    (hh.inv hh_ne).mul (hf.iterate_deriv' k 1)

/-- Higher-order smoothness ($C^k$) of `arcDeriv2 h f` when $h$ is $C^{k+1}$ and nonvanishing and
$f$ is $C^{k+2}$. -/
@[fun_prop]
theorem contDiff_arcDeriv2 {h f : ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ (k + 1) h)
    (hh_ne : ∀ σ, h σ ≠ 0) (hf : ContDiff ℝ ↑(k + 2) f) : ContDiff ℝ k (arcDeriv2 h f) := by
  have hh_k : ContDiff ℝ k h := hh.of_le (by simp)
  have hh_k1 : ContDiff ℝ ↑(k + 1) h := by simpa only [Nat.cast_add, Nat.cast_one] using hh
  exact contDiff_arcDeriv hh_k hh_ne (contDiff_arcDeriv hh_k1 hh_ne hf)

/-- Continuity of the second arclength derivative `arcDeriv2 h f` when $h$ is $C^1$ and
nonvanishing and $f$ is $C^2$. -/
@[fun_prop]
theorem continuous_arcDeriv2 {h f : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh_ne : ∀ σ, h σ ≠ 0)
    (hf : ContDiff ℝ 2 f) : Continuous (arcDeriv2 h f) := by
  have hh1 : ContDiff ℝ ((0 : ℕ) + 1) h := by simpa using hh
  have hf2 : ContDiff ℝ ↑(0 + 2) f := by simpa using hf
  exact (contDiff_arcDeriv2 hh1 hh_ne hf2).continuous

/-- Higher-order smoothness ($C^k$) of `arcDeriv h f` on a set $S \subseteq \mathbb{R}$ when $h$
is $C^k$ and nonvanishing on $S$ and $\partial_\sigma f$ is $C^k$ on $S$. -/
@[fun_prop]
theorem contDiffOn_arcDeriv {S : Set ℝ} {h f : ℝ → ℝ} {k : ℕ} (hh : ContDiffOn ℝ k h S)
    (hh_ne : ∀ σ ∈ S, h σ ≠ 0) (hf : ContDiffOn ℝ k (deriv f) S) :
    ContDiffOn ℝ k (arcDeriv h f) S :=
  show ContDiffOn ℝ k (fun σ ↦ (h σ)⁻¹ * deriv f σ) S from (hh.inv hh_ne).mul hf

/-- Joint higher-order smoothness ($C^k$) of $(t, \sigma) \mapsto \partial_s^{h(t)} f(t)(\sigma)$
on $S \subseteq \mathbb{R} \times \mathbb{R}$. -/
theorem contDiffOn_arcDeriv_uncurry {S : Set (ℝ × ℝ)} {h f : ℝ → ℝ → ℝ} {k : ℕ}
    (hh : ContDiffOn ℝ k (Function.uncurry h) S) (hh_ne : ∀ p ∈ S, h p.1 p.2 ≠ 0)
    (hf : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) S) :
    ContDiffOn ℝ k (Function.uncurry fun t σ ↦ arcDeriv (h t) (f t) σ) S :=
  show ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ (h p.1 p.2)⁻¹ * deriv (f p.1) p.2) S from
    (hh.inv hh_ne).mul hf

/-- Variational derivative of the arclength derivative $\partial_s^{h(t)} f(t)$ when both
the stretch factor $h(t, \sigma)$ and material derivative $\partial_\sigma f(t, \sigma)$ vary
smoothly in $t$. -/
theorem hasDerivAt_arcDeriv_both {h f : ℝ → ℝ → ℝ} {dh df' t₀ σ : ℝ}
    (hh_ne : h t₀ σ ≠ 0) (hh : HasDerivAt (fun t ↦ h t σ) dh t₀)
    (hdf : HasDerivAt (fun t ↦ deriv (f t) σ) df' t₀) :
    HasDerivAt (fun t ↦ arcDeriv (h t) (f t) σ)
      ((h t₀ σ)⁻¹ * df' - (h t₀ σ)⁻¹ * dh * arcDeriv (h t₀) (f t₀) σ) t₀ := by
  have hprod : HasDerivAt (fun t ↦ (h t σ)⁻¹ * deriv (f t) σ)
      ((-dh / (h t₀ σ) ^ 2) * deriv (f t₀) σ + (h t₀ σ)⁻¹ * df') t₀ :=
    (hh.inv hh_ne).mul hdf
  have hfn : (fun t ↦ (h t σ)⁻¹ * deriv (f t) σ) = fun t ↦ arcDeriv (h t) (f t) σ := rfl
  have hval : (-dh / (h t₀ σ) ^ 2) * deriv (f t₀) σ + (h t₀ σ)⁻¹ * df' =
      (h t₀ σ)⁻¹ * df' - (h t₀ σ)⁻¹ * dh * arcDeriv (h t₀) (f t₀) σ := by
    unfold arcDeriv
    rw [div_eq_mul_inv, sq, mul_inv_rev]
    ring
  rw [hfn, hval] at hprod
  exact hprod

/-- Variational derivative of the arclength derivative $\partial_s^{h(t)} f$ of a fixed
material-frame function $f$ when the stretch factor $h(t, \sigma)$ varies smoothly in $t$. -/
theorem hasDerivAt_arcDeriv_left {h : ℝ → ℝ → ℝ} (f : ℝ → ℝ) {dh t₀ σ : ℝ}
    (hh_ne : h t₀ σ ≠ 0) (hh : HasDerivAt (fun t ↦ h t σ) dh t₀) :
    HasDerivAt (fun t ↦ arcDeriv (h t) f σ)
      (-(h t₀ σ)⁻¹ * dh * arcDeriv (h t₀) f σ) t₀ := by
  have hb := hasDerivAt_arcDeriv_both (f := fun _ ↦ f) hh_ne hh
    (hasDerivAt_const t₀ (deriv f σ))
  have hval : (h t₀ σ)⁻¹ * 0 - (h t₀ σ)⁻¹ * dh * arcDeriv (h t₀) f σ =
      -(h t₀ σ)⁻¹ * dh * arcDeriv (h t₀) f σ := by ring
  exact hval ▸ hb

/-- Material derivative of the composite unit tangent vector
$\sigma \mapsto \mathbf{T}(\theta(\sigma))$. -/
theorem hasDerivAt_comp_unitTangentVec {θ : ℝ → ℝ} {σ : ℝ} (hθ : DifferentiableAt ℝ θ σ) :
    HasDerivAt (fun s ↦ unitTangentVec (θ s)) (deriv θ σ • unitNormalVec (θ σ)) σ :=
  HasDerivAt.scomp σ (hasDerivAt_unitTangentVec (θ σ)) hθ.hasDerivAt

/-- Material derivative of the composite unit normal vector
$\sigma \mapsto \mathbf{N}(\theta(\sigma))$. -/
theorem hasDerivAt_comp_unitNormalVec {θ : ℝ → ℝ} {σ : ℝ} (hθ : DifferentiableAt ℝ θ σ) :
    HasDerivAt (fun s ↦ unitNormalVec (θ s)) (-deriv θ σ • unitTangentVec (θ σ)) σ := by
  have hcomp := HasDerivAt.scomp σ (hasDerivAt_unitNormalVec (θ σ)) hθ.hasDerivAt
  have heq : deriv θ σ • -unitTangentVec (θ σ) = -deriv θ σ • unitTangentVec (θ σ) := by
    rw [smul_neg, neg_smul]
  exact heq ▸ hcomp

/-- First planar Frenet-Serret relation $\partial_s \mathbf{T} = \kappa \mathbf{N}$ with
$\kappa = \partial_s \theta$. -/
theorem arcDerivVec_unitTangentVec {h θ : ℝ → ℝ} {σ : ℝ} (hθ : DifferentiableAt ℝ θ σ) :
    arcDerivVec h (fun s ↦ unitTangentVec (θ s)) σ =
      arcDeriv h θ σ • unitNormalVec (θ σ) := by
  simp [arcDerivVec, arcDeriv, (hasDerivAt_comp_unitTangentVec hθ).deriv, smul_smul]

/-- Second planar Frenet-Serret relation $\partial_s \mathbf{N} = -\kappa \mathbf{T}$ with
$\kappa = \partial_s \theta$. -/
theorem arcDerivVec_unitNormalVec {h θ : ℝ → ℝ} {σ : ℝ} (hθ : DifferentiableAt ℝ θ σ) :
    arcDerivVec h (fun s ↦ unitNormalVec (θ s)) σ =
      -arcDeriv h θ σ • unitTangentVec (θ σ) := by
  simp [arcDerivVec, arcDeriv, (hasDerivAt_comp_unitNormalVec hθ).deriv, smul_smul]

/-! ### Section 3: Curve Reconstruction, Closure, Turning Number, and Global Coverage -/

/-- Reconstructed tangent angle profile
$\theta(\sigma) = \theta_0 + \int_0^\sigma \kappa(s)h(s)\,ds$ in material coordinates. -/
noncomputable def reconstructAngle (θ₀ : ℝ) (h κ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..σ, κ s * h s

/-- Initial condition $\theta(0) = \theta_0$ for the reconstructed tangent angle profile. -/
@[simp]
theorem reconstructAngle_zero (θ₀ : ℝ) (h κ : ℝ → ℝ) :
    reconstructAngle θ₀ h κ 0 = θ₀ := by
  simp [reconstructAngle]

/-- Under unit stretch $h \equiv 1$, the reconstructed tangent angle reduces to
$\theta(\sigma) = \theta_0 + \int_0^\sigma \kappa(s)\,ds$. -/
theorem reconstructAngle_const_one (θ₀ : ℝ) (κ : ℝ → ℝ) (σ : ℝ) :
    reconstructAngle θ₀ (fun _ ↦ 1) κ σ = θ₀ + ∫ s in (0 : ℝ)..σ, κ s := by
  simp only [reconstructAngle, mul_one]

/-- Fundamental theorem of calculus for the reconstructed tangent angle profile. -/
theorem hasDerivAt_reconstructAngle (θ₀ : ℝ) {h κ : ℝ → ℝ} (hh : Continuous h)
    (hκ : Continuous κ) (σ : ℝ) :
    HasDerivAt (reconstructAngle θ₀ h κ) (κ σ * h σ) σ := by
  have hcont : Continuous (fun s ↦ κ s * h s) := hκ.mul hh
  rw [show reconstructAngle θ₀ h κ = fun σ ↦ θ₀ + ∫ s in (0 : ℝ)..σ, κ s * h s from rfl]
  exact (integral_hasDerivAt_right (hcont.intervalIntegrable 0 σ)
    (hcont.stronglyMeasurableAtFilter volume (nhds σ)) hcont.continuousAt).const_add θ₀

/-- Material derivative $\partial_\sigma \theta(\sigma) = \kappa(\sigma)h(\sigma)$ of the
reconstructed tangent angle profile for continuous $h$ and $\kappa$. -/
@[simp]
theorem deriv_reconstructAngle (θ₀ : ℝ) {h κ : ℝ → ℝ} (hh : Continuous h)
    (hκ : Continuous κ) (σ : ℝ) :
    deriv (reconstructAngle θ₀ h κ) σ = κ σ * h σ :=
  (hasDerivAt_reconstructAngle θ₀ hh hκ σ).deriv

/-- Physical arclength derivative $\partial_s \theta = \kappa$ of the reconstructed tangent
angle when $h(\sigma) \neq 0$. -/
theorem arcDeriv_reconstructAngle (θ₀ : ℝ) {h κ : ℝ → ℝ} (hh : Continuous h)
    (hκ : Continuous κ) {σ : ℝ} (hσ : h σ ≠ 0) :
    arcDeriv h (reconstructAngle θ₀ h κ) σ = κ σ := by
  unfold arcDeriv
  rw [deriv_reconstructAngle θ₀ hh hκ σ, mul_comm (κ σ) (h σ), inv_mul_cancel_left₀ hσ]

/-- Reconstructed spatial curve embedding
$\mathbf{x}(\sigma) = \mathbf{x}_0 + \int_0^\sigma h(s)\mathbf{T}(\theta(s))\,ds$ in
$\mathbb{R}^2$. -/
noncomputable def reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (h θ : ℝ → ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x₀ + ∫ s in (0 : ℝ)..σ, h s • unitTangentVec (θ s)

/-- Initial condition $\mathbf{x}(0) = \mathbf{x}_0$ for the reconstructed planar curve. -/
@[simp]
theorem reconstructCurve_zero (x₀ : EuclideanSpace ℝ (Fin 2)) (h θ : ℝ → ℝ) :
    reconstructCurve x₀ h θ 0 = x₀ := by
  simp [reconstructCurve]

/-- Fundamental theorem of calculus for the reconstructed planar curve embedding. -/
theorem hasDerivAt_reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) (σ : ℝ) :
    HasDerivAt (reconstructCurve x₀ h θ) (h σ • unitTangentVec (θ σ)) σ := by
  have hcont : Continuous (fun s ↦ h s • unitTangentVec (θ s)) :=
    hh.smul (continuous_unitTangentVec.comp hθ)
  rw [show reconstructCurve x₀ h θ =
      fun σ ↦ x₀ + ∫ s in (0 : ℝ)..σ, h s • unitTangentVec (θ s) from rfl]
  exact (integral_hasDerivAt_right (hcont.intervalIntegrable 0 σ)
    (hcont.stronglyMeasurableAtFilter volume (nhds σ)) hcont.continuousAt).const_add x₀

/-- Material derivative of the reconstructed planar curve equals
$h(\sigma)\mathbf{T}(\theta(\sigma))$ for continuous $h$ and $\theta$. -/
@[simp]
theorem deriv_reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) (σ : ℝ) :
    deriv (reconstructCurve x₀ h θ) σ = h σ • unitTangentVec (θ σ) :=
  (hasDerivAt_reconstructCurve x₀ hh hθ σ).deriv

/-- The embedding stretch `curveStretch` of the reconstructed curve recovers $h(\sigma) \ge 0$. -/
theorem curveStretch_reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) {σ : ℝ} (hσ : 0 ≤ h σ) :
    curveStretch (reconstructCurve x₀ h θ) σ = h σ := by
  rw [curveStretch_of_deriv_eq_smul (deriv_reconstructCurve x₀ hh hθ σ), abs_of_nonneg hσ]

/-- The embedding metric `curveMetric` of the reconstructed curve equals `metricFactor h σ`. -/
theorem curveMetric_reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) (σ : ℝ) :
    curveMetric (reconstructCurve x₀ h θ) σ = metricFactor h σ :=
  curveMetric_of_deriv_eq_smul (deriv_reconstructCurve x₀ hh hθ σ)

/-- Physical arclength derivative $\partial_s \mathbf{x}(\sigma) = \mathbf{T}(\theta(\sigma))$ of
the reconstructed curve when $h(\sigma) \neq 0$. -/
theorem arcDerivVec_reconstructCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) {σ : ℝ} (hσ : h σ ≠ 0) :
    arcDerivVec h (reconstructCurve x₀ h θ) σ = unitTangentVec (θ σ) := by
  unfold arcDerivVec
  rw [deriv_reconstructCurve x₀ hh hθ σ, smul_smul, inv_mul_cancel₀ hσ, one_smul]

/-- The net displacement vector $\int_0^{2\pi} h(\sigma)\mathbf{T}(\theta(\sigma))\,d\sigma$ over
one full circuit of the material domain. -/
noncomputable def closureVector (h θ : ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ σ in (0 : ℝ)..(2 * Real.pi), h σ • unitTangentVec (θ σ)

/-- Geometric closure constraint requiring the net displacement over $\sigma \in [0, 2\pi]$ to
vanish. -/
def IsClosedLoop (h θ : ℝ → ℝ) : Prop :=
  closureVector h θ = 0

/-- Characterization of `IsClosedLoop h θ` as vanishing of `closureVector h θ`. -/
@[simp, grind =]
theorem isClosedLoop_iff (h θ : ℝ → ℝ) :
    IsClosedLoop h θ ↔ closureVector h θ = 0 := Iff.rfl

/-- A closed loop has vanishing closure vector. -/
theorem closureVector_eq_zero_of_isClosedLoop {h θ : ℝ → ℝ} (hclosed : IsClosedLoop h θ) :
    closureVector h θ = 0 :=
  hclosed

/-- Transfer `HasDerivAt` of the closure-vector interval integral directly to
`closureVector (h t) (θ t)`. -/
theorem hasDerivAt_closureVector_of_integrand {h θ : ℝ → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hd : HasDerivAt (fun t ↦ ∫ σ in (0 : ℝ)..(2 * Real.pi), h t σ • unitTangentVec (θ t σ))
      v t₀) :
    HasDerivAt (fun t ↦ closureVector (h t) (θ t)) v t₀ :=
  hd

/-- Endpoint position of the reconstructed curve after one circuit $\sigma = 2\pi$. -/
theorem reconstructCurve_two_pi_eq_add_closureVector (x₀ : EuclideanSpace ℝ (Fin 2))
    (h θ : ℝ → ℝ) :
    reconstructCurve x₀ h θ (2 * Real.pi) = x₀ + closureVector h θ := by rfl

/-- The reconstructed curve closes at $\sigma = 2\pi$ if and only if `IsClosedLoop h θ` holds. -/
theorem reconstructCurve_two_pi_eq_iff_isClosedLoop (x₀ : EuclideanSpace ℝ (Fin 2))
    (h θ : ℝ → ℝ) :
    reconstructCurve x₀ h θ (2 * Real.pi) = reconstructCurve x₀ h θ 0 ↔ IsClosedLoop h θ := by
  rw [reconstructCurve_two_pi_eq_add_closureVector, reconstructCurve_zero, add_eq_left,
    isClosedLoop_iff]

/-- Component characterization of the geometric closure constraint in terms of the cosine and
sine integrals $\int_0^{2\pi} \cos\theta(\sigma)h(\sigma)\,d\sigma = 0$ and
$\int_0^{2\pi} \sin\theta(\sigma)h(\sigma)\,d\sigma = 0$. -/
theorem isClosedLoop_iff_cos_sin_integral_eq_zero {h θ : ℝ → ℝ} (hh : Continuous h)
    (hθ : Continuous θ) :
    IsClosedLoop h θ ↔
      (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) * h σ = 0) ∧
        (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ σ) * h σ = 0) := by
  have hdecomp : (fun σ ↦ h σ • unitTangentVec (θ σ)) =
      fun σ ↦ (Real.cos (θ σ) * h σ) • stdBasisZero +
        (Real.sin (θ σ) * h σ) • stdBasisOne := by
    ext σ i
    fin_cases i <;> simp [unitTangentVec, stdBasisZero, stdBasisOne, mul_comm]
  have hint0 : IntervalIntegrable (fun σ ↦ (Real.cos (θ σ) * h σ) • stdBasisZero)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.comp hθ).mul hh).smul continuous_const).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fun σ ↦ (Real.sin (θ σ) * h σ) • stdBasisOne)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_sin.comp hθ).mul hh).smul continuous_const).intervalIntegrable _ _
  have hcl : closureVector h θ =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) * h σ) • stdBasisZero +
        (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ σ) * h σ) • stdBasisOne := by
    rw [closureVector, hdecomp, intervalIntegral.integral_add hint0 hint1,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rw [isClosedLoop_iff, hcl]
  constructor
  · intro hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    refine ⟨?_, ?_⟩
    · simpa [stdBasisZero, stdBasisOne] using h0
    · simpa [stdBasisZero, stdBasisOne] using h1
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

/-- Integrating the stretched unit normal vector $h(\sigma)\mathbf{N}(\theta(\sigma))$ over
$[0, 2\pi]$ yields the $90^\circ$ rotation of `closureVector h θ`. -/
theorem integral_smul_unitNormalVec_eq_rot90_closureVector {h θ : ℝ → ℝ}
    (hh : Continuous h) (hθ : Continuous θ) :
    (∫ σ in (0 : ℝ)..(2 * Real.pi), h σ • unitNormalVec (θ σ)) =
      rot90 (closureVector h θ) := by
  have hT_decomp : (fun σ ↦ h σ • unitTangentVec (θ σ)) =
      fun σ ↦ (Real.cos (θ σ) * h σ) • stdBasisZero +
        (Real.sin (θ σ) * h σ) • stdBasisOne := by
    ext σ i; fin_cases i <;> simp [stdBasisZero, stdBasisOne, mul_comm]
  have hN_decomp : (fun σ ↦ h σ • unitNormalVec (θ σ)) =
      fun σ ↦ (-Real.sin (θ σ) * h σ) • stdBasisZero +
        (Real.cos (θ σ) * h σ) • stdBasisOne := by
    ext σ i; fin_cases i <;> simp [stdBasisZero, stdBasisOne, mul_comm]
  have hint_cos0 : IntervalIntegrable (fun σ ↦ (Real.cos (θ σ) * h σ) • stdBasisZero)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.comp hθ).mul hh).smul continuous_const).intervalIntegrable _ _
  have hint_sin1 : IntervalIntegrable (fun σ ↦ (Real.sin (θ σ) * h σ) • stdBasisOne)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_sin.comp hθ).mul hh).smul continuous_const).intervalIntegrable _ _
  have hint_nsin0 : IntervalIntegrable (fun σ ↦ (-Real.sin (θ σ) * h σ) • stdBasisZero)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_sin.comp hθ).neg.mul hh).smul continuous_const).intervalIntegrable _ _
  have hint_cos1 : IntervalIntegrable (fun σ ↦ (Real.cos (θ σ) * h σ) • stdBasisOne)
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.comp hθ).mul hh).smul continuous_const).intervalIntegrable _ _
  have hcl : closureVector h θ =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) * h σ) • stdBasisZero +
        (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ σ) * h σ) • stdBasisOne := by
    rw [closureVector, hT_decomp, intervalIntegral.integral_add hint_cos0 hint_sin1,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have hN_int : (∫ σ in (0 : ℝ)..(2 * Real.pi), h σ • unitNormalVec (θ σ)) =
      (∫ σ in (0 : ℝ)..(2 * Real.pi), -Real.sin (θ σ) * h σ) • stdBasisZero +
        (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ σ) * h σ) • stdBasisOne := by
    rw [hN_decomp, intervalIntegral.integral_add hint_nsin0 hint_cos1,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have hneg : (∫ σ in (0 : ℝ)..(2 * Real.pi), -Real.sin (θ σ) * h σ) =
      -∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin (θ σ) * h σ := by
    have hfn : (fun σ ↦ -Real.sin (θ σ) * h σ) = fun σ ↦ -(Real.sin (θ σ) * h σ) := by
      ext σ; ring
    rw [hfn, intervalIntegral.integral_neg]
  rw [hN_int, hneg, hcl, map_add, map_smul, map_smul]
  ext i; fin_cases i <;> simp [stdBasisZero, stdBasisOne]

/-- Total integrated curvature $\int_0^{2\pi} \kappa(\sigma)h(\sigma)\,d\sigma$ around the loop. -/
noncomputable def totalTurning (h κ : ℝ → ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..(2 * Real.pi), κ σ * h σ

/-- Rescaling stretch and curvature inversely preserves the total turning integral. -/
theorem totalTurning_const_mul_scale {L₀ : ℝ} (hTilde κTilde : ℝ → ℝ) (hL₀ : L₀ ≠ 0) :
    totalTurning (fun σ ↦ L₀ * hTilde σ) (fun σ ↦ κTilde σ / L₀) = totalTurning hTilde κTilde := by
  have hint : (fun σ ↦ (κTilde σ / L₀) * (L₀ * hTilde σ)) =
      fun σ ↦ κTilde σ * hTilde σ := by
    ext σ
    rw [← mul_assoc, div_mul_cancel₀ _ hL₀]
  change (∫ σ in (0 : ℝ)..(2 * Real.pi), (κTilde σ / L₀) * (L₀ * hTilde σ)) =
    ∫ σ in (0 : ℝ)..(2 * Real.pi), κTilde σ * hTilde σ
  rw [hint]

/-- Transfer `HasDerivAt` of the turning-number interval integral directly to
`totalTurning (h t) (κ t)`. -/
theorem hasDerivAt_totalTurning_of_integrand {h κ : ℝ → ℝ → ℝ} {v t₀ : ℝ}
    (hd : HasDerivAt (fun t ↦ ∫ σ in (0 : ℝ)..(2 * Real.pi), κ t σ * h t σ) v t₀) :
    HasDerivAt (fun t ↦ totalTurning (h t) (κ t)) v t₀ :=
  hd

/-- Topological turning number constraint
$\int_0^{2\pi} \kappa(\sigma)h(\sigma)\,d\sigma = 2\pi m$ for turning number $m \in \mathbb{Z}$. -/
def HasTurningNumber (h κ : ℝ → ℝ) (m : ℤ) : Prop :=
  totalTurning h κ = 2 * Real.pi * (m : ℝ)

/-- Characterization of `HasTurningNumber h κ m` as `totalTurning h κ` equaling $2\pi m$. -/
@[simp, grind =]
theorem hasTurningNumber_iff (h κ : ℝ → ℝ) (m : ℤ) :
    HasTurningNumber h κ m ↔ totalTurning h κ = 2 * Real.pi * (m : ℝ) := Iff.rfl

/-- The net change in reconstructed tangent angle over one circuit equals `totalTurning h κ`. -/
theorem reconstructAngle_two_pi_sub_zero_eq_totalTurning (θ₀ : ℝ) (h κ : ℝ → ℝ) :
    reconstructAngle θ₀ h κ (2 * Real.pi) - reconstructAngle θ₀ h κ 0 = totalTurning h κ := by
  simp [reconstructAngle, totalTurning]

/-- The reconstructed tangent angle advances by $2\pi m$ over $\sigma \in [0, 2\pi]$ if and only if
`HasTurningNumber h κ m` holds. -/
theorem reconstructAngle_two_pi_eq_iff_hasTurningNumber (θ₀ : ℝ) (h κ : ℝ → ℝ) (m : ℤ) :
    reconstructAngle θ₀ h κ (2 * Real.pi) = θ₀ + 2 * Real.pi * (m : ℝ) ↔
      HasTurningNumber h κ m := by
  simp [reconstructAngle, HasTurningNumber, totalTurning]

/-- Under the integer turning number constraint, the reconstructed unit tangent vector returns
smoothly to its initial direction after one full loop. -/
theorem unitTangentVec_reconstructAngle_two_pi_eq_of_hasTurningNumber (θ₀ : ℝ) {h κ : ℝ → ℝ}
    {m : ℤ} (hm : HasTurningNumber h κ m) :
    unitTangentVec (reconstructAngle θ₀ h κ (2 * Real.pi)) =
      unitTangentVec (reconstructAngle θ₀ h κ 0) := by
  rw [(reconstructAngle_two_pi_eq_iff_hasTurningNumber θ₀ h κ m).mpr hm, reconstructAngle_zero,
    unitTangentVec_add_two_pi_zsmul]

/-- Under the integer turning number constraint, the reconstructed unit normal vector returns
smoothly to its initial direction after one full loop. -/
theorem unitNormalVec_reconstructAngle_two_pi_eq_of_hasTurningNumber (θ₀ : ℝ) {h κ : ℝ → ℝ}
    {m : ℤ} (hm : HasTurningNumber h κ m) :
    unitNormalVec (reconstructAngle θ₀ h κ (2 * Real.pi)) =
      unitNormalVec (reconstructAngle θ₀ h κ 0) := by
  rw [(reconstructAngle_two_pi_eq_iff_hasTurningNumber θ₀ h κ m).mpr hm, reconstructAngle_zero,
    unitNormalVec_add_two_pi_zsmul]

/-- Conserved total concentration $C_0 = \int_0^{2\pi} c(\sigma)h(\sigma)\,d\sigma$ around the
closed filament. -/
noncomputable def totalConcentration (h c : ℝ → ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..(2 * Real.pi), c σ * h σ

/-- Scaling the stretch factor by a constant $c$ scales `totalConcentration` by $c$. -/
theorem totalConcentration_const_mul (c : ℝ) (h f : ℝ → ℝ) :
    totalConcentration (fun σ ↦ c * h σ) f = c * totalConcentration h f := by
  have hint : (fun σ ↦ f σ * (c * h σ)) = fun σ ↦ c * (f σ * h σ) := by
    ext σ
    exact mul_left_comm (f σ) c (h σ)
  change (∫ σ in (0 : ℝ)..(2 * Real.pi), f σ * (c * h σ)) =
    c * ∫ σ in (0 : ℝ)..(2 * Real.pi), f σ * h σ
  rw [hint, intervalIntegral.integral_const_mul]

/-- Total concentration of a uniform profile $c(\sigma) \equiv c$ on a uniform-stretch loop
$h(\sigma) \equiv h_0$ equals $2\pi c h_0$. -/
theorem totalConcentration_const_left (h₀ : ℝ) (c : ℝ) :
    totalConcentration (fun _ ↦ h₀) (fun _ ↦ c) = 2 * Real.pi * (c * h₀) := by
  change (∫ _ in (0 : ℝ)..(2 * Real.pi), c * h₀) = 2 * Real.pi * (c * h₀)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Transfer `HasDerivAt` of the concentration interval integral directly to
`totalConcentration (h t) (c t)`. -/
theorem hasDerivAt_totalConcentration_of_integrand {h c : ℝ → ℝ → ℝ} {v t₀ : ℝ}
    (hd : HasDerivAt (fun t ↦ ∫ σ in (0 : ℝ)..(2 * Real.pi), c t σ * h t σ) v t₀) :
    HasDerivAt (fun t ↦ totalConcentration (h t) (c t)) v t₀ :=
  hd

/-- Dimensionless conserved total coverage
$C = (\int_0^{2\pi} c(\sigma)h(\sigma)\,d\sigma) / (\int_0^{2\pi} h_0(\sigma)\,d\sigma)$. -/
noncomputable def dimensionlessCoverage (h₀ h c : ℝ → ℝ) : ℝ :=
  totalConcentration h c / loopLength h₀

/-- Equal total concentration on the same reference stretch $h_0$ yields equal dimensionless
coverage. -/
theorem dimensionlessCoverage_eq_of_totalConcentration_eq {h₀ h₁ h₂ c₁ c₂ : ℝ → ℝ}
    (hconc : totalConcentration h₁ c₁ = totalConcentration h₂ c₂) :
    dimensionlessCoverage h₀ h₁ c₁ = dimensionlessCoverage h₀ h₂ c₂ := by
  change totalConcentration h₁ c₁ / loopLength h₀ = totalConcentration h₂ c₂ / loopLength h₀
  rw [hconc]

/-- Scaling the physical stretch by a constant $L_0$ scales `dimensionlessCoverage` by $L_0$. -/
theorem dimensionlessCoverage_mul_const (h₀ h c : ℝ → ℝ) (L₀ : ℝ) :
    dimensionlessCoverage h₀ (fun σ ↦ L₀ * h σ) c =
      L₀ * totalConcentration h c / loopLength h₀ := by
  change totalConcentration (fun σ ↦ L₀ * h σ) c / loopLength h₀ =
    L₀ * totalConcentration h c / loopLength h₀
  rw [totalConcentration_const_mul]

/-- For unit reference stretch $h_0 \equiv 1$, the dimensionless coverage reduces to
$C = (2\pi)^{-1} \int_0^{2\pi} c(\sigma)h(\sigma)\,d\sigma$. -/
theorem dimensionlessCoverage_const_one (h c : ℝ → ℝ) :
    dimensionlessCoverage (fun _ ↦ 1) h c = (2 * Real.pi)⁻¹ * totalConcentration h c := by
  simp [dimensionlessCoverage, loopLength, div_eq_inv_mul]

/-! ### Section 4: Canonical Benchmark — Closed Circular Loop of Radius $R$ -/

/-- For a uniform circular filament of radius $R \neq 0$ with stretch $h(\sigma) \equiv R$ and
curvature $\kappa(\sigma) \equiv R^{-1}$, the reconstructed tangent angle with $\theta_0 = 0$ is
$\theta(\sigma) = \sigma$. -/
theorem reconstructAngle_circle {R : ℝ} (hR : R ≠ 0) (σ : ℝ) :
    reconstructAngle 0 (fun _ ↦ R) (fun _ ↦ R⁻¹) σ = σ := by
  simp [reconstructAngle, inv_mul_cancel₀ hR]

/-- A uniform circular filament of radius $R$ satisfies `IsClosedLoop`. -/
theorem isClosedLoop_circle (R : ℝ) :
    IsClosedLoop (fun _ ↦ R) (fun σ ↦ σ) := by
  rw [isClosedLoop_iff_cos_sin_integral_eq_zero continuous_const continuous_id']
  have hcos : (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos σ) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _)]
    simp
  have hsin : (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin σ) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y ↦ -Real.cos y) (Real.sin x) x := by
      intro x _
      exact neg_neg (Real.sin x) ▸ (Real.hasDerivAt_cos x).neg
    rw [integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sin.intervalIntegrable _ _)]
    simp
  simp [intervalIntegral.integral_mul_const, hcos, hsin]

/-- A uniform circular filament of radius $R \neq 0$ has topological turning number $m = 1$. -/
theorem hasTurningNumber_circle {R : ℝ} (hR : R ≠ 0) :
    HasTurningNumber (fun _ ↦ R) (fun _ ↦ R⁻¹) 1 := by
  simp [HasTurningNumber, totalTurning, inv_mul_cancel₀ hR]

/-- A uniform circular filament with constant stretch $h(\sigma) \equiv R$ has perimeter length
$2\pi R$. -/
theorem loopLength_circle (R : ℝ) :
    loopLength (fun _ ↦ R) = 2 * Real.pi * R := by
  simp [loopLength]

end Papers.arxiv_2602_22977
