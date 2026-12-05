module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Analytical Core for the Symplectic Form and Cluster Continuous Limit

This module develops the analytical, differential, and Riemann-sum foundation for the symplectic
comparison between the Adler–Gelfand–Dikii symplectic structure on closed convex projective curves
and the cluster pre-symplectic 2-form on closed positive continuous 2-frieze patterns.

## Main declarations

* `Papers.«arxiv-2603.19872».planarWronskian`: planar Wronskian
  $W(x) = y_1(x) y_2'(x) - y_1'(x) y_2(x)$ of two scalar functions.
* `Papers.«arxiv-2603.19872».dirDerivLogY1`, `Papers.«arxiv-2603.19872».dirDerivWronskian`,
  `Papers.«arxiv-2603.19872».dirDerivLogWronskian`: linear variation operators $A_u = u_1 / y_1$,
  $u(W)$, and $B_u = u(W) / W$, together with genuine directional derivative theorems along smooth
  1-parameter curve deformations (`deriv_deform_logDeriv_y1`, `deriv_deform_planarWronskian`,
  `deriv_deform_logDeriv_planarWronskian`, `deriv_deform_log_y1`,
  `deriv_deform_log_planarWronskian`).
* `Papers.«arxiv-2603.19872».agdMatrix`, `Papers.«arxiv-2603.19872».agdSymplecticIntegral`:
  the inverse Cartan matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and the Guieu–Ovsienko
  integral representation of the Adler–Gelfand–Dikii symplectic form, its expanded form
  (`agdSymplecticIntegral_eq_expanded`), periodic integration-by-parts wedge identity
  (`agdSymplecticIntegral_eq_wedge_integral`), skew-symmetry (`agdSymplecticIntegral_skew`), and
  pointwise differential-form density identity (`agdLogWedgeIntegrand_div_eq_agdFormDensity`).
* `Papers.«arxiv-2603.19872».hadamard_first_order`,
  `Papers.«arxiv-2603.19872».hadamard_second_order`,
  `Papers.«arxiv-2603.19872».hadamard_third_order`,
  `Papers.«arxiv-2603.19872».div_triple_zero_double_zero_smooth`: Hadamard division lemmas and
  global $C^\infty$ smoothness and $T$-periodicity of quotients $f / g$ where $g$ has a simple
  periodic family of positive-curvature double zeros and $f$ has triple zeros.
* `Papers.«arxiv-2603.19872».clusterTwoFormSummand`,
  `Papers.«arxiv-2603.19872».clusterLatticeSummand`,
  `Papers.«arxiv-2603.19872».hasDerivAt_clusterLatticeSummand_zero`,
  `Papers.«arxiv-2603.19872».tendsto_clusterLatticeSum_compact_interval`,
  `Papers.«arxiv-2603.19872».tendsto_intervalIntegral_exhaustion_of_continuousOn`,
  `Papers.«arxiv-2603.19872».tendsto_cluster_exhaustion_agdSymplecticIntegral`: the discrete
  cluster 2-form summand, its exact $\varepsilon \to 0$ Taylor derivative (giving $-2$ times the
  Adler–Gelfand–Dikii density), uniform Riemann-sum convergence on compact intervals $[a, b]$, and
  exhaustion convergence on $[\delta, T - \delta] \to [0, T]$ as $\delta \to 0^+$.

## Source correspondence

* Section 5 (`\label{sect:symp}`, lines 696–890 of `Draft5.tex`):
  - Guieu–Ovsienko formula (`eq:GO`, lines 722–736): `agdMatrix`, `agdSymplecticIntegral`,
    `agdSymplecticIntegral_eq_mulVec`.
  - Lemma 15 (`\label{lm:dirder}`, lines 740–821): `deriv_deform_logDeriv_y1`,
    `deriv_deform_planarWronskian`, `deriv_deform_logDeriv_planarWronskian`,
    `deriv_deform_log_y1`, `deriv_deform_log_planarWronskian`.
  - Lemma 16 (`\label{lm:om}`, lines 824–829): `agdSymplecticIntegral_eq_expanded`.
  - Equation (10) (`\label{eq:om}`, lines 850–859) and basepoint smoothness (lines 831–849):
    `agdSymplecticIntegral_eq_wedge_integral`, `agdLogWedgeIntegrand_div_eq_agdFormDensity`,
    `div_triple_zero_double_zero_smooth`.
  - Equation (11) (`\label{eq:form}`, lines 863–866) and Theorem 4 (`\label{thm:clim}`,
    lines 869–889): `clusterTwoFormSummand`, `clusterLatticeSummand`,
    `clusterLatticeSummand_zero`, `hasDerivAt_clusterLatticeSummand_zero`,
    `tendsto_clusterLatticeSum_compact_interval`,
    `tendsto_intervalIntegral_exhaustion_of_continuousOn`,
    `tendsto_cluster_exhaustion_agdSymplecticIntegral`.

All results in this module are proved unconditionally under standard Lean axioms.
-/

public section

open MeasureTheory intervalIntegral Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2603_19872

/-! ### Section 1: Planar Wronskian and Directional Derivatives -/

/-- The planar Wronskian $W(x) = y_1(x) y_2'(x) - y_1'(x) y_2(x)$ of two functions
$y_1, y_2 : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def planarWronskian (y₁ y₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  y₁ x * deriv y₂ x - deriv y₁ x * y₂ x

theorem planarWronskian_def (y₁ y₂ : ℝ → ℝ) :
    planarWronskian y₁ y₂ = fun x ↦ y₁ x * deriv y₂ x - deriv y₁ x * y₂ x := by rfl

@[simp, grind =]
theorem planarWronskian_apply (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    planarWronskian y₁ y₂ x = y₁ x * deriv y₂ x - deriv y₁ x * y₂ x := by rfl

/-- Determinant expression $W(x) = \det \begin{pmatrix} y_1(x) & y_2(x) \\ y_1'(x) & y_2'(x)
\end{pmatrix}$ for the planar Wronskian. -/
theorem planarWronskian_eq_det (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    planarWronskian y₁ y₂ x = (Matrix.of ![![y₁ x, y₂ x], ![deriv y₁ x, deriv y₂ x]]).det := by
  simp only [planarWronskian_apply, Matrix.det_fin_two_of]; ring

theorem planarWronskian_self (y : ℝ → ℝ) (x : ℝ) : planarWronskian y y x = 0 := by
  simp only [planarWronskian_apply]; ring

theorem planarWronskian_swap (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    planarWronskian y₂ y₁ x = -planarWronskian y₁ y₂ x := by
  simp only [planarWronskian_apply]; ring

private theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  rw [← deriv_comp_add_const]; exact congrArg (fun g ↦ deriv g x) (funext hf)

/-- The planar Wronskian of two smooth functions is smooth. -/
theorem contDiff_planarWronskian {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂) :
    ContDiff ℝ ∞ (planarWronskian y₁ y₂) := by
  unfold planarWronskian
  exact (hy₁.mul (hy₂.iterate_deriv 1)).sub ((hy₁.iterate_deriv 1).mul hy₂)

/-- The planar Wronskian of two $T$-periodic functions is $T$-periodic. -/
theorem periodic_planarWronskian {y₁ y₂ : ℝ → ℝ} {T : ℝ}
    (hy₁ : Function.Periodic y₁ T) (hy₂ : Function.Periodic y₂ T) :
    Function.Periodic (planarWronskian y₁ y₂) T := fun x ↦ by
  simp only [planarWronskian_apply, hy₁ x, hy₂ x, periodic_deriv hy₁ x, periodic_deriv hy₂ x]

/-- Derivative of the planar Wronskian: $W'(x) = y_1(x) y_2''(x) - y_1''(x) y_2(x)$. -/
theorem deriv_planarWronskian {y₁ y₂ : ℝ → ℝ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ x) (hy₂ : ContDiffAt ℝ 2 y₂ x) :
    deriv (planarWronskian y₁ y₂) x =
      y₁ x * deriv (deriv y₂) x - deriv (deriv y₁) x * y₂ x := by
  unfold planarWronskian
  have h1 := (hy₁.differentiableAt (by simp)).hasDerivAt
  have h2 := (hy₂.differentiableAt (by simp)).hasDerivAt
  have hd1 := ((hy₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hy₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  rw [((h1.fun_mul hd2).fun_sub (hd1.fun_mul h2)).deriv]; ring

/-- Second derivative of the planar Wronskian for smooth functions. -/
theorem deriv_deriv_planarWronskian {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂) (x : ℝ) :
    deriv (deriv (planarWronskian y₁ y₂)) x =
      deriv y₁ x * deriv (deriv y₂) x + y₁ x * deriv (deriv (deriv y₂)) x -
        (deriv (deriv (deriv y₁)) x * y₂ x + deriv (deriv y₁) x * deriv y₂ x) := by
  have heq : deriv (planarWronskian y₁ y₂) =
      fun z ↦ y₁ z * deriv (deriv y₂) z - deriv (deriv y₁) z * y₂ z :=
    funext fun z ↦ deriv_planarWronskian (hy₁.contDiffAt.of_le (by simp))
      (hy₂.contDiffAt.of_le (by simp))
  rw [heq]
  have h1 := (hy₁.differentiable (by simp)).differentiableAt.hasDerivAt (x := x)
  have h2 := (hy₂.differentiable (by simp)).differentiableAt.hasDerivAt (x := x)
  have hdd1 : HasDerivAt (deriv (deriv y₁)) (deriv (deriv (deriv y₁)) x) x :=
    ((hy₁.iterate_deriv 2).differentiable (by simp)).differentiableAt.hasDerivAt
  have hdd2 : HasDerivAt (deriv (deriv y₂)) (deriv (deriv (deriv y₂)) x) x :=
    ((hy₂.iterate_deriv 2).differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((h1.fun_mul hdd2).fun_sub (hdd1.fun_mul h2)).deriv

/-- Basepoint 2-jet of the planar Wronskian under the standard flag normalization
$y_1(0) = y_1'(0) = 0$, $y_1''(0) = 1$, $y_2(0) = 0$, $y_2'(0) = -1$. -/
theorem planarWronskian_basepoint_jet {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hy₁0 : y₁ 0 = 0) (hdy₁0 : deriv y₁ 0 = 0) (hddy₁0 : deriv (deriv y₁) 0 = 1)
    (hy₂0 : y₂ 0 = 0) (hdy₂0 : deriv y₂ 0 = -1) :
    planarWronskian y₁ y₂ 0 = 0 ∧
      deriv (planarWronskian y₁ y₂) 0 = 0 ∧
      deriv (deriv (planarWronskian y₁ y₂)) 0 = 1 := by
  refine ⟨by simp [planarWronskian_apply, hy₁0, hy₂0], ?_, ?_⟩
  · rw [deriv_planarWronskian (hy₁.contDiffAt.of_le (by simp)) (hy₂.contDiffAt.of_le (by simp))]
    simp [hy₁0, hy₂0]
  · rw [deriv_deriv_planarWronskian hy₁ hy₂ 0, hy₁0, hdy₁0, hddy₁0, hy₂0, hdy₂0]; ring

/-- Linear logarithmic variation $A_u(x) = u_1(x) / y_1(x)$ of the first coordinate $y_1$. -/
noncomputable def dirDerivLogY1 (y₁ u₁ : ℝ → ℝ) (x : ℝ) : ℝ := u₁ x / y₁ x

theorem dirDerivLogY1_def (y₁ u₁ : ℝ → ℝ) :
    dirDerivLogY1 y₁ u₁ = fun x ↦ u₁ x / y₁ x := by rfl

@[simp, grind =]
theorem dirDerivLogY1_apply (y₁ u₁ : ℝ → ℝ) (x : ℝ) :
    dirDerivLogY1 y₁ u₁ x = u₁ x / y₁ x := by rfl

/-- Linear variation $u(W)(x) = (u_1(x) y_2'(x) - u_2(x) y_1'(x)) -
(u_1'(x) y_2(x) - u_2'(x) y_1(x))$ of the planar Wronskian along $(u_1, u_2)$. -/
noncomputable def dirDerivWronskian (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u₁ x * deriv y₂ x - u₂ x * deriv y₁ x) - (deriv u₁ x * y₂ x - deriv u₂ x * y₁ x)

theorem dirDerivWronskian_def (y₁ y₂ u₁ u₂ : ℝ → ℝ) :
    dirDerivWronskian y₁ y₂ u₁ u₂ = fun x ↦
      (u₁ x * deriv y₂ x - u₂ x * deriv y₁ x) - (deriv u₁ x * y₂ x - deriv u₂ x * y₁ x) := by rfl

@[simp, grind =]
theorem dirDerivWronskian_apply (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) :
    dirDerivWronskian y₁ y₂ u₁ u₂ x =
      (u₁ x * deriv y₂ x - u₂ x * deriv y₁ x) - (deriv u₁ x * y₂ x - deriv u₂ x * y₁ x) := by rfl

/-- Determinant difference expression for the linear variation of the planar Wronskian. -/
theorem dirDerivWronskian_eq_det_sub_det (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) :
    dirDerivWronskian y₁ y₂ u₁ u₂ x =
      (Matrix.of ![![u₁ x, u₂ x], ![deriv y₁ x, deriv y₂ x]]).det -
        (Matrix.of ![![deriv u₁ x, deriv u₂ x], ![y₁ x, y₂ x]]).det := by
  simp only [dirDerivWronskian_apply, Matrix.det_fin_two_of]

/-- Bilinear decomposition $u(W) = W(u_1, y_2) + W(y_1, u_2)$. -/
theorem dirDerivWronskian_eq_planarWronskian_add (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) :
    dirDerivWronskian y₁ y₂ u₁ u₂ x = planarWronskian u₁ y₂ x + planarWronskian y₁ u₂ x := by
  simp only [dirDerivWronskian_apply, planarWronskian_apply]; ring

/-- Smoothness of the linear variation of the planar Wronskian. -/
theorem contDiff_dirDerivWronskian {y₁ y₂ u₁ u₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂) :
    ContDiff ℝ ∞ (dirDerivWronskian y₁ y₂ u₁ u₂) := by
  rw [show dirDerivWronskian y₁ y₂ u₁ u₂ = planarWronskian u₁ y₂ + planarWronskian y₁ u₂ from
    funext (dirDerivWronskian_eq_planarWronskian_add y₁ y₂ u₁ u₂)]
  exact (contDiff_planarWronskian hu₁ hy₂).add (contDiff_planarWronskian hy₁ hu₂)

/-- Periodicity of the linear variation of the planar Wronskian. -/
theorem periodic_dirDerivWronskian {y₁ y₂ u₁ u₂ : ℝ → ℝ} {T : ℝ}
    (hy₁ : Function.Periodic y₁ T) (hy₂ : Function.Periodic y₂ T)
    (hu₁ : Function.Periodic u₁ T) (hu₂ : Function.Periodic u₂ T) :
    Function.Periodic (dirDerivWronskian y₁ y₂ u₁ u₂) T := fun x ↦ by
  rw [dirDerivWronskian_eq_planarWronskian_add, dirDerivWronskian_eq_planarWronskian_add,
    periodic_planarWronskian hu₁ hy₂ x, periodic_planarWronskian hy₁ hu₂ x]

/-- Spatial derivative of `dirDerivWronskian`:
$(u(W))'(x) = (u_1 y_2'' - u_2 y_1'') - (u_1'' y_2 - u_2'' y_1)$. -/
theorem deriv_dirDerivWronskian {y₁ y₂ u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ x) (hy₂ : ContDiffAt ℝ 2 y₂ x)
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    deriv (dirDerivWronskian y₁ y₂ u₁ u₂) x =
      (u₁ x * deriv (deriv y₂) x - u₂ x * deriv (deriv y₁) x) -
        (deriv (deriv u₁) x * y₂ x - deriv (deriv u₂) x * y₁ x) := by
  rw [show dirDerivWronskian y₁ y₂ u₁ u₂ = planarWronskian u₁ y₂ + planarWronskian y₁ u₂ from
    funext (dirDerivWronskian_eq_planarWronskian_add y₁ y₂ u₁ u₂)]
  have hdiff1 : DifferentiableAt ℝ (planarWronskian u₁ y₂) x := by
    unfold planarWronskian
    exact ((hu₁.differentiableAt (by simp)).mul
      ((hy₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))).sub
      (((hu₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).mul
        (hy₂.differentiableAt (by simp)))
  have hdiff2 : DifferentiableAt ℝ (planarWronskian y₁ u₂) x := by
    unfold planarWronskian
    exact ((hy₁.differentiableAt (by simp)).mul
      ((hu₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp))).sub
      (((hy₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).mul
        (hu₂.differentiableAt (by simp)))
  rw [(hdiff1.hasDerivAt.add hdiff2.hasDerivAt).deriv,
    deriv_planarWronskian hu₁ hy₂, deriv_planarWronskian hy₁ hu₂]; ring

/-- Triple-zero property of `dirDerivWronskian` at $x = 0$ when $y_1(0) = y_2(0) = 0$ and
$u_1, u_2$ vanish to second order at $0$. -/
theorem dirDerivWronskian_triple_zero {y₁ y₂ u₁ u₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hy₁0 : y₁ 0 = 0) (hy₂0 : y₂ 0 = 0)
    (hu₁0 : u₁ 0 = 0) (hdu₁0 : deriv u₁ 0 = 0) (hddu₁0 : deriv (deriv u₁) 0 = 0)
    (hu₂0 : u₂ 0 = 0) (hdu₂0 : deriv u₂ 0 = 0) (hddu₂0 : deriv (deriv u₂) 0 = 0) :
    dirDerivWronskian y₁ y₂ u₁ u₂ 0 = 0 ∧
      deriv (dirDerivWronskian y₁ y₂ u₁ u₂) 0 = 0 ∧
      deriv (deriv (dirDerivWronskian y₁ y₂ u₁ u₂)) 0 = 0 := by
  have heq : dirDerivWronskian y₁ y₂ u₁ u₂ = planarWronskian u₁ y₂ + planarWronskian y₁ u₂ :=
    funext (dirDerivWronskian_eq_planarWronskian_add y₁ y₂ u₁ u₂)
  refine ⟨by simp [dirDerivWronskian_apply, hy₁0, hy₂0, hu₁0, hu₂0], ?_, ?_⟩
  · rw [deriv_dirDerivWronskian (hy₁.contDiffAt.of_le (by simp)) (hy₂.contDiffAt.of_le (by simp))
      (hu₁.contDiffAt.of_le (by simp)) (hu₂.contDiffAt.of_le (by simp))]
    simp [hy₁0, hy₂0, hu₁0, hu₂0, hddu₁0, hddu₂0]
  · have hd1 : Differentiable ℝ (planarWronskian u₁ y₂) :=
      (contDiff_planarWronskian hu₁ hy₂).differentiable (by simp)
    have hd2 : Differentiable ℝ (planarWronskian y₁ u₂) :=
      (contDiff_planarWronskian hy₁ hu₂).differentiable (by simp)
    have hdd1 : Differentiable ℝ (deriv (planarWronskian u₁ y₂)) :=
      ((contDiff_planarWronskian hu₁ hy₂).iterate_deriv 1).differentiable (by simp)
    have hdd2 : Differentiable ℝ (deriv (planarWronskian y₁ u₂)) :=
      ((contDiff_planarWronskian hy₁ hu₂).iterate_deriv 1).differentiable (by simp)
    have hstep : deriv (planarWronskian u₁ y₂ + planarWronskian y₁ u₂) =
        deriv (planarWronskian u₁ y₂) + deriv (planarWronskian y₁ u₂) :=
      funext fun x ↦ (hd1.differentiableAt.hasDerivAt.add hd2.differentiableAt.hasDerivAt).deriv
    rw [heq, hstep,
      (hdd1.differentiableAt.hasDerivAt.add hdd2.differentiableAt.hasDerivAt).deriv,
      deriv_deriv_planarWronskian hu₁ hy₂ 0, deriv_deriv_planarWronskian hy₁ hu₂ 0]
    simp [hy₁0, hy₂0, hu₁0, hdu₁0, hddu₁0, hu₂0, hdu₂0, hddu₂0]

/-- Linear logarithmic variation $B_u(x) = u(W)(x) / W(x)$ of the planar Wronskian. -/
noncomputable def dirDerivLogWronskian (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  dirDerivWronskian y₁ y₂ u₁ u₂ x / planarWronskian y₁ y₂ x

theorem dirDerivLogWronskian_def (y₁ y₂ u₁ u₂ : ℝ → ℝ) :
    dirDerivLogWronskian y₁ y₂ u₁ u₂ =
      fun x ↦ dirDerivWronskian y₁ y₂ u₁ u₂ x / planarWronskian y₁ y₂ x := by rfl

@[simp, grind =]
theorem dirDerivLogWronskian_apply (y₁ y₂ u₁ u₂ : ℝ → ℝ) (x : ℝ) :
    dirDerivLogWronskian y₁ y₂ u₁ u₂ x =
      dirDerivWronskian y₁ y₂ u₁ u₂ x / planarWronskian y₁ y₂ x := by rfl

/-! #### Genuine Directional Derivatives Along Smooth 1-Parameter Deformations -/

private theorem smooth_uncurry_deriv_space {y : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ ∞ (Function.uncurry y)) :
    ContDiff ℝ ∞ (Function.uncurry fun s x ↦ deriv (y s) x) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry y
  have heq : (Function.uncurry fun s x ↦ deriv (y s) x) = fun p ↦ fderiv ℝ F p (0, 1) := by
    ext ⟨s, x⟩
    have hF : DifferentiableAt ℝ F (s, x) := (hy.differentiable (by simp)).differentiableAt
    exact (hF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hy).2

private theorem smooth_uncurry_deriv_param {y : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ ∞ (Function.uncurry y)) (s₀ : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ deriv (fun s ↦ y s x) s₀) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry y
  have heq : (fun x ↦ deriv (fun s ↦ y s x) s₀) = fun x ↦ fderiv ℝ F (s₀, x) (1, 0) := by
    ext x
    have hF : DifferentiableAt ℝ F (s₀, x) := (hy.differentiable (by simp)).differentiableAt
    exact (hF.hasFDerivAt.comp_hasDerivAt s₀
      ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ x))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    ((contDiff_infty_iff_fderiv.mp hy).2.comp (contDiff_const.prodMk contDiff_id))

private theorem deriv_param_deriv_space {y : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ ∞ (Function.uncurry y)) (s₀ x : ℝ) :
    deriv (fun s ↦ deriv (y s) x) s₀ =
      deriv (fun z ↦ deriv (fun s ↦ y s z) s₀) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry y
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (s₀, x) :=
    (((contDiff_infty_iff_fderiv.mp hy).2).differentiable (by simp)).differentiableAt
  have hlhs_eq : (fun s ↦ deriv (y s) x) = fun s ↦ fderiv ℝ F (s, x) (0, 1) := by
    ext s
    have hF : DifferentiableAt ℝ F (s, x) := (hy.differentiable (by simp)).differentiableAt
    exact (hF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv
  have hrhs_eq : (fun z ↦ deriv (fun s ↦ y s z) s₀) = fun z ↦ fderiv ℝ F (s₀, z) (1, 0) := by
    ext z
    have hF : DifferentiableAt ℝ F (s₀, z) := (hy.differentiable (by simp)).differentiableAt
    exact (hF.hasFDerivAt.comp_hasDerivAt s₀
      ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ z))).deriv
  rw [hlhs_eq, hrhs_eq]
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hlhs : HasDerivAt (fun s ↦ ev01 (fderiv ℝ F (s, x)))
      (ev01 (fderiv ℝ (fderiv ℝ F) (s₀, x) (1, 0))) s₀ :=
    ev01.hasFDerivAt.comp_hasDerivAt s₀
      (hDF.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ x)))
  have hrhs : HasDerivAt (fun z ↦ ev10 (fderiv ℝ F (s₀, z)))
      (ev10 (fderiv ℝ (fderiv ℝ F) (s₀, x) (0, 1))) x :=
    ev10.hasFDerivAt.comp_hasDerivAt x
      (hDF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s₀).prodMk (hasDerivAt_id x)))
  change deriv (fun s ↦ ev01 (fderiv ℝ F (s, x))) s₀ =
    deriv (fun z ↦ ev10 (fderiv ℝ F (s₀, z))) x
  rw [hlhs.deriv, hrhs.deriv]
  exact hy.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

private theorem contDiff_param_slice {y : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ ∞ (Function.uncurry y)) (x : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ y s x) :=
  hy.comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_space_slice {y : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ ∞ (Function.uncurry y)) (s : ℝ) :
    ContDiff ℝ ∞ (y s) :=
  hy.comp (contDiff_const.prodMk contDiff_id)

/-- Directional derivative of $\ln y_1$ along a smooth 1-parameter curve deformation $y_1(s, x)$
at $s = 0$. -/
theorem deriv_deform_log_y1 {y₁ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁)) {x : ℝ} (hne : y₁ 0 x ≠ 0) :
    deriv (fun s ↦ Real.log (y₁ s x)) 0 = deriv (fun s ↦ y₁ s x) 0 / y₁ 0 x :=
  (((contDiff_param_slice hy₁ x).differentiable (by simp)).differentiableAt.hasDerivAt.log
    hne).deriv

/-- Directional derivative of the logarithmic derivative $y_1' / y_1$ along a smooth 1-parameter
deformation $y_1(s, x)$ at $s = 0$: $u(y_1' / y_1) = (u_1 / y_1)'$. -/
theorem deriv_deform_logDeriv_y1 {y₁ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁)) {x : ℝ} (hne : y₁ 0 x ≠ 0) :
    deriv (fun s ↦ deriv (y₁ s) x / y₁ s x) 0 =
      deriv (fun z ↦ deriv (fun s ↦ y₁ s z) 0 / y₁ 0 z) x := by
  let u₁ : ℝ → ℝ := fun z ↦ deriv (fun s ↦ y₁ s z) 0
  have hu₁ : ContDiff ℝ ∞ u₁ := smooth_uncurry_deriv_param hy₁ 0
  have hy₁0 : ContDiff ℝ ∞ (y₁ 0) := contDiff_space_slice hy₁ 0
  have hnum_s : HasDerivAt (fun s ↦ deriv (y₁ s) x) (deriv u₁ x) 0 := by
    rw [← deriv_param_deriv_space hy₁ 0 x]
    exact ((contDiff_param_slice (smooth_uncurry_deriv_space hy₁) x).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hden_s : HasDerivAt (fun s ↦ y₁ s x) (u₁ x) 0 :=
    ((contDiff_param_slice hy₁ x).differentiable (by simp)).differentiableAt.hasDerivAt
  have hlhs := hnum_s.fun_div hden_s hne
  have hrhs := ((hu₁.differentiable (by simp)).differentiableAt.hasDerivAt (x := x)).fun_div
    ((hy₁0.differentiable (by simp)).differentiableAt.hasDerivAt (x := x)) hne
  change deriv (fun s ↦ deriv (y₁ s) x / y₁ s x) 0 = deriv (fun z ↦ u₁ z / y₁ 0 z) x
  rw [hlhs.deriv, hrhs.deriv]; ring

/-- Directional derivative of the planar Wronskian along a smooth 1-parameter deformation
$(y_1(s, x), y_2(s, x))$ at $s = 0$. -/
theorem deriv_deform_planarWronskian {y₁ y₂ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁))
    (hy₂ : ContDiff ℝ ∞ (Function.uncurry y₂)) (x : ℝ) :
    deriv (fun s ↦ planarWronskian (y₁ s) (y₂ s) x) 0 =
      dirDerivWronskian (y₁ 0) (y₂ 0)
        (fun z ↦ deriv (fun s ↦ y₁ s z) 0) (fun z ↦ deriv (fun s ↦ y₂ s z) 0) x := by
  let u₁ : ℝ → ℝ := fun z ↦ deriv (fun s ↦ y₁ s z) 0
  let u₂ : ℝ → ℝ := fun z ↦ deriv (fun s ↦ y₂ s z) 0
  have h1 : HasDerivAt (fun s ↦ y₁ s x) (u₁ x) 0 :=
    ((contDiff_param_slice hy₁ x).differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ y₂ s x) (u₂ x) 0 :=
    ((contDiff_param_slice hy₂ x).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd1 : HasDerivAt (fun s ↦ deriv (y₁ s) x) (deriv u₁ x) 0 := by
    rw [← deriv_param_deriv_space hy₁ 0 x]
    exact ((contDiff_param_slice (smooth_uncurry_deriv_space hy₁) x).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ deriv (y₂ s) x) (deriv u₂ x) 0 := by
    rw [← deriv_param_deriv_space hy₂ 0 x]
    exact ((contDiff_param_slice (smooth_uncurry_deriv_space hy₂) x).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hW := (h1.fun_mul hd2).fun_sub (hd1.fun_mul h2)
  change deriv (fun s ↦ y₁ s x * deriv (y₂ s) x - deriv (y₁ s) x * y₂ s x) 0 = _
  rw [hW.deriv, dirDerivWronskian_apply]; dsimp [u₁, u₂]; ring

private theorem smooth_uncurry_planarWronskian {y₁ y₂ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁))
    (hy₂ : ContDiff ℝ ∞ (Function.uncurry y₂)) :
    ContDiff ℝ ∞ (Function.uncurry fun s x ↦ planarWronskian (y₁ s) (y₂ s) x) :=
  (hy₁.mul (smooth_uncurry_deriv_space hy₂)).sub ((smooth_uncurry_deriv_space hy₁).mul hy₂)

/-- Directional derivative of $\ln W$ along a smooth 1-parameter deformation
$(y_1(s, x), y_2(s, x))$ at $s = 0$. -/
theorem deriv_deform_log_planarWronskian {y₁ y₂ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁))
    (hy₂ : ContDiff ℝ ∞ (Function.uncurry y₂)) {x : ℝ}
    (hW : planarWronskian (y₁ 0) (y₂ 0) x ≠ 0) :
    deriv (fun s ↦ Real.log (planarWronskian (y₁ s) (y₂ s) x)) 0 =
      dirDerivLogWronskian (y₁ 0) (y₂ 0)
        (fun z ↦ deriv (fun s ↦ y₁ s z) 0) (fun z ↦ deriv (fun s ↦ y₂ s z) 0) x := by
  rw [deriv_deform_log_y1 (smooth_uncurry_planarWronskian hy₁ hy₂) hW,
    deriv_deform_planarWronskian hy₁ hy₂ x, dirDerivLogWronskian_apply]

/-- Directional derivative of the logarithmic derivative $W' / W$ along a smooth 1-parameter
deformation $(y_1(s, x), y_2(s, x))$ at $s = 0$: $u(W' / W) = (u(W) / W)'$. -/
theorem deriv_deform_logDeriv_planarWronskian {y₁ y₂ : ℝ → ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ (Function.uncurry y₁))
    (hy₂ : ContDiff ℝ ∞ (Function.uncurry y₂)) {x : ℝ}
    (hW : planarWronskian (y₁ 0) (y₂ 0) x ≠ 0) :
    deriv (fun s ↦ deriv (planarWronskian (y₁ s) (y₂ s)) x /
        planarWronskian (y₁ s) (y₂ s) x) 0 =
      deriv (dirDerivLogWronskian (y₁ 0) (y₂ 0)
        (fun z ↦ deriv (fun s ↦ y₁ s z) 0) (fun z ↦ deriv (fun s ↦ y₂ s z) 0)) x := by
  rw [deriv_deform_logDeriv_y1 (smooth_uncurry_planarWronskian hy₁ hy₂) hW]
  congr 1; ext z
  rw [deriv_deform_planarWronskian hy₁ hy₂ z, dirDerivLogWronskian_apply]

/-! ### Section 2: Guieu–Ovsienko / Adler–Gelfand–Dikii Symplectic Form -/

/-- The symmetric matrix $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ appearing in the
Guieu–Ovsienko formula for the Adler–Gelfand–Dikii symplectic structure. -/
def agdMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

theorem agdMatrix_def : agdMatrix = Matrix.of ![![2, 1], ![1, 2]] := by rfl

@[simp]
theorem agdMatrix_det : agdMatrix.det = 3 := by
  simp [agdMatrix, Matrix.det_fin_two_of]; norm_num

/-- The Cartan matrix $\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ of $\mathfrak{sl}_3$
associated with the Adler–Gelfand–Dikii Poisson bracket, inverse to `agdMatrix` up to factor $3$. -/
def agdPoissonMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]

@[simp]
theorem agdMatrix_mul_agdPoissonMatrix :
    agdMatrix * agdPoissonMatrix = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [agdMatrix, agdPoissonMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The Guieu–Ovsienko symplectic integral on $[0, T]$ in terms of the logarithmic variations
$(A_u, B_u)$ and $(A_v, B_v)$, where $d^{-1} u(a_1) = -A_u$, $d^{-1} u(a_2) = A_u - B_u$,
$v(a_1) = -A_v'$, and $v(a_2) = A_v' - B_v'$. -/
noncomputable def agdSymplecticIntegral (T : ℝ) (Au Bu Av Bv : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T,
    ((-Au x) * (2 * (-deriv Av x) + (deriv Av x - deriv Bv x)) +
      (Au x - Bu x) * ((-deriv Av x) + 2 * (deriv Av x - deriv Bv x)))

theorem agdSymplecticIntegral_def (T : ℝ) (Au Bu Av Bv : ℝ → ℝ) :
    agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T,
        ((-Au x) * (2 * (-deriv Av x) + (deriv Av x - deriv Bv x)) +
          (Au x - Bu x) * ((-deriv Av x) + 2 * (deriv Av x - deriv Bv x))) := by rfl

/-- Matrix-vector bilinear representation
$\int_0^T (-A_u, A_u - B_u) \, A \, (-A_v', A_v' - B_v')^T \, dx$ of `agdSymplecticIntegral`. -/
theorem agdSymplecticIntegral_eq_mulVec (T : ℝ) (Au Bu Av Bv : ℝ → ℝ) :
    agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T,
        dotProduct ![-Au x, Au x - Bu x]
          (agdMatrix.mulVec ![-deriv Av x, deriv Av x - deriv Bv x]) := by
  unfold agdSymplecticIntegral; congr 1; ext x
  simp [agdMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Expanded quadratic-derivative form of the Adler–Gelfand–Dikii symplectic integral:
$\omega(u, v) = \int_0^T (2 A_u A_v' - B_u A_v' - A_u B_v' + 2 B_u B_v') \, dx$. -/
theorem agdSymplecticIntegral_eq_expanded (T : ℝ) (Au Bu Av Bv : ℝ → ℝ) :
    agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T,
        (2 * Au x * deriv Av x - Bu x * deriv Av x - Au x * deriv Bv x +
          2 * Bu x * deriv Bv x) := by
  unfold agdSymplecticIntegral; congr 1; ext x; ring

/-- Integration by parts on $[0, T]$ for $C^1$ functions with matching endpoint values
$f(T) = f(0)$ and $g(T) = g(0)$. -/
theorem integral_mul_deriv_eq_neg_of_periodic_endpoints {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfT : f T = f 0) (hgT : g T = g 0) :
    (∫ x in (0 : ℝ)..T, f x * deriv g x) = -∫ x in (0 : ℝ)..T, deriv f x * g x := by
  have hdf : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt f (deriv f x) x :=
    fun x _ ↦ (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdg : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt g (deriv g x) x :=
    fun x _ ↦ (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdf hdg
    (hf.continuous_deriv_one.intervalIntegrable 0 T)
    (hg.continuous_deriv_one.intervalIntegrable 0 T), hfT, hgT, sub_self, zero_sub]

/-- Skew-symmetric wedge integrand $(A_u A_v' - A_v A_u') + (A_u' B_v - A_v' B_u) +
(B_u B_v' - B_u' B_v)$ obtained after integration by parts on $S^1$. -/
noncomputable def agdLogWedgeIntegrand (Au Bu Av Bv : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Au x * deriv Av x - Av x * deriv Au x) +
    (deriv Au x * Bv x - deriv Av x * Bu x) +
    (Bu x * deriv Bv x - deriv Bu x * Bv x)

theorem agdLogWedgeIntegrand_def (Au Bu Av Bv : ℝ → ℝ) :
    agdLogWedgeIntegrand Au Bu Av Bv = fun x ↦
      (Au x * deriv Av x - Av x * deriv Au x) +
        (deriv Au x * Bv x - deriv Av x * Bu x) +
        (Bu x * deriv Bv x - deriv Bu x * Bv x) := by rfl

@[simp, grind =]
theorem agdLogWedgeIntegrand_apply (Au Bu Av Bv : ℝ → ℝ) (x : ℝ) :
    agdLogWedgeIntegrand Au Bu Av Bv x =
      (Au x * deriv Av x - Av x * deriv Au x) +
        (deriv Au x * Bv x - deriv Av x * Bu x) +
        (Bu x * deriv Bv x - deriv Bu x * Bv x) := by rfl

theorem agdLogWedgeIntegrand_swap (Au Bu Av Bv : ℝ → ℝ) (x : ℝ) :
    agdLogWedgeIntegrand Av Bv Au Bu x = -agdLogWedgeIntegrand Au Bu Av Bv x := by
  simp only [agdLogWedgeIntegrand_apply]; ring

/-- Integration-by-parts identity rewriting `agdSymplecticIntegral` into the manifest
skew-symmetric form $\int_0^T ((A_u A_v' - A_v A_u') + (A_u' B_v - A_v' B_u) +
(B_u B_v' - B_u' B_v)) \, dx$ for $C^1$ functions with matching values at $0$ and $T$. -/
theorem agdSymplecticIntegral_eq_wedge_integral {T : ℝ} {Au Bu Av Bv : ℝ → ℝ}
    (hAu : ContDiff ℝ 1 Au) (hBu : ContDiff ℝ 1 Bu)
    (hAv : ContDiff ℝ 1 Av) (hBv : ContDiff ℝ 1 Bv)
    (hAuT : Au T = Au 0) (hBuT : Bu T = Bu 0)
    (hAvT : Av T = Av 0) (hBvT : Bv T = Bv 0) :
    agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T,
        ((Au x * deriv Av x - Av x * deriv Au x) +
          (deriv Au x * Bv x - deriv Av x * Bu x) +
          (Bu x * deriv Bv x - deriv Bu x * Bv x)) := by
  rw [agdSymplecticIntegral_eq_expanded]
  have ci1 : IntervalIntegrable (fun x ↦ Au x * deriv Av x) volume 0 T :=
    (hAu.continuous.mul hAv.continuous_deriv_one).intervalIntegrable 0 T
  have ci2 : IntervalIntegrable (fun x ↦ deriv Au x * Av x) volume 0 T :=
    (hAu.continuous_deriv_one.mul hAv.continuous).intervalIntegrable 0 T
  have ci3 : IntervalIntegrable (fun x ↦ Bu x * deriv Av x) volume 0 T :=
    (hBu.continuous.mul hAv.continuous_deriv_one).intervalIntegrable 0 T
  have ci4 : IntervalIntegrable (fun x ↦ Au x * deriv Bv x) volume 0 T :=
    (hAu.continuous.mul hBv.continuous_deriv_one).intervalIntegrable 0 T
  have ci5 : IntervalIntegrable (fun x ↦ deriv Au x * Bv x) volume 0 T :=
    (hAu.continuous_deriv_one.mul hBv.continuous).intervalIntegrable 0 T
  have ci6 : IntervalIntegrable (fun x ↦ Bu x * deriv Bv x) volume 0 T :=
    (hBu.continuous.mul hBv.continuous_deriv_one).intervalIntegrable 0 T
  have ci7 : IntervalIntegrable (fun x ↦ deriv Bu x * Bv x) volume 0 T :=
    (hBu.continuous_deriv_one.mul hBv.continuous).intervalIntegrable 0 T
  have hibp1 := integral_mul_deriv_eq_neg_of_periodic_endpoints hAu hAv hAuT hAvT
  have hibp2 := integral_mul_deriv_eq_neg_of_periodic_endpoints hAu hBv hAuT hBvT
  have hibp3 := integral_mul_deriv_eq_neg_of_periodic_endpoints hBu hBv hBuT hBvT
  have hlhs : (∫ x in (0 : ℝ)..T, (2 * Au x * deriv Av x - Bu x * deriv Av x -
      Au x * deriv Bv x + 2 * Bu x * deriv Bv x)) =
      2 * (∫ x in (0 : ℝ)..T, Au x * deriv Av x) - (∫ x in (0 : ℝ)..T, Bu x * deriv Av x) -
        (∫ x in (0 : ℝ)..T, Au x * deriv Bv x) + 2 * (∫ x in (0 : ℝ)..T, Bu x * deriv Bv x) := by
    rw [show (fun x ↦ 2 * Au x * deriv Av x - Bu x * deriv Av x - Au x * deriv Bv x +
          2 * Bu x * deriv Bv x) = fun x ↦ ((2 * (Au x * deriv Av x) - Bu x * deriv Av x) -
          Au x * deriv Bv x) + 2 * (Bu x * deriv Bv x) by ext x; ring,
      intervalIntegral.integral_add (((ci1.const_mul 2).sub ci3).sub ci4) (ci6.const_mul 2),
      intervalIntegral.integral_sub ((ci1.const_mul 2).sub ci3) ci4,
      intervalIntegral.integral_sub (ci1.const_mul 2) ci3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hrhs : (∫ x in (0 : ℝ)..T, ((Au x * deriv Av x - Av x * deriv Au x) +
      (deriv Au x * Bv x - deriv Av x * Bu x) + (Bu x * deriv Bv x - deriv Bu x * Bv x))) =
      ((∫ x in (0 : ℝ)..T, Au x * deriv Av x) - (∫ x in (0 : ℝ)..T, deriv Au x * Av x)) +
        ((∫ x in (0 : ℝ)..T, deriv Au x * Bv x) - (∫ x in (0 : ℝ)..T, Bu x * deriv Av x)) +
        ((∫ x in (0 : ℝ)..T, Bu x * deriv Bv x) - (∫ x in (0 : ℝ)..T, deriv Bu x * Bv x)) := by
    rw [show (fun x ↦ (Au x * deriv Av x - Av x * deriv Au x) +
          (deriv Au x * Bv x - deriv Av x * Bu x) + (Bu x * deriv Bv x - deriv Bu x * Bv x)) =
        fun x ↦ ((Au x * deriv Av x - deriv Au x * Av x) +
          (deriv Au x * Bv x - Bu x * deriv Av x)) + (Bu x * deriv Bv x - deriv Bu x * Bv x) by
          ext x; ring,
      intervalIntegral.integral_add ((ci1.sub ci2).add (ci5.sub ci3)) (ci6.sub ci7),
      intervalIntegral.integral_add (ci1.sub ci2) (ci5.sub ci3),
      intervalIntegral.integral_sub ci1 ci2, intervalIntegral.integral_sub ci5 ci3,
      intervalIntegral.integral_sub ci6 ci7]
  rw [hlhs, hrhs]; linarith [hibp1, hibp2, hibp3]

/-- Periodic specialization of `agdSymplecticIntegral_eq_wedge_integral`. -/
theorem agdSymplecticIntegral_eq_wedge_integral_of_periodic {T : ℝ} {Au Bu Av Bv : ℝ → ℝ}
    (hAu : ContDiff ℝ 1 Au) (hBu : ContDiff ℝ 1 Bu)
    (hAv : ContDiff ℝ 1 Av) (hBv : ContDiff ℝ 1 Bv)
    (hpAu : Function.Periodic Au T) (hpBu : Function.Periodic Bu T)
    (hpAv : Function.Periodic Av T) (hpBv : Function.Periodic Bv T) :
    agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T, agdLogWedgeIntegrand Au Bu Av Bv x := by
  have h0 : ∀ {f : ℝ → ℝ}, Function.Periodic f T → f T = f 0 := fun hf ↦ by simpa using hf 0
  simpa only [agdLogWedgeIntegrand_apply] using
    agdSymplecticIntegral_eq_wedge_integral hAu hBu hAv hBv
      (h0 hpAu) (h0 hpBu) (h0 hpAv) (h0 hpBv)

/-- Skew-symmetry of the Adler–Gelfand–Dikii symplectic integral on $C^1$ functions with matching
endpoint values at $0$ and $T$. -/
theorem agdSymplecticIntegral_skew {T : ℝ} {Au Bu Av Bv : ℝ → ℝ}
    (hAu : ContDiff ℝ 1 Au) (hBu : ContDiff ℝ 1 Bu)
    (hAv : ContDiff ℝ 1 Av) (hBv : ContDiff ℝ 1 Bv)
    (hAuT : Au T = Au 0) (hBuT : Bu T = Bu 0)
    (hAvT : Av T = Av 0) (hBvT : Bv T = Bv 0) :
    agdSymplecticIntegral T Av Bv Au Bu = -agdSymplecticIntegral T Au Bu Av Bv := by
  rw [agdSymplecticIntegral_eq_wedge_integral hAv hBv hAu hBu hAvT hBvT hAuT hBuT,
    agdSymplecticIntegral_eq_wedge_integral hAu hBu hAv hBv hAuT hBuT hAvT hBvT,
    ← intervalIntegral.integral_neg]
  congr 1; ext x; ring

/-- One-variable density of the Adler–Gelfand–Dikii 2-form in $(F, G)$ coordinates:
$\frac{dF \wedge dF_x}{F^2} +
\left(\frac{dF_x \wedge dG}{FG} - \frac{F_x \, dF \wedge dG}{F^2 G}\right)
+ \frac{dG \wedge dG_x}{G^2}$. -/
noncomputable def agdFormDensity (F G dFu dFv dGu dGv : ℝ → ℝ) (x : ℝ) : ℝ :=
  (dFu x * deriv dFv x - dFv x * deriv dFu x) / (F x) ^ 2 +
    ((deriv dFu x * dGv x - deriv dFv x * dGu x) / (F x * G x) -
      deriv F x * (dFu x * dGv x - dFv x * dGu x) / ((F x) ^ 2 * G x)) +
    (dGu x * deriv dGv x - dGv x * deriv dGu x) / (G x) ^ 2

theorem agdFormDensity_def (F G dFu dFv dGu dGv : ℝ → ℝ) :
    agdFormDensity F G dFu dFv dGu dGv = fun x ↦
      (dFu x * deriv dFv x - dFv x * deriv dFu x) / (F x) ^ 2 +
        ((deriv dFu x * dGv x - deriv dFv x * dGu x) / (F x * G x) -
          deriv F x * (dFu x * dGv x - dFv x * dGu x) / ((F x) ^ 2 * G x)) +
        (dGu x * deriv dGv x - dGv x * deriv dGu x) / (G x) ^ 2 := by rfl

@[simp, grind =]
theorem agdFormDensity_apply (F G dFu dFv dGu dGv : ℝ → ℝ) (x : ℝ) :
    agdFormDensity F G dFu dFv dGu dGv x =
      (dFu x * deriv dFv x - dFv x * deriv dFu x) / (F x) ^ 2 +
        ((deriv dFu x * dGv x - deriv dFv x * dGu x) / (F x * G x) -
          deriv F x * (dFu x * dGv x - dFv x * dGu x) / ((F x) ^ 2 * G x)) +
        (dGu x * deriv dGv x - dGv x * deriv dGu x) / (G x) ^ 2 := by rfl

theorem agdFormDensity_swap (F G dFu dFv dGu dGv : ℝ → ℝ) (x : ℝ) :
    agdFormDensity F G dFv dFu dGv dGu x = -agdFormDensity F G dFu dFv dGu dGv x := by
  simp only [agdFormDensity_apply]; ring

/-- Pointwise algebraic wedge-form identity expressing the integrand of the Adler–Gelfand–Dikii
form in terms of $(F, G)$ and their tangent variations $(dF_u, dG_u), (dF_v, dG_v)$ whenever
$F(x) \neq 0$ and $G(x) \neq 0$. -/
theorem agdLogWedgeIntegrand_div_eq_agdFormDensity
    {F G dFu dFv dGu dGv : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hdFu : DifferentiableAt ℝ dFu x) (hdFv : DifferentiableAt ℝ dFv x)
    (hdGu : DifferentiableAt ℝ dGu x) (hdGv : DifferentiableAt ℝ dGv x)
    (hFx : F x ≠ 0) (hGx : G x ≠ 0) :
    let Au := fun z ↦ dFu z / F z
    let Bu := fun z ↦ dGu z / G z
    let Av := fun z ↦ dFv z / F z
    let Bv := fun z ↦ dGv z / G z
    (Au x * deriv Av x - Av x * deriv Au x) +
      (deriv Au x * Bv x - deriv Av x * Bu x) +
      (Bu x * deriv Bv x - deriv Bu x * Bv x) =
      agdFormDensity F G dFu dFv dGu dGv x := by
  intro Au Bu Av Bv
  have hdAu : deriv Au x = (deriv dFu x * F x - dFu x * deriv F x) / (F x) ^ 2 :=
    (hdFu.hasDerivAt.fun_div hF.hasDerivAt hFx).deriv
  have hdAv : deriv Av x = (deriv dFv x * F x - dFv x * deriv F x) / (F x) ^ 2 :=
    (hdFv.hasDerivAt.fun_div hF.hasDerivAt hFx).deriv
  have hdBu : deriv Bu x = (deriv dGu x * G x - dGu x * deriv G x) / (G x) ^ 2 :=
    (hdGu.hasDerivAt.fun_div hG.hasDerivAt hGx).deriv
  have hdBv : deriv Bv x = (deriv dGv x * G x - dGv x * deriv G x) / (G x) ^ 2 :=
    (hdGv.hasDerivAt.fun_div hG.hasDerivAt hGx).deriv
  simp only [Au, Bu, Av, Bv, hdAu, hdAv, hdBu, hdBv, agdFormDensity_apply]
  field_simp [hFx, hGx]; ring

/-! ### Section 3: Hadamard Division and Removable-Singularity Smoothness -/

/-- First-order Hadamard lemma: if $f : \mathbb{R} \to \mathbb{R}$ is $C^\infty$ with $f(x_0) = 0$,
then $f(x) = (x - x_0) \int_0^1 f'(x_0 + t(x - x_0)) \, dt$, where the integral factor $g$ is
$C^\infty$ and satisfies $g(x_0) = f'(x_0)$ and $g'(x_0) = f''(x_0) / 2$. -/
theorem hadamard_first_order {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ} (hf0 : f x₀ = 0) :
    let g : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv f (x₀ + t * (x - x₀))
    ContDiff ℝ ∞ g ∧
      (∀ x, f x = (x - x₀) * g x) ∧
      g x₀ = deriv f x₀ ∧
      deriv g x₀ = deriv (deriv f) x₀ / 2 := by
  intro g
  have hdf : ContDiff ℝ ∞ (deriv f) := hf.iterate_deriv 1
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv f (x₀ + p.2 * (p.1 - x₀))) :=
    hdf.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  have hg_smooth : ContDiff ℝ ∞ g := ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞)) hF
  have hfac : ∀ x, f x = (x - x₀) * g x := fun x ↦ by
    have hftc : (∫ t in (0 : ℝ)..1, deriv f (x₀ + t * (x - x₀)) * (x - x₀)) =
        f (x₀ + 1 * (x - x₀)) - f (x₀ + 0 * (x - x₀)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ f (x₀ + s * (x - x₀))) (fun t _ ↦ ?_) ?_
      · have haff : HasDerivAt (fun s ↦ x₀ + s * (x - x₀)) (0 + 1 * (x - x₀)) t :=
          (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).mul_const (x - x₀))
        rw [zero_add, one_mul] at haff
        exact ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp t haff
      · exact ((hdf.continuous.comp (continuous_const.add
          (continuous_id.mul continuous_const))).mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_const, one_mul, add_sub_cancel, zero_mul, add_zero, hf0,
      sub_zero] at hftc
    dsimp [g]; linarith [hftc]
  have hdgx0 : deriv g x₀ = deriv (deriv f) x₀ / 2 := by
    have hdf_eq : deriv f = fun x ↦ g x + (x - x₀) * deriv g x := funext fun x ↦ by
      rw [funext hfac]
      have hmul : HasDerivAt (fun z ↦ (z - x₀) * g z) (1 * g x + (x - x₀) * deriv g x) x :=
        ((hasDerivAt_id x).sub_const x₀).fun_mul
          ((hg_smooth.differentiable (by simp)).differentiableAt.hasDerivAt)
      rw [hmul.deriv, one_mul]
    have hddf : deriv (deriv f) x₀ =
        deriv g x₀ + (1 * deriv g x₀ + (x₀ - x₀) * deriv (deriv g) x₀) := by
      rw [hdf_eq]
      have hg' := (hg_smooth.differentiable (by simp)).differentiableAt.hasDerivAt (x := x₀)
      have hg'' : HasDerivAt (deriv g) (deriv (deriv g) x₀) x₀ :=
        ((hg_smooth.iterate_deriv 1).differentiable (by simp)).differentiableAt.hasDerivAt
      exact (hg'.fun_add (((hasDerivAt_id x₀).sub_const x₀).fun_mul hg'')).deriv
    linarith
  exact ⟨hg_smooth, hfac, by simp [g], hdgx0⟩

/-- Second-order Hadamard lemma: if $f : \mathbb{R} \to \mathbb{R}$ is $C^\infty$ with
$f(x_0) = f'(x_0) = 0$, then $f(x) = (x - x_0)^2 g(x)$ for a $C^\infty$ function $g$ with
$g(x_0) = f''(x_0) / 2$. -/
theorem hadamard_second_order {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ}
    (hf0 : f x₀ = 0) (hdf0 : deriv f x₀ = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, f x = (x - x₀) ^ 2 * g x) ∧
      g x₀ = deriv (deriv f) x₀ / 2 := by
  let f₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv f (x₀ + t * (x - x₀))
  obtain ⟨hf₁_smooth, hf₁_eq, hf₁_0, hdf₁_0⟩ := hadamard_first_order hf hf0
  let g : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv f₁ (x₀ + t * (x - x₀))
  obtain ⟨hg_smooth, hg_eq, hgx0, -⟩ := hadamard_first_order hf₁_smooth (hf₁_0.trans hdf0)
  refine ⟨g, hg_smooth, fun x ↦ ?_, hgx0.trans hdf₁_0⟩
  have h1 : f x = (x - x₀) * f₁ x := hf₁_eq x
  have h2 : f₁ x = (x - x₀) * g x := hg_eq x
  rw [h1, h2]; ring

/-- Third-order Hadamard lemma: if $f : \mathbb{R} \to \mathbb{R}$ is $C^\infty$ with
$f(x_0) = f'(x_0) = f''(x_0) = 0$, then $f(x) = (x - x_0)^3 h(x)$ for a $C^\infty$ function $h$. -/
theorem hadamard_third_order {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : ℝ}
    (hf0 : f x₀ = 0) (hdf0 : deriv f x₀ = 0) (hddf0 : deriv (deriv f) x₀ = 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ x, f x = (x - x₀) ^ 3 * h x := by
  obtain ⟨g, hg_smooth, hg_eq, hgx0⟩ := hadamard_second_order hf hf0 hdf0
  have hgx0_zero : g x₀ = 0 := by rw [hgx0, hddf0, zero_div]
  let h : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv g (x₀ + t * (x - x₀))
  obtain ⟨hh_smooth, hh_eq, -, -⟩ := hadamard_first_order hg_smooth hgx0_zero
  refine ⟨h, hh_smooth, fun x ↦ ?_⟩
  have h1 : f x = (x - x₀) ^ 2 * g x := hg_eq x
  have h2 : g x = (x - x₀) * h x := hh_eq x
  rw [h1, h2]; ring

/-- Smooth removable-singularity division lemma for $T$-periodic functions: if `den` is smooth,
$T$-periodic ($T > 0$), strictly positive on $(0, T)$, and has a positive-curvature double zero at
$0$, while `num` is smooth, $T$-periodic, and has a triple zero at $0$, then the raw totalized
quotient `fun x ↦ num x / den x` is globally $C^\infty$ on all of $\mathbb{R}$, $T$-periodic, and
vanishes at $0$. -/
theorem div_triple_zero_double_zero_smooth {num den : ℝ → ℝ} {T : ℝ}
    (hnum : ContDiff ℝ ∞ num) (hden : ContDiff ℝ ∞ den)
    (hpnum : Function.Periodic num T) (hpden : Function.Periodic den T)
    (hT : 0 < T) (hden_pos : ∀ x, 0 < x → x < T → 0 < den x)
    (hden0 : den 0 = 0) (hdden0 : deriv den 0 = 0) (hddden0 : 0 < deriv (deriv den) 0)
    (hnum0 : num 0 = 0) (hdnum0 : deriv num 0 = 0) (hddnum0 : deriv (deriv num) 0 = 0) :
    ContDiff ℝ ∞ (fun x ↦ num x / den x) ∧
      Function.Periodic (fun x ↦ num x / den x) T ∧
      (fun x ↦ num x / den x) 0 = 0 := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x₀ ↦ ?_, fun x ↦ by simp only [hpnum x, hpden x],
    by simp [hnum0, hden0]⟩
  by_cases hne : den x₀ ≠ 0
  · exact hnum.contDiffAt.div hden.contDiffAt hne
  · push Not at hne
    let k : ℤ := ⌊x₀ / T⌋
    let r : ℝ := x₀ - k * T
    have hr_nonneg : 0 ≤ r := by
      have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (x₀ / T)) hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at hmul; dsimp [r, k]; linarith
    have hr_lt : r < T := by
      have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x₀ / T)) hT
      rw [div_mul_cancel₀ _ hT.ne', add_one_mul] at hmul; dsimp [r, k]; linarith
    have hden_r : den r = 0 := by dsimp [r]; rw [hpden.sub_int_mul_eq k, hne]
    have hx₀ : x₀ = k * T := by
      rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
      · dsimp [r] at hr0; linarith
      · exact False.elim ((hden_pos r hr_pos hr_lt).ne' hden_r)
    have hdden_x₀ : deriv den x₀ = 0 := by rw [hx₀, (periodic_deriv hpden).int_mul_eq k, hdden0]
    have hddden_x₀ : deriv (deriv den) x₀ ≠ 0 := by
      rw [hx₀, (periodic_deriv (periodic_deriv hpden)).int_mul_eq k]; exact hddden0.ne'
    have hnum_x₀ : num x₀ = 0 := by rw [hx₀, hpnum.int_mul_eq k, hnum0]
    have hdnum_x₀ : deriv num x₀ = 0 := by rw [hx₀, (periodic_deriv hpnum).int_mul_eq k, hdnum0]
    have hddnum_x₀ : deriv (deriv num) x₀ = 0 := by
      rw [hx₀, (periodic_deriv (periodic_deriv hpnum)).int_mul_eq k, hddnum0]
    obtain ⟨g, hg_smooth, hg_eq, hgx₀⟩ := hadamard_second_order hden hne hdden_x₀
    obtain ⟨h, hh_smooth, hh_eq⟩ := hadamard_third_order hnum hnum_x₀ hdnum_x₀ hddnum_x₀
    have hgx₀_ne : g x₀ ≠ 0 := hgx₀ ▸ div_ne_zero hddden_x₀ two_ne_zero
    let q_ext : ℝ → ℝ := fun x ↦ ((x - x₀) * h x) / g x
    have hq_ext : ContDiffAt ℝ ∞ q_ext x₀ :=
      (((contDiff_id.sub contDiff_const).mul hh_smooth).contDiffAt).div
        hg_smooth.contDiffAt hgx₀_ne
    refine hq_ext.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage hg_smooth.continuous).mem_nhds hgx₀_ne] with x _
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp [q_ext, hnum_x₀, hne]
    · dsimp [q_ext]
      rw [hh_eq x, hg_eq x, show (x - x₀) ^ 3 * h x = (x - x₀) ^ 2 * ((x - x₀) * h x) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 (sub_ne_zero.mpr hxx₀))]

/-- Global $C^\infty$ smoothness, $T$-periodicity, and basepoint vanishing of $A_u = u_1 / y_1$
under the flag basepoint normalization. -/
theorem contDiff_dirDerivLogY1_of_basepoint {y₁ u₁ : ℝ → ℝ} {T : ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hu₁ : ContDiff ℝ ∞ u₁)
    (hpy₁ : Function.Periodic y₁ T) (hpu₁ : Function.Periodic u₁ T)
    (hT : 0 < T) (hy₁_pos : ∀ x, 0 < x → x < T → 0 < y₁ x)
    (hy₁0 : y₁ 0 = 0) (hdy₁0 : deriv y₁ 0 = 0) (hddy₁0 : 0 < deriv (deriv y₁) 0)
    (hu₁0 : u₁ 0 = 0) (hdu₁0 : deriv u₁ 0 = 0) (hddu₁0 : deriv (deriv u₁) 0 = 0) :
    ContDiff ℝ ∞ (dirDerivLogY1 y₁ u₁) ∧
      Function.Periodic (dirDerivLogY1 y₁ u₁) T ∧
      dirDerivLogY1 y₁ u₁ 0 = 0 := by
  unfold dirDerivLogY1
  exact div_triple_zero_double_zero_smooth hu₁ hy₁ hpu₁ hpy₁ hT hy₁_pos hy₁0 hdy₁0 hddy₁0
    hu₁0 hdu₁0 hddu₁0

/-- Global $C^\infty$ smoothness, $T$-periodicity, and basepoint vanishing of $B_u = u(W) / W$
under the flag basepoint normalization. -/
theorem contDiff_dirDerivLogWronskian_of_basepoint {y₁ y₂ u₁ u₂ : ℝ → ℝ} {T : ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hpy₁ : Function.Periodic y₁ T) (hpy₂ : Function.Periodic y₂ T)
    (hpu₁ : Function.Periodic u₁ T) (hpu₂ : Function.Periodic u₂ T)
    (hT : 0 < T) (hW_pos : ∀ x, 0 < x → x < T → 0 < planarWronskian y₁ y₂ x)
    (hy₁0 : y₁ 0 = 0) (hdy₁0 : deriv y₁ 0 = 0) (hddy₁0 : deriv (deriv y₁) 0 = 1)
    (hy₂0 : y₂ 0 = 0) (hdy₂0 : deriv y₂ 0 = -1)
    (hu₁0 : u₁ 0 = 0) (hdu₁0 : deriv u₁ 0 = 0) (hddu₁0 : deriv (deriv u₁) 0 = 0)
    (hu₂0 : u₂ 0 = 0) (hdu₂0 : deriv u₂ 0 = 0) (hddu₂0 : deriv (deriv u₂) 0 = 0) :
    ContDiff ℝ ∞ (dirDerivLogWronskian y₁ y₂ u₁ u₂) ∧
      Function.Periodic (dirDerivLogWronskian y₁ y₂ u₁ u₂) T ∧
      dirDerivLogWronskian y₁ y₂ u₁ u₂ 0 = 0 := by
  unfold dirDerivLogWronskian
  obtain ⟨hW0, hdW0, hddW0⟩ :=
    planarWronskian_basepoint_jet hy₁ hy₂ hy₁0 hdy₁0 hddy₁0 hy₂0 hdy₂0
  obtain ⟨huW0, hduW0, hdduW0⟩ :=
    dirDerivWronskian_triple_zero hy₁ hy₂ hu₁ hu₂ hy₁0 hy₂0 hu₁0 hdu₁0 hddu₁0 hu₂0 hdu₂0 hddu₂0
  exact div_triple_zero_double_zero_smooth
    (contDiff_dirDerivWronskian hy₁ hy₂ hu₁ hu₂)
    (contDiff_planarWronskian hy₁ hy₂)
    (periodic_dirDerivWronskian hpy₁ hpy₂ hpu₁ hpu₂)
    (periodic_planarWronskian hpy₁ hpy₂)
    hT hW_pos hW0 hdW0 (by linarith) huW0 hduW0 hdduW0

/-! ### Section 4: Discrete Cluster 2-Form and Continuous Limit Asymptotics -/

/-- Elementary summand of the discrete cluster pre-symplectic 2-form on two adjacent South-East
diagonals $(x_i, y_i)$ evaluated on tangent variations $(dx_u, dy_u)$ and $(dx_v, dy_v)$. -/
noncomputable def clusterTwoFormSummand
    (xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v : ℝ) : ℝ :=
  (dxi1_u * dxi_v - dxi1_v * dxi_u) / (xi * xi1) +
    (dyi1_u * dyi_v - dyi1_v * dyi_u) / (yi * yi1) +
    (dxi_u * dyi_v - dxi_v * dyi_u) / (xi * yi) +
    (dyi_u * dxi1_v - dyi_v * dxi1_u) / (xi1 * yi)

theorem clusterTwoFormSummand_def
    (xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v : ℝ) :
    clusterTwoFormSummand xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v =
      (dxi1_u * dxi_v - dxi1_v * dxi_u) / (xi * xi1) +
        (dyi1_u * dyi_v - dyi1_v * dyi_u) / (yi * yi1) +
        (dxi_u * dyi_v - dxi_v * dyi_u) / (xi * yi) +
        (dyi_u * dxi1_v - dyi_v * dxi1_u) / (xi1 * yi) := by rfl

@[simp, grind =]
theorem clusterTwoFormSummand_apply
    (xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v : ℝ) :
    clusterTwoFormSummand xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v =
      (dxi1_u * dxi_v - dxi1_v * dxi_u) / (xi * xi1) +
        (dyi1_u * dyi_v - dyi1_v * dyi_u) / (yi * yi1) +
        (dxi_u * dyi_v - dxi_v * dyi_u) / (xi * yi) +
        (dyi_u * dxi1_v - dyi_v * dxi1_u) / (xi1 * yi) := by rfl

theorem clusterTwoFormSummand_swap
    (xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v : ℝ) :
    clusterTwoFormSummand xi xi1 yi yi1 dxi_v dxi1_v dyi_v dyi1_v dxi_u dxi1_u dyi_u dyi1_u =
      -clusterTwoFormSummand xi xi1 yi yi1 dxi_u dxi1_u dyi_u dyi1_u dxi_v dxi1_v dyi_v dyi1_v := by
  simp only [clusterTwoFormSummand_apply]; ring

/-- Lattice-substituted cluster 2-form summand at $p = (x, y)$ with coordinate step $2\varepsilon$:
$x_i = F(x - \varepsilon, y - \varepsilon)$, $x_{i+1} = F(x + \varepsilon, y - \varepsilon)$,
$y_i = G(x, y)$, and $y_{i+1} = G(x + 2\varepsilon, y)$. -/
noncomputable def clusterLatticeSummand
    (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) : ℝ :=
  clusterTwoFormSummand
    (F (p.1 - ε, p.2 - ε)) (F (p.1 + ε, p.2 - ε)) (G p) (G (p.1 + 2 * ε, p.2))
    (dFu (p.1 - ε, p.2 - ε)) (dFu (p.1 + ε, p.2 - ε)) (dGu p) (dGu (p.1 + 2 * ε, p.2))
    (dFv (p.1 - ε, p.2 - ε)) (dFv (p.1 + ε, p.2 - ε)) (dGv p) (dGv (p.1 + 2 * ε, p.2))

theorem clusterLatticeSummand_def (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    clusterLatticeSummand F G dFu dFv dGu dGv p = fun ε ↦
      clusterTwoFormSummand
        (F (p.1 - ε, p.2 - ε)) (F (p.1 + ε, p.2 - ε)) (G p) (G (p.1 + 2 * ε, p.2))
        (dFu (p.1 - ε, p.2 - ε)) (dFu (p.1 + ε, p.2 - ε)) (dGu p) (dGu (p.1 + 2 * ε, p.2))
        (dFv (p.1 - ε, p.2 - ε)) (dFv (p.1 + ε, p.2 - ε)) (dGv p) (dGv (p.1 + 2 * ε, p.2)) := by
  rfl

@[simp, grind =]
theorem clusterLatticeSummand_apply (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ε : ℝ) :
    clusterLatticeSummand F G dFu dFv dGu dGv p ε =
      clusterTwoFormSummand
        (F (p.1 - ε, p.2 - ε)) (F (p.1 + ε, p.2 - ε)) (G p) (G (p.1 + 2 * ε, p.2))
        (dFu (p.1 - ε, p.2 - ε)) (dFu (p.1 + ε, p.2 - ε)) (dGu p) (dGu (p.1 + 2 * ε, p.2))
        (dFv (p.1 - ε, p.2 - ε)) (dFv (p.1 + ε, p.2 - ε)) (dGv p) (dGv (p.1 + 2 * ε, p.2)) := by
  rfl

/-- Two-variable Adler–Gelfand–Dikii 2-form density evaluated along the horizontal slice through
$p = (x, y)$. -/
noncomputable def agdFormDensity2D (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  agdFormDensity (fun z ↦ F (z, p.2)) (fun z ↦ G (z, p.2))
    (fun z ↦ dFu (z, p.2)) (fun z ↦ dFv (z, p.2))
    (fun z ↦ dGu (z, p.2)) (fun z ↦ dGv (z, p.2)) p.1

theorem agdFormDensity2D_def (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) :
    agdFormDensity2D F G dFu dFv dGu dGv = fun p ↦
      agdFormDensity (fun z ↦ F (z, p.2)) (fun z ↦ G (z, p.2))
        (fun z ↦ dFu (z, p.2)) (fun z ↦ dFv (z, p.2))
        (fun z ↦ dGu (z, p.2)) (fun z ↦ dGv (z, p.2)) p.1 := by rfl

@[simp, grind =]
theorem agdFormDensity2D_apply (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    agdFormDensity2D F G dFu dFv dGu dGv p =
      agdFormDensity (fun z ↦ F (z, p.2)) (fun z ↦ G (z, p.2))
        (fun z ↦ dFu (z, p.2)) (fun z ↦ dFv (z, p.2))
        (fun z ↦ dGu (z, p.2)) (fun z ↦ dGv (z, p.2)) p.1 := by rfl

/-- At $\varepsilon = 0$, the constant term of the lattice-substituted cluster 2-form summand
vanishes identically. -/
theorem clusterLatticeSummand_zero (F G dFu dFv dGu dGv : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    clusterLatticeSummand F G dFu dFv dGu dGv p 0 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [clusterLatticeSummand_apply, clusterTwoFormSummand_apply, sub_zero, add_zero, mul_zero]
  ring

private theorem fderiv_apply_one_zero {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    fderiv ℝ Φ (x, y) (1, 0) = deriv (fun z ↦ Φ (z, y)) x :=
  ((hΦ.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv).symm

private theorem hasDerivAt_ray_zero {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) (a b : ℝ) :
    HasDerivAt (fun ε ↦ Φ (x + a * ε, y + b * ε))
      (a * deriv (fun z ↦ Φ (z, y)) x + b * fderiv ℝ Φ (x, y) (0, 1)) 0 := by
  have h1 : HasDerivAt (fun ε ↦ x + a * ε) (0 + a * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have h2 : HasDerivAt (fun ε ↦ y + b * ε) (0 + b * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul b)
  rw [zero_add, mul_one] at h1 h2
  have h0 : (x + a * (0 : ℝ), y + b * (0 : ℝ)) = (x, y) := by simp
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x, y)) (x + a * 0, y + b * 0) := h0 ▸ hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun ε ↦ Φ (x + a * ε, y + b * ε)) (fderiv ℝ Φ (x, y) (a, b)) 0 :=
    hΦ'.comp_hasDerivAt (0 : ℝ) (h1.prodMk h2)
  have hval : fderiv ℝ Φ (x, y) (a, b) =
      a * deriv (fun z ↦ Φ (z, y)) x + b * fderiv ℝ Φ (x, y) (0, 1) := by
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fderiv_apply_one_zero hΦ]
  rwa [hval] at hcomp

private theorem hasDerivAt_shift_sub_sub {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    HasDerivAt (fun ε ↦ Φ (x - ε, y - ε))
      (-deriv (fun z ↦ Φ (z, y)) x - fderiv ℝ Φ (x, y) (0, 1)) 0 := by
  have h := hasDerivAt_ray_zero hΦ (-1) (-1)
  rwa [show (fun ε ↦ Φ (x + -1 * ε, y + -1 * ε)) = fun ε ↦ Φ (x - ε, y - ε) by
      ext ε; congr 1; ext <;> ring,
    show (-1 : ℝ) * deriv (fun z ↦ Φ (z, y)) x + -1 * fderiv ℝ Φ (x, y) (0, 1) =
      -deriv (fun z ↦ Φ (z, y)) x - fderiv ℝ Φ (x, y) (0, 1) by ring] at h

private theorem hasDerivAt_shift_add_sub {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    HasDerivAt (fun ε ↦ Φ (x + ε, y - ε))
      (deriv (fun z ↦ Φ (z, y)) x - fderiv ℝ Φ (x, y) (0, 1)) 0 := by
  have h := hasDerivAt_ray_zero hΦ 1 (-1)
  rwa [show (fun ε ↦ Φ (x + 1 * ε, y + -1 * ε)) = fun ε ↦ Φ (x + ε, y - ε) by
      ext ε; congr 1; ext <;> ring,
    show (1 : ℝ) * deriv (fun z ↦ Φ (z, y)) x + -1 * fderiv ℝ Φ (x, y) (0, 1) =
      deriv (fun z ↦ Φ (z, y)) x - fderiv ℝ Φ (x, y) (0, 1) by ring] at h

private theorem hasDerivAt_shift_two_add {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    HasDerivAt (fun ε ↦ Φ (x + 2 * ε, y)) (2 * deriv (fun z ↦ Φ (z, y)) x) 0 := by
  have h := hasDerivAt_ray_zero hΦ 2 0
  rwa [show (fun ε ↦ Φ (x + 2 * ε, y + 0 * ε)) = fun ε ↦ Φ (x + 2 * ε, y) by
      ext ε; congr 1; ext <;> ring,
    show (2 : ℝ) * deriv (fun z ↦ Φ (z, y)) x + 0 * fderiv ℝ Φ (x, y) (0, 1) =
      2 * deriv (fun z ↦ Φ (z, y)) x by ring] at h

/-- Exact $\varepsilon \to 0$ Taylor derivative of the lattice-substituted cluster 2-form summand:
its derivative with respect to $\varepsilon$ at $\varepsilon = 0$ equals $-2$ times the
Adler–Gelfand–Dikii 2-form density. -/
theorem hasDerivAt_clusterLatticeSummand_zero
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) (hG : DifferentiableAt ℝ G (x, y))
    (hdFu : DifferentiableAt ℝ dFu (x, y)) (hdFv : DifferentiableAt ℝ dFv (x, y))
    (hdGu : DifferentiableAt ℝ dGu (x, y)) (hdGv : DifferentiableAt ℝ dGv (x, y))
    (hFxy : F (x, y) ≠ 0) (hGxy : G (x, y) ≠ 0) :
    HasDerivAt (clusterLatticeSummand F G dFu dFv dGu dGv (x, y))
      (-2 * agdFormDensity2D F G dFu dFv dGu dGv (x, y)) 0 := by
  have ht1 := (((hasDerivAt_shift_add_sub hdFu).fun_mul (hasDerivAt_shift_sub_sub hdFv)).fun_sub
    ((hasDerivAt_shift_add_sub hdFv).fun_mul (hasDerivAt_shift_sub_sub hdFu))).fun_div
    ((hasDerivAt_shift_sub_sub hF).fun_mul (hasDerivAt_shift_add_sub hF))
    (by simpa using mul_ne_zero hFxy hFxy)
  have ht2 := (((hasDerivAt_shift_two_add hdGu).fun_mul (hasDerivAt_const 0 (dGv (x, y)))).fun_sub
    ((hasDerivAt_shift_two_add hdGv).fun_mul (hasDerivAt_const 0 (dGu (x, y))))).fun_div
    ((hasDerivAt_const 0 (G (x, y))).fun_mul (hasDerivAt_shift_two_add hG))
    (by simpa using mul_ne_zero hGxy hGxy)
  have ht3 := (((hasDerivAt_shift_sub_sub hdFu).fun_mul (hasDerivAt_const 0 (dGv (x, y)))).fun_sub
    ((hasDerivAt_shift_sub_sub hdFv).fun_mul (hasDerivAt_const 0 (dGu (x, y))))).fun_div
    ((hasDerivAt_shift_sub_sub hF).fun_mul (hasDerivAt_const 0 (G (x, y))))
    (by simpa using mul_ne_zero hFxy hGxy)
  have ht4 := (((hasDerivAt_const 0 (dGu (x, y))).fun_mul (hasDerivAt_shift_add_sub hdFv)).fun_sub
    ((hasDerivAt_const 0 (dGv (x, y))).fun_mul (hasDerivAt_shift_add_sub hdFu))).fun_div
    ((hasDerivAt_shift_add_sub hF).fun_mul (hasDerivAt_const 0 (G (x, y))))
    (by simpa using mul_ne_zero hFxy hGxy)
  have hsum : HasDerivAt (clusterLatticeSummand F G dFu dFv dGu dGv (x, y)) _ 0 :=
    ((ht1.fun_add ht2).fun_add ht3).fun_add ht4
  convert hsum using 1
  simp only [agdFormDensity2D_apply, agdFormDensity_apply, sub_zero, add_zero, mul_zero]
  field_simp [hFxy, hGxy]; ring

/-- Derivative formula at $\varepsilon = 0$ for `clusterLatticeSummand`. -/
theorem deriv_clusterLatticeSummand_zero
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) (hG : DifferentiableAt ℝ G (x, y))
    (hdFu : DifferentiableAt ℝ dFu (x, y)) (hdFv : DifferentiableAt ℝ dFv (x, y))
    (hdGu : DifferentiableAt ℝ dGu (x, y)) (hdGv : DifferentiableAt ℝ dGv (x, y))
    (hFxy : F (x, y) ≠ 0) (hGxy : G (x, y) ≠ 0) :
    deriv (clusterLatticeSummand F G dFu dFv dGu dGv (x, y)) 0 =
      -2 * agdFormDensity2D F G dFu dFv dGu dGv (x, y) :=
  (hasDerivAt_clusterLatticeSummand_zero hF hG hdFu hdFv hdGu hdGv hFxy hGxy).deriv

/-- Slope limit $\lim_{\varepsilon \to 0, \varepsilon \neq 0} \varepsilon^{-1}
\mathrm{clusterLatticeSummand}(\varepsilon) = -2 \, \mathrm{agdFormDensity2D}$. -/
theorem tendsto_clusterLatticeSummand_div_eps
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) (hG : DifferentiableAt ℝ G (x, y))
    (hdFu : DifferentiableAt ℝ dFu (x, y)) (hdFv : DifferentiableAt ℝ dFv (x, y))
    (hdGu : DifferentiableAt ℝ dGu (x, y)) (hdGv : DifferentiableAt ℝ dGv (x, y))
    (hFxy : F (x, y) ≠ 0) (hGxy : G (x, y) ≠ 0) :
    Tendsto (fun ε ↦ clusterLatticeSummand F G dFu dFv dGu dGv (x, y) ε / ε)
      (𝓝[≠] 0) (𝓝 (-2 * agdFormDensity2D F G dFu dFv dGu dGv (x, y))) := by
  have hsl := (hasDerivAt_clusterLatticeSummand_zero hF hG hdFu hdFv hdGu hdGv hFxy
    hGxy).tendsto_slope_zero
  simpa only [clusterLatticeSummand_zero, zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div] using hsl

/-! #### Compact-Interval Riemann-Sum Convergence and Exhaustion Limit -/

/-- Left-endpoint Riemann sums of a continuous function on $[a, b]$ ($a \le b$) converge to the
interval integral $\int_a^b f(x) \, dx$ as the mesh count $M \to \infty$. -/
theorem tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto
      (fun M : ℕ ↦ ∑ k : Fin M, ((b - a) / (M : ℝ)) * f (a + (k : ℝ) * ((b - a) / (M : ℝ))))
      atTop (𝓝 (∫ x in a..b, f x)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  rw [Metric.tendsto_atTop]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
      (ε / (2 * (b - a))) (div_pos hε (mul_pos two_pos hba))
  refine ⟨max 1 (⌈(b - a) / δ⌉₊ + 1), fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hM)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos hba hMR_pos
  have hh_lt : h < δ := by
    have hlt_M : (b - a) / δ < (M : ℝ) :=
      (Nat.le_ceil _).trans_lt ((lt_add_one _).trans_le
        (by exact_mod_cast (le_max_right _ _).trans hM))
    exact (div_lt_iff₀ hMR_pos).mpr ((mul_comm δ (M : ℝ)) ▸ (div_lt_iff₀ hδ).mp hlt_M)
  have hgrid_mem : ∀ k : ℕ, k ≤ M → a + (k : ℝ) * h ∈ Icc a b := fun k hk ↦ by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le), ?_⟩
    have hkR := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
    rw [show (M : ℝ) * h = b - a from mul_div_cancel₀ (b - a) hMR_pos.ne'] at hkR; linarith
  have hint_all : IntervalIntegrable f volume a b :=
    (hf.mono (by rw [Set.uIcc_of_le hab_lt.le])).intervalIntegrable
  let pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hpts_le : ∀ k : ℕ, pts k ≤ pts (k + 1) := fun k ↦ by dsimp [pts]; push_cast; linarith
  have hint_sub : ∀ k < M, IntervalIntegrable f volume (pts k) (pts (k + 1)) := fun k hk ↦
    hint_all.mono_set (Set.uIcc_subset_uIcc
      ((Set.uIcc_of_le hab_lt.le).symm ▸ hgrid_mem k hk.le)
      ((Set.uIcc_of_le hab_lt.le).symm ▸ hgrid_mem (k + 1) hk))
  have hsum_int : (∫ x in a..b, f x) =
      ∑ k : Fin M, ∫ x in pts k..pts ((k : ℕ) + 1), f x := by
    have h0 : pts 0 = a := by simp [pts]
    have hM_end : pts M = b := by dsimp [pts, h]; rw [mul_div_cancel₀ _ hMR_pos.ne']; ring
    rw [← h0, ← hM_end, ← intervalIntegral.sum_integral_adjacent_intervals hint_sub,
      ← Fin.sum_univ_eq_sum_range]
  have hsum_riem : (∑ k : Fin M, h * f (pts k)) =
      ∑ k : Fin M, ∫ _ in pts k..pts ((k : ℕ) + 1), f (pts k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show pts ((k : ℕ) + 1) - pts k = h by dsimp [pts]; push_cast; ring]
  rw [Real.dist_eq, hsum_int]
  change |∑ k : Fin M, h * f (pts k) - ∑ k : Fin M, ∫ x in pts k..pts ((k : ℕ) + 1), f x| < ε
  rw [hsum_riem, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k : Fin M,
      |(∫ _ in pts k..pts ((k : ℕ) + 1), f (pts k)) -
          ∫ x in pts k..pts ((k : ℕ) + 1), f x| ≤ (ε / (2 * (b - a))) * h := fun k ↦ by
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k k.isLt)]
    have hbnd : ‖∫ x in pts k..pts ((k : ℕ) + 1), (f (pts k) - f x)‖ ≤
        (ε / (2 * (b - a))) * |pts ((k : ℕ) + 1) - pts k| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le (hpts_le k)] at hx
      have hx_mem : x ∈ Icc a b :=
        ⟨(hgrid_mem k k.isLt.le).1.trans hx.1.le, hx.2.trans (hgrid_mem (k + 1) k.isLt).2⟩
      have hdist : dist (pts k) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
        have hstep : pts ((k : ℕ) + 1) - pts k = h := by dsimp [pts]; push_cast; ring
        linarith [hx.2]
      exact (huc (pts k) (hgrid_mem k k.isLt.le) x hx_mem hdist).le
    have hstep : |pts ((k : ℕ) + 1) - pts k| = h := by
      rw [show pts ((k : ℕ) + 1) - pts k = h by dsimp [pts]; push_cast; ring, abs_of_pos hh_pos]
    simpa only [Real.norm_eq_abs, hstep] using hbnd
  calc |∑ k : Fin M, ((∫ _ in pts k..pts ((k : ℕ) + 1), f (pts k)) -
          ∫ x in pts k..pts ((k : ℕ) + 1), f x)|
      ≤ ∑ k : Fin M, |(∫ _ in pts k..pts ((k : ℕ) + 1), f (pts k)) -
          ∫ x in pts k..pts ((k : ℕ) + 1), f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin M, (ε / (2 * (b - a))) * h := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (M : ℝ) * ((ε / (2 * (b - a))) * h) := by simp
    _ = ε / 2 := by dsimp [h]; field_simp [hMR_pos.ne', hba.ne']
    _ < ε := half_lt_self hε

private theorem uniform_quadratic_cluster_bound
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdFu : ContDiff ℝ ∞ dFu) (hdFv : ContDiff ℝ ∞ dFv)
    (hdGu : ContDiff ℝ ∞ dGu) (hdGv : ContDiff ℝ ∞ dGv)
    {a b y₀ : ℝ} (hab : a ≤ b)
    (hF_pos : ∀ x ∈ Icc a b, 0 < F (x, y₀))
    (hG_pos : ∀ x ∈ Icc a b, 0 < G (x, y₀)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ Icc a b, ∀ ε ∈ Icc 0 r,
      |clusterLatticeSummand F G dFu dFv dGu dGv (x, y₀) ε -
          ε * (-2 * agdFormDensity2D F G dFu dFv dGu dGv (x, y₀))| ≤ C * ε ^ 2 := by
  let s1 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 - q.2, y₀ - q.2)
  let s2 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + q.2, y₀ - q.2)
  let s3 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, y₀)
  let s4 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + 2 * q.2, y₀)
  have hs1 : ContDiff ℝ ∞ s1 :=
    (contDiff_fst.sub contDiff_snd).prodMk (contDiff_const.sub contDiff_snd)
  have hs2 : ContDiff ℝ ∞ s2 :=
    (contDiff_fst.add contDiff_snd).prodMk (contDiff_const.sub contDiff_snd)
  have hs3 : ContDiff ℝ ∞ s3 := contDiff_fst.prodMk contDiff_const
  have hs4 : ContDiff ℝ ∞ s4 :=
    (contDiff_fst.add (contDiff_const.mul contDiff_snd)).prodMk contDiff_const
  let D : ℝ × ℝ → ℝ := fun q ↦ F (s1 q) * F (s2 q) * G (s3 q) * G (s4 q)
  have hD : ContDiff ℝ ∞ D :=
    (((hF.comp hs1).mul (hF.comp hs2)).mul (hG.comp hs3)).mul (hG.comp hs4)
  have hD0_pos : ∀ x ∈ Icc a b, 0 < D (x, 0) := fun x hx ↦ by
    have := hF_pos x hx; have := hG_pos x hx
    dsimp [D, s1, s2, s3, s4]; simp only [sub_zero, add_zero, mul_zero]; positivity
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hD.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hucD⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      hD.continuous.continuousOn) (D (x_min, 0) / 2) (half_pos (hD0_pos x_min hx_min_mem))
  let r : ℝ := min (1 / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ₁_pos)
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-r) r
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | D q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hD.continuous
  have hKU : K ⊆ U := by
    rintro ⟨x, ε⟩ ⟨hx, hε⟩
    have hr1 : r ≤ 1 / 2 := min_le_left _ _; have hrδ : r ≤ δ₁ / 2 := min_le_right _ _
    have hdist : dist (x, ε) (x, (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg ε)]
      linarith [abs_le.mpr hε]
    have hclose := hucD (x, ε) ⟨hx, by linarith [hε.1], by linarith [hε.2]⟩
      (x, 0) ⟨hx, by norm_num, by norm_num⟩ hdist
    rw [Real.dist_eq] at hclose
    have hmin_x : D (x_min, 0) ≤ D (x, 0) := hx_min hx
    exact (by linarith [hmin_x, hD0_pos x_min hx_min_mem, (abs_lt.mp hclose).1] : 0 < D (x, ε)).ne'
  let Ψ : ℝ × ℝ → ℝ := fun q ↦ clusterLatticeSummand F G dFu dFv dGu dGv (q.1, y₀) q.2
  have hΨ_U : ContDiffOn ℝ ∞ Ψ U := by
    have hF1 : ∀ q ∈ U, F (s1 q) ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have hF2 : ∀ q ∈ U, F (s2 q) ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have hG3 : ∀ q ∈ U, G (s3 q) ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have hG4 : ∀ q ∈ U, G (s4 q) ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have qdiv : ∀ {A B P Q : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
        ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q → (∀ q ∈ U, P q ≠ 0) → (∀ q ∈ U, Q q ≠ 0) →
        ContDiffOn ℝ ∞ (fun q ↦ (A q - B q) / (P q * Q q)) U :=
      fun hA hB hP hQ hPn hQn ↦ ((hA.sub hB).contDiffOn).div ((hP.mul hQ).contDiffOn)
        (fun q hq ↦ mul_ne_zero (hPn q hq) (hQn q hq))
    exact (((qdiv ((hdFu.comp hs2).mul (hdFv.comp hs1)) ((hdFv.comp hs2).mul (hdFu.comp hs1))
        (hF.comp hs1) (hF.comp hs2) hF1 hF2).add
      (qdiv ((hdGu.comp hs4).mul (hdGv.comp hs3)) ((hdGv.comp hs4).mul (hdGu.comp hs3))
        (hG.comp hs3) (hG.comp hs4) hG3 hG4)).add
      (qdiv ((hdFu.comp hs1).mul (hdGv.comp hs3)) ((hdFv.comp hs1).mul (hdGu.comp hs3))
        (hF.comp hs1) (hG.comp hs3) hF1 hG3)).add
      (qdiv ((hdGu.comp hs3).mul (hdFv.comp hs2)) ((hdGv.comp hs3).mul (hdFu.comp hs2))
        (hF.comp hs2) (hG.comp hs3) hF2 hG3)
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let Ψ₁ : ℝ × ℝ → ℝ := fun q ↦ ev (fderiv ℝ Ψ q)
  let Ψ₂ : ℝ × ℝ → ℝ := fun q ↦ ev (fderiv ℝ Ψ₁ q)
  have hΨ₁_U : ContDiffOn ℝ ∞ Ψ₁ U :=
    ev.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hΨ_U).2
  have hΨ₂_U : ContDiffOn ℝ ∞ Ψ₂ U :=
    ev.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hΨ₁_U).2
  obtain ⟨q_max, -, hq_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(a, 0), left_mem_Icc.mpr hab, by linarith, by linarith⟩ (hΨ₂_U.continuousOn.norm.mono hKU)
  let C : ℝ := ‖Ψ₂ q_max‖
  refine ⟨r, hr_pos, C, norm_nonneg _, fun x hx ε hε ↦ ?_⟩
  have hsub_K : ∀ t ∈ Icc 0 ε, (x, t) ∈ K := fun t ht ↦ ⟨hx, by linarith [ht.1], ht.2.trans hε.2⟩
  have hd_Ψ : ∀ t ∈ Icc 0 ε, HasDerivAt (fun s ↦ Ψ (x, s)) (Ψ₁ (x, t)) t := fun t ht ↦
    (((hΨ_U.contDiffAt (hU_open.mem_nhds (hKU (hsub_K t ht)))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hd_Ψ₁ : ∀ t ∈ Icc 0 ε, HasDerivAt (fun s ↦ Ψ₁ (x, s)) (Ψ₂ (x, t)) t := fun t ht ↦
    (((hΨ₁_U.contDiffAt (hU_open.mem_nhds (hKU (hsub_K t ht)))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have da : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → DifferentiableAt ℝ Φ (x, y₀) :=
    fun hΦ ↦ (hΦ.differentiable (by simp)).differentiableAt
  have hΨ₁_zero : Ψ₁ (x, 0) = -2 * agdFormDensity2D F G dFu dFv dGu dGv (x, y₀) :=
    (hd_Ψ 0 ⟨le_rfl, hε.1⟩).unique (hasDerivAt_clusterLatticeSummand_zero
      (da hF) (da hG) (da hdFu) (da hdFv) (da hdGu) (da hdGv) (hF_pos x hx).ne' (hG_pos x hx).ne')
  have hbnd₁ : ∀ t ∈ Icc 0 ε, ‖Ψ₁ (x, t) - Ψ₁ (x, 0)‖ ≤ C * ε := fun t ht ↦
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hd_Ψ₁ s hs).hasDerivWithinAt) (fun s hs ↦ hq_max (hsub_K s hs))
      (convex_Icc 0 ε) ⟨le_rfl, hε.1⟩ ht).trans
      (mul_le_mul_of_nonneg_left
        (by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2) (norm_nonneg _))
  let φ : ℝ → ℝ := fun t ↦ Ψ (x, t) - t * Ψ₁ (x, 0)
  have hd_φ : ∀ t ∈ Icc 0 ε, HasDerivWithinAt φ (Ψ₁ (x, t) - Ψ₁ (x, 0)) (Icc 0 ε) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s ↦ s * Ψ₁ (x, 0)) (1 * Ψ₁ (x, 0)) t :=
      (hasDerivAt_id t).mul_const (Ψ₁ (x, 0))
    rw [one_mul] at hlin; exact ((hd_Ψ t ht).fun_sub hlin).hasDerivWithinAt
  have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd_φ hbnd₁ (convex_Icc 0 ε) ⟨le_rfl, hε.1⟩ ⟨hε.1, le_rfl⟩
  have hφ0 : φ 0 = 0 := by simp only [φ, Ψ, zero_mul, sub_zero, clusterLatticeSummand_zero]
  rw [hφ0, sub_zero, show ‖ε - (0 : ℝ)‖ = ε by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hε.1],
    Real.norm_eq_abs] at hmvt₂
  dsimp [φ, Ψ] at hmvt₂; rw [hΨ₁_zero] at hmvt₂
  linarith [hmvt₂, show C * ε * ε = C * ε ^ 2 by ring]

private theorem continuousOn_agdFormDensity2D_slice
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdFu : ContDiff ℝ ∞ dFu) (hdFv : ContDiff ℝ ∞ dFv)
    (hdGu : ContDiff ℝ ∞ dGu) (hdGv : ContDiff ℝ ∞ dGv)
    {s : Set ℝ} {y₀ : ℝ}
    (hF_ne : ∀ x ∈ s, F (x, y₀) ≠ 0) (hG_ne : ∀ x ∈ s, G (x, y₀) ≠ 0) :
    ContinuousOn (fun x ↦ agdFormDensity2D F G dFu dFv dGu dGv (x, y₀)) s := by
  have c0 : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ContinuousOn (fun x ↦ Φ (x, y₀)) s :=
    fun hΦ ↦ (hΦ.comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
  have c1 : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ContinuousOn (deriv fun x ↦ Φ (x, y₀)) s :=
    fun hΦ ↦ ((hΦ.comp (contDiff_id.prodMk contDiff_const)).iterate_deriv 1).continuous.continuousOn
  exact (((((c0 hdFu).mul (c1 hdFv)).sub ((c0 hdFv).mul (c1 hdFu))).div ((c0 hF).pow 2)
      (fun x hx ↦ pow_ne_zero 2 (hF_ne x hx))).add
    (((((c1 hdFu).mul (c0 hdGv)).sub ((c1 hdFv).mul (c0 hdGu))).div ((c0 hF).mul (c0 hG))
        (fun x hx ↦ mul_ne_zero (hF_ne x hx) (hG_ne x hx))).sub
      (((c1 hF).mul (((c0 hdFu).mul (c0 hdGv)).sub ((c0 hdFv).mul (c0 hdGu)))).div
        (((c0 hF).pow 2).mul (c0 hG))
        (fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (hF_ne x hx)) (hG_ne x hx))))).add
    ((((c0 hdGu).mul (c1 hdGv)).sub ((c0 hdGv).mul (c1 hdGu))).div ((c0 hG).pow 2)
      (fun x hx ↦ pow_ne_zero 2 (hG_ne x hx)))

/-- Uniform compact-interval continuous limit of the discrete cluster 2-form: on any compact
interval $[a, b]$ ($a \le b$) along which $F(x, y_0) > 0$ and $G(x, y_0) > 0$, the discrete sum
with mesh step $2\varepsilon_M = (b - a) / M$ converges as $M \to \infty$ to
$-\int_a^b \mathrm{agdFormDensity2D}(x, y_0) \, dx$. -/
theorem tendsto_clusterLatticeSum_compact_interval
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdFu : ContDiff ℝ ∞ dFu) (hdFv : ContDiff ℝ ∞ dFv)
    (hdGu : ContDiff ℝ ∞ dGu) (hdGv : ContDiff ℝ ∞ dGv)
    {a b y₀ : ℝ} (hab : a ≤ b)
    (hF_pos : ∀ x ∈ Icc a b, 0 < F (x, y₀)) (hG_pos : ∀ x ∈ Icc a b, 0 < G (x, y₀)) :
    Tendsto (fun M : ℕ ↦
      let εM := (b - a) / (2 * (M : ℝ))
      ∑ k : Fin M, clusterLatticeSummand F G dFu dFv dGu dGv (a + (k : ℝ) * (2 * εM), y₀) εM)
      atTop (𝓝 (-∫ x in a..b, agdFormDensity2D F G dFu dFv dGu dGv (x, y₀))) := by
  let dens : ℝ → ℝ := fun x ↦ agdFormDensity2D F G dFu dFv dGu dGv (x, y₀)
  have hriem := (tendsto_riemannSum_intervalIntegral hab
    (continuousOn_agdFormDensity2D_slice hF hG hdFu hdFv hdGu hdGv
      (fun x hx ↦ (hF_pos x hx).ne') (fun x hx ↦ (hG_pos x hx).ne'))).neg
  obtain ⟨r, hr_pos, C, hC_nonneg, hquad⟩ :=
    uniform_quadratic_cluster_bound hF hG hdFu hdFv hdGu hdGv hab hF_pos hG_pos
  let S : ℕ → ℝ := fun M ↦
    let εM := (b - a) / (2 * (M : ℝ))
    ∑ k : Fin M, clusterLatticeSummand F G dFu dFv dGu dGv (a + (k : ℝ) * (2 * εM), y₀) εM
  let R : ℕ → ℝ := fun M ↦
    -(∑ k : Fin M, ((b - a) / (M : ℝ)) * dens (a + (k : ℝ) * ((b - a) / (M : ℝ))))
  have hrem_zero : Tendsto (fun M ↦ S M - R M) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let B : ℝ := C * (b - a) ^ 2 / 4
    refine ⟨max (⌈(b - a) / (2 * r)⌉₊ + 1) (⌈B / η⌉₊ + 1), fun M hM ↦ ?_⟩
    have hMR_pos : (0 : ℝ) < (M : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) ((le_max_left _ _).trans hM))
    let εM : ℝ := (b - a) / (2 * (M : ℝ))
    have h2εM : 2 * εM = (b - a) / (M : ℝ) := by dsimp [εM]; field_simp [hMR_pos.ne']
    have hεM_nonneg : 0 ≤ εM := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have hεM_le : εM ≤ r := by
      have hlt : (b - a) / (2 * r) < (M : ℝ) := (Nat.le_ceil _).trans_lt
        ((lt_add_one _).trans_le (by exact_mod_cast (le_max_left _ _).trans hM))
      have := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp hlt
      exact (div_le_iff₀ (by positivity : 0 < 2 * (M : ℝ))).mpr (by linarith)
    have hgrid : ∀ k : Fin M, a + (k : ℝ) * (2 * εM) ∈ Icc a b := fun k ↦ by
      rw [h2εM]
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (sub_nonneg.mpr hab) hMR_pos.le)), ?_⟩
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le)
        (div_nonneg (sub_nonneg.mpr hab) hMR_pos.le)
      rw [mul_div_cancel₀ (b - a) hMR_pos.ne'] at hmul; linarith
    have hdiff_eq : S M - R M = ∑ k : Fin M,
        (clusterLatticeSummand F G dFu dFv dGu dGv (a + (k : ℝ) * (2 * εM), y₀) εM -
          εM * (-2 * dens (a + (k : ℝ) * (2 * εM)))) := by
      dsimp [S, R]
      change (∑ k : Fin M,
          clusterLatticeSummand F G dFu dFv dGu dGv (a + (k : ℝ) * (2 * εM), y₀) εM) -
        -(∑ k : Fin M, ((b - a) / (M : ℝ)) * dens (a + (k : ℝ) * ((b - a) / (M : ℝ)))) = _
      rw [← h2εM, sub_neg_eq_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hBM : B / (M : ℝ) < η := by
      have hlt : B / η < (M : ℝ) := (Nat.le_ceil _).trans_lt
        ((lt_add_one _).trans_le (by exact_mod_cast (le_max_right _ _).trans hM))
      exact (div_lt_iff₀ hMR_pos).mpr ((mul_comm η (M : ℝ)) ▸ (div_lt_iff₀ hη).mp hlt)
    rw [Real.dist_eq, sub_zero, hdiff_eq]
    calc |∑ k : Fin M, (clusterLatticeSummand F G dFu dFv dGu dGv (a + (k : ℝ) * (2 * εM), y₀) εM -
            εM * (-2 * dens (a + (k : ℝ) * (2 * εM))))|
        ≤ ∑ _k : Fin M, C * εM ^ 2 := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hquad _ (hgrid k) εM ⟨hεM_nonneg, hεM_le⟩)
      _ = B / (M : ℝ) := by simp [B, εM]; field_simp [hMR_pos.ne']; ring
      _ < η := hBM
  have hsum_tendsto := hrem_zero.add hriem
  rw [zero_add] at hsum_tendsto
  exact hsum_tendsto.congr fun M ↦ by dsimp [S, R]; ring

/-- Exhaustion convergence of interval integrals: if `dens` is continuous on $[0, T]$ ($T > 0$),
then $\int_\delta^{T - \delta} \mathrm{dens}(x) \, dx \to \int_0^T \mathrm{dens}(x) \, dx$ as
$\delta \to 0^+$. -/
theorem tendsto_intervalIntegral_exhaustion_of_continuousOn {dens : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hdens : ContinuousOn dens (Icc 0 T)) :
    Tendsto (fun δ ↦ ∫ x in δ..(T - δ), dens x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..T, dens x)) := by
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hdens.norm
  let K : ℝ := ‖dens x_max‖
  have hK1_pos : 0 < 2 * (K + 1) := by have := norm_nonneg (dens x_max); linarith
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min (T / 2) (ε / (2 * (K + 1))), lt_min (half_pos hT) (div_pos hε hK1_pos),
    fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [mem_Ioi] at hδ_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
  have hδ_T2 : δ < T / 2 := hδ_dist.trans_le (min_le_left _ _)
  have hδ_ε : δ < ε / (2 * (K + 1)) := hδ_dist.trans_le (min_le_right _ _)
  have hint : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ T → IntervalIntegrable dens volume u v :=
    fun hu huv hv ↦ (hdens.mono (by
      rw [Set.uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : (∫ x in (0 : ℝ)..T, dens x) =
      ((∫ x in (0 : ℝ)..δ, dens x) + (∫ x in δ..(T - δ), dens x)) +
        ∫ x in (T - δ)..T, dens x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hδ_pos.le (by linarith)) (hint hδ_pos.le (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl (by linarith) (by linarith)) (hint (by linarith) (by linarith) le_rfl)]
  have hbnd_left : |∫ x in (0 : ℝ)..δ, dens x| ≤ K * δ := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hδ_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := K) (f := dens)
        fun x hx ↦ hx_max (by
          rw [Set.uIoc_of_le hδ_pos.le] at hx; exact ⟨hx.1.le, by linarith [hx.2]⟩)
  have hbnd_right : |∫ x in (T - δ)..T, dens x| ≤ K * δ := by
    have hlen : |T - (T - δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ_pos]
    simpa only [Real.norm_eq_abs, hlen] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := T - δ) (b := T) (C := K) (f := dens)
        fun x hx ↦ hx_max (by
          rw [Set.uIoc_of_le (by linarith)] at hx; exact ⟨by linarith [hx.1], hx.2⟩)
  rw [Real.dist_eq, hsplit, show (∫ x in δ..(T - δ), dens x) -
      (((∫ x in (0 : ℝ)..δ, dens x) + (∫ x in δ..(T - δ), dens x)) + ∫ x in (T - δ)..T, dens x) =
      -((∫ x in (0 : ℝ)..δ, dens x) + ∫ x in (T - δ)..T, dens x) by ring, abs_neg]
  have hK0 : 0 ≤ K := norm_nonneg _
  calc |(∫ x in (0 : ℝ)..δ, dens x) + ∫ x in (T - δ)..T, dens x|
      ≤ K * δ + K * δ := (abs_add_le _ _).trans (add_le_add hbnd_left hbnd_right)
    _ < 2 * (K + 1) * (ε / (2 * (K + 1))) :=
        (show K * δ + K * δ ≤ 2 * (K + 1) * δ by linarith).trans_lt
          (mul_lt_mul_of_pos_left hδ_ε hK1_pos)
    _ = ε := mul_div_cancel₀ ε hK1_pos.ne'

/-- Identification of `agdSymplecticIntegral` with the integral of `agdFormDensity2D` along
$y = 0$, together with the exhaustion limit as $\delta \to 0^+$ of the compact-interval cluster
continuous limit on $[\delta, T - \delta]$. -/
theorem tendsto_cluster_exhaustion_agdSymplecticIntegral
    {F G dFu dFv dGu dGv : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hdFu : ContDiff ℝ ∞ dFu) (hdFv : ContDiff ℝ ∞ dFv)
    (hdGu : ContDiff ℝ ∞ dGu) (hdGv : ContDiff ℝ ∞ dGv)
    (hF_pos : ∀ x, 0 < x → x < T → 0 < F (x, 0)) (hG_pos : ∀ x, 0 < x → x < T → 0 < G (x, 0))
    (hAu : ContDiff ℝ 1 (fun x ↦ dFu (x, 0) / F (x, 0)))
    (hBu : ContDiff ℝ 1 (fun x ↦ dGu (x, 0) / G (x, 0)))
    (hAv : ContDiff ℝ 1 (fun x ↦ dFv (x, 0) / F (x, 0)))
    (hBv : ContDiff ℝ 1 (fun x ↦ dGv (x, 0) / G (x, 0)))
    (hAuT : dFu (T, 0) / F (T, 0) = dFu (0, 0) / F (0, 0))
    (hBuT : dGu (T, 0) / G (T, 0) = dGu (0, 0) / G (0, 0))
    (hAvT : dFv (T, 0) / F (T, 0) = dFv (0, 0) / F (0, 0))
    (hBvT : dGv (T, 0) / G (T, 0) = dGv (0, 0) / G (0, 0)) :
    let Au := fun x ↦ dFu (x, 0) / F (x, 0)
    let Bu := fun x ↦ dGu (x, 0) / G (x, 0)
    let Av := fun x ↦ dFv (x, 0) / F (x, 0)
    let Bv := fun x ↦ dGv (x, 0) / G (x, 0)
    agdSymplecticIntegral T Au Bu Av Bv =
        (∫ x in (0 : ℝ)..T, agdFormDensity2D F G dFu dFv dGu dGv (x, 0)) ∧
      Tendsto (fun δ ↦ -∫ x in δ..(T - δ), agdFormDensity2D F G dFu dFv dGu dGv (x, 0))
        (𝓝[>] 0) (𝓝 (-agdSymplecticIntegral T Au Bu Av Bv)) := by
  intro Au Bu Av Bv
  have sl : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → Differentiable ℝ (fun x ↦ Φ (x, 0)) :=
    fun hΦ ↦ (hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hpt_eq : ∀ x, 0 < x → x < T →
      agdLogWedgeIntegrand Au Bu Av Bv x = agdFormDensity2D F G dFu dFv dGu dGv (x, 0) :=
    fun x hx0 hxT ↦ agdLogWedgeIntegrand_div_eq_agdFormDensity
      (sl hF).differentiableAt (sl hG).differentiableAt
      (sl hdFu).differentiableAt (sl hdFv).differentiableAt
      (sl hdGu).differentiableAt (sl hdGv).differentiableAt
      (hF_pos x hx0 hxT).ne' (hG_pos x hx0 hxT).ne'
  have hwedge_eq : agdSymplecticIntegral T Au Bu Av Bv =
      ∫ x in (0 : ℝ)..T, agdLogWedgeIntegrand Au Bu Av Bv x :=
    agdSymplecticIntegral_eq_wedge_integral hAu hBu hAv hBv hAuT hBuT hAvT hBvT
  have hint_eq : (∫ x in (0 : ℝ)..T, agdLogWedgeIntegrand Au Bu Av Bv x) =
      ∫ x in (0 : ℝ)..T, agdFormDensity2D F G dFu dFv dGu dGv (x, 0) :=
    intervalIntegral.integral_congr_uIoo fun x hx ↦ by
      rw [Set.uIoo_of_le hT.le] at hx; exact hpt_eq x hx.1 hx.2
  have hcont_wedge : ContinuousOn (agdLogWedgeIntegrand Au Bu Av Bv) (Icc 0 T) := by
    unfold agdLogWedgeIntegrand
    exact (((((hAu.continuous.mul hAv.continuous_deriv_one).sub
      (hAv.continuous.mul hAu.continuous_deriv_one)).add
      ((hAu.continuous_deriv_one.mul hBv.continuous).sub
        (hAv.continuous_deriv_one.mul hBu.continuous))).add
      ((hBu.continuous.mul hBv.continuous_deriv_one).sub
        (hBu.continuous_deriv_one.mul hBv.continuous)))).continuousOn
  have hexh := (tendsto_intervalIntegral_exhaustion_of_continuousOn hT hcont_wedge).neg
  rw [← hwedge_eq] at hexh
  refine ⟨hwedge_eq.trans hint_eq, hexh.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hT)] with δ hδ
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith [hδ.1, hδ.2])] at hx
  exact hpt_eq x (lt_of_lt_of_le hδ.1 hx.1) (lt_of_le_of_lt hx.2 (by linarith [hδ.1]))

end Papers.arxiv_2603_19872
