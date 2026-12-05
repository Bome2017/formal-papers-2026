/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Broximal Alignment: Core Geometry and Function Classes

Core definitions and basic API for the weighted Euclidean geometry induced by a symmetric
positive definite matrix $\mathbf{X} \in \mathbb{R}^{d \times d}$, the ball-proximal
(broximal) operator $\mathrm{brox}^t_f$, Broximal Alignment
($\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$), the Ball Proximal Point Method (BPM),
the component classes $\mathcal{F}_1(t)$ and $\mathcal{F}_2(t)$, and Uniform Broximal
Alignment ($\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t)$).

## Main declarations

- `xInner`, `xNorm`, `xBall`: $\mathbf{X}$-weighted inner product, norm, and closed ball on
  `EuclideanSpace ℝ (Fin d)`.
- `effDom`, `globalMinimizers`, `brox`: effective domain, global minimizer set, and broximal
  operator of an extended-real function `f : EuclideanSpace ℝ (Fin d) → EReal`.
- `SatisfiesAs1At`, `SatisfiesAs1`, `SatisfiesAs2`, `InBroximalAligned`: the broximal alignment
  conditions and the class $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$.
- `IsBPMIterates`: iterates of the Ball Proximal Point Method with constant radius $t$ and
  non-stationary tie-breaking when the broximal set has size $> 1$.
- `InF1`, `InF2`, `InUniformBroximalAligned`: the individual assumption classes and the uniform
  broximal alignment class $\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t)$.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Section 1.2, Table 1: `xInner`, `xNorm`, `xBall`,
  `effDom`, `globalMinimizers`, `brox`, `IsBPMIterates`.
- Section 3.1:
  `SatisfiesAs1At`, `SatisfiesAs1`, `SatisfiesAs2`, `InBroximalAligned`.
- Appendix D:
  `InF2`, `InF1`, `InUniformBroximalAligned`.

## Formalization Notes

None in the definitions collected in this module.
-/

public section

open scoped BigOperators Pointwise RealInnerProductSpace
open Set

namespace Papers.arxiv_2604_13483

/-! ### Weighted Euclidean geometry induced by an SPD matrix -/

section WeightedGeometry

variable {d : ℕ}

/-- The $\mathbf{X}$-weighted inner product $\langle u, v \rangle_{\mathbf{X}} =
\langle \mathbf{X} u, v \rangle$ on $\mathbb{R}^d$. -/
noncomputable def xInner (X : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪X.toEuclideanLin u, v⟫

/-- Definitional unfolding of `xInner`. -/
theorem xInner_def (X : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u v = ⟪X.toEuclideanLin u, v⟫ := by rfl

/-- On the identity matrix, `xInner 1` is the standard Euclidean inner product. -/
@[simp]
theorem xInner_one (u v : EuclideanSpace ℝ (Fin d)) :
    xInner (1 : Matrix (Fin d) (Fin d) ℝ) u v = ⟪u, v⟫ := by
  simp [xInner_def]

/-- Coordinate formula for `xInner` via dot product and matrix-vector multiplication. -/
theorem xInner_eq_dotProduct (X : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u v = WithLp.ofLp v ⬝ᵥ X.mulVec (WithLp.ofLp u) := by
  rw [xInner_def, EuclideanSpace.inner_eq_star_dotProduct]
  change star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp (X.toEuclideanLin u) = _
  rw [star_trivial]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- `xInner X` is symmetric whenever `X` is symmetric (Hermitian over `ℝ`). -/
theorem xInner_comm {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u v = xInner X v u := by
  rw [xInner_def, xInner_def]
  have hsymm : X.conjTranspose = X := hX.isHermitian
  calc
    ⟪X.toEuclideanLin u, v⟫ = ⟪u, X.toEuclideanLin.adjoint v⟫ := by
      rw [LinearMap.adjoint_inner_right]
    _ = ⟪u, X.conjTranspose.toEuclideanLin v⟫ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪u, X.toEuclideanLin v⟫ := by rw [hsymm]
    _ = ⟪X.toEuclideanLin v, u⟫ := real_inner_comm _ _

/-- `xInner X` is additive in the first argument. -/
@[simp]
theorem xInner_add_left (X : Matrix (Fin d) (Fin d) ℝ)
    (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    xInner X (u₁ + u₂) v = xInner X u₁ v + xInner X u₂ v := by
  simp [xInner_def, map_add, inner_add_left]

/-- `xInner X` is additive in the second argument. -/
@[simp]
theorem xInner_add_right (X : Matrix (Fin d) (Fin d) ℝ)
    (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    xInner X u (v₁ + v₂) = xInner X u v₁ + xInner X u v₂ := by
  simp [xInner_def, inner_add_right]

/-- `xInner X` distributes over subtraction in the first argument. -/
@[simp]
theorem xInner_sub_left (X : Matrix (Fin d) (Fin d) ℝ)
    (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    xInner X (u₁ - u₂) v = xInner X u₁ v - xInner X u₂ v := by
  simp [xInner_def, map_sub, inner_sub_left]

/-- `xInner X` distributes over subtraction in the second argument. -/
@[simp]
theorem xInner_sub_right (X : Matrix (Fin d) (Fin d) ℝ)
    (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    xInner X u (v₁ - v₂) = xInner X u v₁ - xInner X u v₂ := by
  simp [xInner_def, inner_sub_right]

/-- `xInner X` negates in the first argument. -/
@[simp]
theorem xInner_neg_left (X : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X (-u) v = -xInner X u v := by
  simp [xInner_def, map_neg, inner_neg_left]

/-- `xInner X` negates in the second argument. -/
@[simp]
theorem xInner_neg_right (X : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u (-v) = -xInner X u v := by
  simp [xInner_def, inner_neg_right]

/-- `xInner X` scales linearly in the first argument. -/
@[simp]
theorem xInner_smul_left (X : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X (c • u) v = c * xInner X u v := by
  simp [xInner_def, map_smul, real_inner_smul_left]

/-- `xInner X` scales linearly in the second argument. -/
@[simp]
theorem xInner_smul_right (X : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u (c • v) = c * xInner X u v := by
  simp [xInner_def, real_inner_smul_right]

/-- `xInner X` vanishes when the first argument is zero. -/
@[simp]
theorem xInner_zero_left (X : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    xInner X 0 v = 0 := by
  simp [xInner_def]

/-- `xInner X` vanishes when the second argument is zero. -/
@[simp]
theorem xInner_zero_right (X : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    xInner X u 0 = 0 := by
  simp [xInner_def]

/-- For positive definite `X`, `xInner X v v > 0` whenever `v ≠ 0`. -/
theorem xInner_self_pos {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < xInner X v v := by
  rw [xInner_eq_dotProduct]
  have hv' : WithLp.ofLp v ≠ 0 := by
    intro h
    apply hv
    exact WithLp.ofLp_injective 2 (by simpa using h)
  simpa using hX.dotProduct_mulVec_pos hv'

/-- For positive definite `X`, `xInner X v v ≥ 0` for all `v`. -/
theorem xInner_self_nonneg {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ xInner X v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (xInner_self_pos hX hv).le

/-- For positive definite `X`, `xInner X v v = 0` iff `v = 0`. -/
theorem xInner_self_eq_zero {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} :
    xInner X v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (ne_of_gt (xInner_self_pos hX hv)) h
  · rintro rfl
    simp

/-- The $\mathbf{X}$-weighted norm $\|v\|_{\mathbf{X}} = \sqrt{\langle v, v \rangle_{\mathbf{X}}}$
on $\mathbb{R}^d$. -/
noncomputable def xNorm (X : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (xInner X v v)

/-- Definitional unfolding of `xNorm`. -/
theorem xNorm_def (X : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    xNorm X v = Real.sqrt (xInner X v v) := by rfl

/-- On the identity matrix, `xNorm 1` is the standard Euclidean norm. -/
@[simp]
theorem xNorm_one (v : EuclideanSpace ℝ (Fin d)) :
    xNorm (1 : Matrix (Fin d) (Fin d) ℝ) v = ‖v‖ := by
  rw [xNorm_def, xInner_one, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

/-- `xNorm X v` is nonnegative. -/
theorem xNorm_nonneg (X : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ xNorm X v :=
  Real.sqrt_nonneg _

/-- `xNorm X 0 = 0`. -/
@[simp]
theorem xNorm_zero (X : Matrix (Fin d) (Fin d) ℝ) :
    xNorm X (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [xNorm_def]

/-- `xNorm X v ^ 2 = xInner X v v` for positive definite `X`. -/
theorem xNorm_sq {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    xNorm X v ^ 2 = xInner X v v :=
  Real.sq_sqrt (xInner_self_nonneg hX v)

/-- `xNorm X (-v) = xNorm X v`. -/
@[simp]
theorem xNorm_neg (X : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (-v) = xNorm X v := by
  simp [xNorm_def]

/-- Symmetry of distance in `xNorm`: `xNorm X (u - v) = xNorm X (v - u)`. -/
theorem xNorm_sub_rev (X : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (u - v) = xNorm X (v - u) := by
  rw [← xNorm_neg, neg_sub]

/-- Positive homogeneity of `xNorm`: `xNorm X (c • v) = |c| * xNorm X v`. -/
theorem xNorm_smul (X : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (c • v) = |c| * xNorm X v := by
  rw [xNorm_def, xInner_smul_left, xInner_smul_right, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs, xNorm_def]

/-- For positive definite `X`, `xNorm X v = 0` iff `v = 0`. -/
theorem xNorm_eq_zero {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} :
    xNorm X v = 0 ↔ v = 0 := by
  rw [xNorm_def, Real.sqrt_eq_zero (xInner_self_nonneg hX v), xInner_self_eq_zero hX]

/-- For positive definite `X`, `0 < xNorm X v` iff `v ≠ 0`. -/
theorem xNorm_pos_iff {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} :
    0 < xNorm X v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    rw [hv, xNorm_zero] at h
    exact lt_irrefl 0 h
  · intro hv
    exact lt_of_le_of_ne (xNorm_nonneg X v) (Ne.symm ((xNorm_eq_zero hX).not.mpr hv))

/-- Expansion of `xNorm X (u + v) ^ 2`. -/
theorem xNorm_add_sq {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (u + v) ^ 2 = xNorm X u ^ 2 + 2 * xInner X u v + xNorm X v ^ 2 := by
  rw [xNorm_sq hX, xNorm_sq hX, xNorm_sq hX, xInner_add_left, xInner_add_right, xInner_add_right,
    xInner_comm hX v u]
  ring

/-- Expansion of `xNorm X (u - v) ^ 2`. -/
theorem xNorm_sub_sq {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (u - v) ^ 2 = xNorm X u ^ 2 - 2 * xInner X u v + xNorm X v ^ 2 := by
  rw [xNorm_sq hX, xNorm_sq hX, xNorm_sq hX, xInner_sub_left, xInner_sub_right, xInner_sub_right,
    xInner_comm hX v u]
  ring

/-- Three-point cosine-law decomposition in the $\mathbf{X}$-norm:
$\|y - z\|_{\mathbf{X}}^2 = \|x - z\|_{\mathbf{X}}^2 - 2\langle x - y, y - z\rangle_{\mathbf{X}}
- \|y - x\|_{\mathbf{X}}^2$. -/
theorem xNorm_sub_sq_decomp {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    xNorm X (y - z) ^ 2 =
      xNorm X (x - z) ^ 2 - 2 * xInner X (x - y) (y - z) - xNorm X (y - x) ^ 2 := by
  have h1 : x - z = (x - y) + (y - z) := by abel
  rw [h1, xNorm_add_sq hX, xNorm_sub_rev X y x]
  ring

/-- Cauchy–Schwarz inequality for `xInner` and `xNorm`. -/
theorem abs_xInner_le_xNorm_mul_xNorm {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |xInner X u v| ≤ xNorm X u * xNorm X v := by
  have hsq : xInner X u v ^ 2 ≤ xNorm X u ^ 2 * xNorm X v ^ 2 := by
    by_cases hv : xNorm X v = 0
    · have hv0 : v = 0 := (xNorm_eq_zero hX).mp hv
      simp [hv0]
    · have hvpos : 0 < xInner X v v := by
        rw [← xNorm_sq hX]
        positivity
      have hquad : 0 ≤ xInner X (u - (xInner X u v / xInner X v v) • v)
          (u - (xInner X u v / xInner X v v) • v) := xInner_self_nonneg hX _
      rw [xInner_sub_left, xInner_sub_right, xInner_sub_right, xInner_smul_left, xInner_smul_right,
        xInner_smul_left, xInner_smul_right, xInner_comm hX v u] at hquad
      rw [xNorm_sq hX, xNorm_sq hX]
      have hmul := mul_nonneg hquad hvpos.le
      have hsimp :
          (xInner X u u - xInner X u v / xInner X v v * xInner X u v -
            (xInner X u v / xInner X v v * xInner X u v -
              xInner X u v / xInner X v v *
                (xInner X u v / xInner X v v * xInner X v v))) * xInner X v v =
          xInner X u u * xInner X v v - xInner X u v ^ 2 := by
        field_simp [hvpos.ne']
        ring
      linarith
  have hmul_nonneg : 0 ≤ xNorm X u * xNorm X v := mul_nonneg (xNorm_nonneg X u) (xNorm_nonneg X v)
  nlinarith [sq_abs (xInner X u v), sq_nonneg (xNorm X u * xNorm X v - |xInner X u v|)]

/-- Upper Cauchy–Schwarz bound `xInner X u v ≤ xNorm X u * xNorm X v`. -/
theorem xInner_le_xNorm_mul_xNorm {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xInner X u v ≤ xNorm X u * xNorm X v :=
  (le_abs_self _).trans (abs_xInner_le_xNorm_mul_xNorm hX u v)

/-- Triangle inequality for `xNorm`. -/
theorem xNorm_add_le {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    xNorm X (u + v) ≤ xNorm X u + xNorm X v := by
  have hcs := xInner_le_xNorm_mul_xNorm hX u v
  have hsq : xNorm X (u + v) ^ 2 ≤ (xNorm X u + xNorm X v) ^ 2 := by
    rw [xNorm_add_sq hX]
    nlinarith
  nlinarith [xNorm_nonneg X (u + v), xNorm_nonneg X u, xNorm_nonneg X v]

/-- Triangle inequality for `xNorm` differences. -/
theorem xNorm_sub_le {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    xNorm X (x - z) ≤ xNorm X (x - y) + xNorm X (y - z) := by
  simpa [sub_add_sub_cancel] using xNorm_add_le hX (x - y) (y - z)

/-- Continuity of `v ↦ xNorm X v`. -/
theorem continuous_xNorm (X : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (xNorm X) := by
  have hlin : Continuous (X.toEuclideanLin : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact Real.continuous_sqrt.comp (hlin.inner continuous_id)

/-- Positive definite `X` yields an equivalent norm to the Euclidean norm: there exist
`c, C > 0` with `c * ‖v‖ ≤ xNorm X v ≤ C * ‖v‖`. -/
theorem exists_xNorm_equiv_bounds {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef) :
    ∃ c > 0, ∃ C > 0, ∀ v : EuclideanSpace ℝ (Fin d),
      c * ‖v‖ ≤ xNorm X v ∧ xNorm X v ≤ C * ‖v‖ := by
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_sphere 0 1
    obtain ⟨vMin, hvMin, hMin⟩ := hcomp.exists_isMinOn hne (continuous_xNorm X).continuousOn
    obtain ⟨vMax, hvMax, hMax⟩ := hcomp.exists_isMaxOn hne (continuous_xNorm X).continuousOn
    have hvMin_ne : vMin ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hvMin
      norm_num at hvMin
    have hc : 0 < xNorm X vMin := (xNorm_pos_iff hX).mpr hvMin_ne
    have hC : 0 < xNorm X vMax := lt_of_lt_of_le hc (hMin hvMax)
    refine ⟨xNorm X vMin, hc, xNorm X vMax, hC, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hlo : xNorm X vMin ≤ xNorm X (‖v‖⁻¹ • v) := hMin hu
      have hhi : xNorm X (‖v‖⁻¹ • v) ≤ xNorm X vMax := hMax hu
      rw [xNorm_smul X, abs_of_pos (inv_pos.mpr hnv)] at hlo hhi
      constructor
      · have h1 := mul_le_mul_of_nonneg_right hlo hnv.le
        rwa [mul_right_comm, inv_mul_cancel₀ hnv.ne', one_mul] at h1
      · have h2 := mul_le_mul_of_nonneg_right hhi hnv.le
        rwa [mul_right_comm, inv_mul_cancel₀ hnv.ne', one_mul] at h2
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := by
      by_contra hv0
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      apply hne
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    simp [hv]

/-- The closed $\mathbf{X}$-ball $\mathcal{B}_{\mathbf{X}}(x, t) =
\{z \in \mathbb{R}^d : \|z - x\|_{\mathbf{X}} \leq t\}$. -/
def xBall (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | xNorm X (z - x) ≤ t}

/-- Definitional unfolding of `xBall`. -/
theorem xBall_def (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    xBall X x t = {z | xNorm X (z - x) ≤ t} := by rfl

/-- Membership characterization for `xBall`. -/
@[simp]
theorem mem_xBall_iff {X : Matrix (Fin d) (Fin d) ℝ} {x z : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    z ∈ xBall X x t ↔ xNorm X (z - x) ≤ t := by rfl

/-- For the identity matrix, `xBall 1 x t` is `Metric.closedBall x t`. -/
@[simp]
theorem xBall_one (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t = Metric.closedBall x t := by
  ext z
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- The center `x` belongs to `xBall X x t` whenever `0 ≤ t`. -/
theorem self_mem_xBall (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) :
    x ∈ xBall X x t := by
  simp [ht]

/-- Monotonicity of `xBall` in the radius. -/
theorem xBall_subset_xBall (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    xBall X x t₁ ⊆ xBall X x t₂ :=
  fun _ hz ↦ le_trans hz ht

/-- `xBall X x t` is convex when `X` is positive definite. -/
theorem convex_xBall {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Convex ℝ (xBall X x t) := by
  intro y hy z hz a b ha hb hab
  rw [mem_xBall_iff] at hy hz ⊢
  have hsub : (a • y + b • z) - x = a • (y - x) + b • (z - x) := by
    calc
      (a • y + b • z) - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by rw [add_smul]; module
  rw [hsub]
  calc
    xNorm X (a • (y - x) + b • (z - x))
      ≤ xNorm X (a • (y - x)) + xNorm X (b • (z - x)) := xNorm_add_le hX _ _
    _ = a * xNorm X (y - x) + b * xNorm X (z - x) := by
        rw [xNorm_smul X, xNorm_smul X, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hy ha)
        (mul_le_mul_of_nonneg_left hz hb)
    _ = t := by rw [← add_mul, hab, one_mul]

/-- `xBall X x t` is closed. -/
theorem isClosed_xBall (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsClosed (xBall X x t) :=
  isClosed_le ((continuous_xNorm X).comp (continuous_id.sub continuous_const)) continuous_const

/-- `xBall X x t` is compact whenever `X` is positive definite. -/
theorem isCompact_xBall {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsCompact (xBall X x t) := by
  obtain ⟨c, hc, _, _, hbounds⟩ := exists_xNorm_equiv_bounds hX
  refine (isCompact_closedBall x (t / c)).of_isClosed_subset (isClosed_xBall X x t) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcz : c * ‖z - x‖ ≤ xNorm X (z - x) := (hbounds (z - x)).1
  rw [le_div_iff₀' hc]
  exact hcz.trans hz

/-- Symmetry of membership in `xBall`: `y ∈ xBall X x t ↔ x ∈ xBall X y t`. -/
theorem mem_xBall_comm {X : Matrix (Fin d) (Fin d) ℝ} {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    y ∈ xBall X x t ↔ x ∈ xBall X y t := by
  simp only [mem_xBall_iff, xNorm_sub_rev]

end WeightedGeometry

/-! ### Effective domain, global minimizers, and broximal operator -/

section BroximalOperator

variable {d : ℕ}

/-- The effective domain $\mathrm{dom}(f) = \{x : f(x) < +\infty\}$ of an extended-real function. -/
def effDom {E : Type*} (f : E → EReal) : Set E :=
  {x | f x ≠ ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {E : Type*} (f : E → EReal) :
    effDom f = {x | f x ≠ ⊤} := by rfl

/-- Membership characterization for `effDom`. -/
@[simp]
theorem mem_effDom_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDom f ↔ f x ≠ ⊤ := by rfl

/-- Effective domain of a real-valued function coerced to `EReal` is the whole space. -/
@[simp]
theorem effDom_coe {E : Type*} (f : E → ℝ) :
    effDom (fun x ↦ (f x : EReal)) = Set.univ := by
  ext x
  simp

/-- The set of global minimizers
$\mathcal{X}_f = \{x \in \mathrm{dom}(f) : \forall y, f(x) \le f(y)\}$. -/
def globalMinimizers {E : Type*} (f : E → EReal) : Set E :=
  {x | x ∈ effDom f ∧ IsMinOn f Set.univ x}

/-- Definitional unfolding of `globalMinimizers`. -/
theorem globalMinimizers_def {E : Type*} (f : E → EReal) :
    globalMinimizers f = {x | x ∈ effDom f ∧ IsMinOn f Set.univ x} := by rfl

/-- Membership characterization for `globalMinimizers`. -/
@[simp]
theorem mem_globalMinimizers_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ globalMinimizers f ↔ f x ≠ ⊤ ∧ ∀ y, f x ≤ f y := by
  simp [globalMinimizers_def, isMinOn_univ_iff]

/-- Every global minimizer lies in the effective domain. -/
theorem globalMinimizers_subset_effDom {E : Type*} (f : E → EReal) :
    globalMinimizers f ⊆ effDom f :=
  fun _ hx ↦ hx.1

/-- For a proper function, `IsMinOn f Set.univ x` implies `x ∈ globalMinimizers f`. -/
theorem mem_globalMinimizers_of_isMinOn {E : Type*} {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) {x : E}
    (hmin : IsMinOn f Set.univ x) :
    x ∈ globalMinimizers f := by
  obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  refine ⟨ne_top_of_le_ne_top hz₀ (hmin (Set.mem_univ z₀)), hmin⟩

/-- All global minimizers attain the same function value. -/
theorem eq_of_mem_globalMinimizers {E : Type*} {f : E → EReal} {x y : E}
    (hx : x ∈ globalMinimizers f) (hy : y ∈ globalMinimizers f) :
    f x = f y :=
  le_antisymm (hx.2 (Set.mem_univ y)) (hy.2 (Set.mem_univ x))

/-- Global minimizers of a real-valued function coerced to `EReal`. -/
theorem mem_globalMinimizers_coe_iff {E : Type*} {f : E → ℝ} {x : E} :
    x ∈ globalMinimizers (fun z ↦ (f z : EReal)) ↔ ∀ y, f x ≤ f y := by
  simp [mem_globalMinimizers_iff]

/-- Membership in the $t$-neighborhood $\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t)$ is
equivalent to the closed ball $\mathcal{B}_{\mathbf{X}}(x, t)$ meeting $\mathcal{X}_f$. -/
theorem mem_globalMinimizers_add_xBall_iff {X : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    x ∈ globalMinimizers f + xBall X 0 t ↔ (globalMinimizers f ∩ xBall X x t).Nonempty := by
  constructor
  · rintro ⟨xStar, hxStar, v, hv, rfl⟩
    refine ⟨xStar, hxStar, ?_⟩
    rw [mem_xBall_iff] at hv ⊢
    simpa [sub_zero, xNorm_neg] using hv
  · rintro ⟨xStar, hxStar, hxBall⟩
    refine ⟨xStar, hxStar, x - xStar, ?_, add_sub_cancel xStar x⟩
    rw [mem_xBall_iff] at hxBall ⊢
    simpa [sub_zero, xNorm_sub_rev] using hxBall

/-- The ball-proximal (broximal) operator
$\mathrm{brox}^t_f(x) = \arg\min_{z \in \mathcal{B}_{\mathbf{X}}(x, t)} f(z)$. -/
def brox (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | z ∈ xBall X x t ∧ IsMinOn f (xBall X x t) z}

/-- Definitional unfolding of `brox`. -/
theorem brox_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    brox X t f x = {z | z ∈ xBall X x t ∧ IsMinOn f (xBall X x t) z} := by rfl

/-- Membership characterization for `brox`. -/
@[simp]
theorem mem_brox_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x z : EuclideanSpace ℝ (Fin d)} :
    z ∈ brox X t f x ↔ z ∈ xBall X x t ∧ ∀ y ∈ xBall X x t, f z ≤ f y := by rfl

/-- Every broximal minimizer at `x` with `0 ≤ t` satisfies `f z ≤ f x`. -/
theorem apply_le_of_mem_brox {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ brox X t f x) :
    f z ≤ f x :=
  hz.2 (self_mem_xBall X x ht)

/-- If `x ∈ effDom f` and `0 ≤ t`, every point in `brox X t f x` lies in `effDom f`. -/
theorem mem_effDom_of_mem_brox {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x z : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ effDom f) (hz : z ∈ brox X t f x) :
    z ∈ effDom f :=
  ne_top_of_le_ne_top hx (apply_le_of_mem_brox ht hz)

end BroximalOperator

/-! ### Broximal Alignment assumptions, function classes, and BPM iterates -/

section BroximalAlignment

variable {d : ℕ}

/-- Assumption 1 with an explicit global minimizer witness `xStar`:
for every $x \in \mathrm{dom}(f) \setminus (\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t))$
and every $u \in \mathrm{brox}^t_f(x)$, $\langle x - u, x_\star - u \rangle_{\mathbf{X}} \le 0$. -/
def SatisfiesAs1At (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  xStar ∈ globalMinimizers f ∧
    ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
      ∀ u ∈ brox X t f x, xInner X (x - u) (xStar - u) ≤ 0

/-- Definitional unfolding of `SatisfiesAs1At`. -/
theorem satisfiesAs1At_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (xStar : EuclideanSpace ℝ (Fin d)) :
    SatisfiesAs1At X t f xStar =
      (xStar ∈ globalMinimizers f ∧
        ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
          ∀ u ∈ brox X t f x, xInner X (x - u) (xStar - u) ≤ 0) := by rfl

/-- Characterization of `SatisfiesAs1At`. -/
@[simp]
theorem satisfiesAs1At_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {xStar : EuclideanSpace ℝ (Fin d)} :
    SatisfiesAs1At X t f xStar ↔
      xStar ∈ globalMinimizers f ∧
        ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
          ∀ u ∈ brox X t f x, xInner X (x - u) (xStar - u) ≤ 0 := by rfl

/-- Assumption 1 (broximal alignment inequality): there exists $x_\star \in \mathcal{X}_f$
satisfying `SatisfiesAs1At X t f xStar`. -/
def SatisfiesAs1 (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∃ xStar, SatisfiesAs1At X t f xStar

/-- Definitional unfolding of `SatisfiesAs1`. -/
theorem satisfiesAs1_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    SatisfiesAs1 X t f = ∃ xStar, SatisfiesAs1At X t f xStar := by rfl

/-- Characterization of `SatisfiesAs1`. -/
@[simp]
theorem satisfiesAs1_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    SatisfiesAs1 X t f ↔ ∃ xStar, SatisfiesAs1At X t f xStar := by rfl

/-- Assumption 2 (absence of isolated non-global local minima at scale $t$):
for all $x \in \mathrm{dom}(f)$, if $\mathrm{brox}^t_f(x) = \{x\}$ then $x \in \mathcal{X}_f$. -/
def SatisfiesAs2 (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∀ x ∈ effDom f, brox X t f x = {x} → x ∈ globalMinimizers f

/-- Definitional unfolding of `SatisfiesAs2`. -/
theorem satisfiesAs2_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    SatisfiesAs2 X t f =
      (∀ x ∈ effDom f, brox X t f x = {x} → x ∈ globalMinimizers f) := by rfl

/-- Characterization of `SatisfiesAs2`. -/
@[simp]
theorem satisfiesAs2_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    SatisfiesAs2 X t f ↔
      ∀ x ∈ effDom f, brox X t f x = {x} → x ∈ globalMinimizers f := by rfl

/-- The class $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$ of Broximal Aligned functions:
proper, closed (lower semicontinuous) functions satisfying Assumptions 1 and 2 at radius $t$. -/
def InBroximalAligned (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
    SatisfiesAs1 X t f ∧ SatisfiesAs2 X t f

/-- Definitional unfolding of `InBroximalAligned`. -/
theorem inBroximalAligned_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    InBroximalAligned X t f =
      (VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        SatisfiesAs1 X t f ∧ SatisfiesAs2 X t f) := by rfl

/-- Characterization of `InBroximalAligned`. -/
@[simp]
theorem inBroximalAligned_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    InBroximalAligned X t f ↔
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        SatisfiesAs1 X t f ∧ SatisfiesAs2 X t f := by rfl

/-- Iterates of the Ball Proximal Point Method (BPM) with constant radius $t$: each step picks
$x_{k+1} \in \mathrm{brox}^t_f(x_k)$, choosing a point distinct from $x_k$ whenever
$\mathrm{brox}^t_f(x_k)$ contains an element other than $x_k$. -/
def IsBPMIterates (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k, x (k + 1) ∈ brox X t f (x k)) ∧
    (∀ k, (brox X t f (x k) \ {x k}).Nonempty → x (k + 1) ≠ x k)

/-- Definitional unfolding of `IsBPMIterates`. -/
theorem isBPMIterates_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsBPMIterates X t f x =
      ((∀ k, x (k + 1) ∈ brox X t f (x k)) ∧
        (∀ k, (brox X t f (x k) \ {x k}).Nonempty → x (k + 1) ≠ x k)) := by rfl

/-- Characterization of `IsBPMIterates`. -/
@[simp]
theorem isBPMIterates_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsBPMIterates X t f x ↔
      (∀ k, x (k + 1) ∈ brox X t f (x k)) ∧
        (∀ k, (brox X t f (x k) \ {x k}).Nonempty → x (k + 1) ≠ x k) := by rfl

/-- The class $\mathcal{F}_1(t)$ of proper functions satisfying Assumption 1 at radius $t$. -/
def InF1 (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs1 X t f

/-- Definitional unfolding of `InF1`. -/
theorem inF1_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    InF1 X t f = (VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs1 X t f) := by rfl

/-- Characterization of `InF1`. -/
@[simp]
theorem inF1_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    InF1 X t f ↔ VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs1 X t f := by rfl

/-- The class $\mathcal{F}_2(t)$ of proper functions satisfying Assumption 2 at radius $t$. -/
def InF2 (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs2 X t f

/-- Definitional unfolding of `InF2`. -/
theorem inF2_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    InF2 X t f = (VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs2 X t f) := by rfl

/-- Characterization of `InF2`. -/
@[simp]
theorem inF2_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    InF2 X t f ↔ VariationalAnalysis.IsProperPotential f ∧ SatisfiesAs2 X t f := by rfl

/-- The class $\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t)$ of Uniform Broximal Aligned functions:
proper, closed functions for which there exists $x_\star \in \mathcal{X}_f$ such that
$\langle x - z, x_\star - z \rangle_{\mathbf{X}} \le 0$ for all
$x \in \mathrm{dom}(f) \setminus (\mathcal{X}_f + \mathcal{B}_{\mathbf{X}}(0, t))$ and all
$z \in \mathrm{dom}(f)$ with $f(z) \le f(x)$. -/
def InUniformBroximalAligned (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
    ∃ xStar ∈ globalMinimizers f,
      ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
        ∀ z ∈ effDom f, f z ≤ f x → xInner X (x - z) (xStar - z) ≤ 0

/-- Definitional unfolding of `InUniformBroximalAligned`. -/
theorem inUniformBroximalAligned_def (X : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) :
    InUniformBroximalAligned X t f =
      (VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        ∃ xStar ∈ globalMinimizers f,
          ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
            ∀ z ∈ effDom f, f z ≤ f x → xInner X (x - z) (xStar - z) ≤ 0) := by rfl

/-- Characterization of `InUniformBroximalAligned`. -/
@[simp]
theorem inUniformBroximalAligned_iff {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} :
    InUniformBroximalAligned X t f ↔
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        ∃ xStar ∈ globalMinimizers f,
          ∀ x ∈ effDom f \ (globalMinimizers f + xBall X 0 t),
            ∀ z ∈ effDom f, f z ≤ f x → xInner X (x - z) (xStar - z) ≤ 0 := by rfl

end BroximalAlignment

end Papers.arxiv_2604_13483
