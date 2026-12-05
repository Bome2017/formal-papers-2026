module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Full-Space Eshelby Inclusion Kernel and Energy Identities

This module develops the whole-space anti-plane Eshelby inclusion kernel on `ℝ²` used in Section 4
of Olbermann and Schönberger, *Formation of shear bands through discrete localized plastic
increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.e₁`, `ShearBand.FullSpace.e₂`: standard orthonormal basis vectors of
  `EuclideanSpace ℝ (Fin 2)`.
- `ShearBand.FullSpace.eshelbyVec`, `ShearBand.FullSpace.eshelbyDisp`,
  `ShearBand.FullSpace.eshelbyGrad`: the full-space Eshelby displacement update `v_ν` and its
  gradient `∇v_ν`.
- `ShearBand.FullSpace.hasFDerivAt_eshelbyDisp_ball`,
  `ShearBand.FullSpace.hasFDerivAt_eshelbyDisp_compl_closedBall`,
  `ShearBand.FullSpace.harmonicOnNhd_eshelbyDisp_ball`,
  `ShearBand.FullSpace.harmonicOnNhd_eshelbyDisp_compl_closedBall`: classical differentiability and
  harmonicity inside and outside the inclusion ball.
- `ShearBand.FullSpace.lipschitzWith_eshelbyVec`,
  `ShearBand.FullSpace.locallyLipschitzOn_eshelbyDisp`,
  `ShearBand.FullSpace.hasWeakFDerivOn_eshelbyDisp`: global Lipschitz continuity and weak
  Fréchet differentiability on `ℝ²`.
- `ShearBand.FullSpace.integral_inner_eshelbyGrad_sub_indicator_gradient_eq_zero`,
  `ShearBand.FullSpace.integral_inner_eshelbyGrad_sub_indicator_gradient_shift_eq_zero`: weak
  divergence-free identity for `∇v_ν(· - y) - 1_{B_δ(y)} ν`.
- `ShearBand.FullSpace.memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq`: `L²` integrability
  and exact energy `∫ ‖∇v_ν(x - y) - 1_{B_δ(y)}(x) ν‖² dx = (1 / 2) |B_δ(0)|` for `‖ν‖ = 1`
  and `0 < δ`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:formation_thickening}`):

- `\eqref{eq:displcamentr2}`: `eshelbyVec`, `eshelbyDisp`.
- `\eqref{eq:eshelbystress}`: `eshelbyGrad_e₂_ball`, `eshelbyGrad_e₂_compl_ball`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions Gradient NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-! ### Standard basis vectors in `ℝ²` -/

/-- The first standard basis vector `e₁ = (1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def e₁ : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- The second standard basis vector `e₂ = (0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def e₂ : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

/-- First coordinate of `e₁` is `1`. -/
@[simp]
theorem e₁_apply_zero : e₁ 0 = 1 := by
  simp [e₁]

/-- Second coordinate of `e₁` is `0`. -/
@[simp]
theorem e₁_apply_one : e₁ 1 = 0 := by
  simp [e₁]

/-- First coordinate of `e₂` is `0`. -/
@[simp]
theorem e₂_apply_zero : e₂ 0 = 0 := by
  simp [e₂]

/-- Second coordinate of `e₂` is `1`. -/
@[simp]
theorem e₂_apply_one : e₂ 1 = 1 := by
  simp [e₂]

/-- Norm of `e₁` is `1`. -/
@[simp]
theorem norm_e₁ : ‖e₁‖ = 1 := by
  simp [e₁, PiLp.norm_single]

/-- Norm of `e₂` is `1`. -/
@[simp]
theorem norm_e₂ : ‖e₂‖ = 1 := by
  simp [e₂, PiLp.norm_single]

/-- Inner product with `e₁` on the right extracts coordinate `0`. -/
@[simp]
theorem inner_e₁_right (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, e₁⟫_ℝ = x 0 := by
  simp [e₁, EuclideanSpace.inner_single_right]

/-- Inner product with `e₂` on the right extracts coordinate `1`. -/
@[simp]
theorem inner_e₂_right (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, e₂⟫_ℝ = x 1 := by
  simp [e₂, EuclideanSpace.inner_single_right]

/-- Inner product with `e₁` on the left extracts coordinate `0`. -/
@[simp]
theorem inner_e₁_left (x : EuclideanSpace ℝ (Fin 2)) : ⟪e₁, x⟫_ℝ = x 0 := by
  simp [e₁, EuclideanSpace.inner_single_left]

/-- Inner product with `e₂` on the left extracts coordinate `1`. -/
@[simp]
theorem inner_e₂_left (x : EuclideanSpace ℝ (Fin 2)) : ⟪e₂, x⟫_ℝ = x 1 := by
  simp [e₂, EuclideanSpace.inner_single_left]

/-! ### Full-space Eshelby inclusion kernel -/

/-- Auxiliary vector kernel for the full-space Eshelby displacement:
`(1 / 2) • x` for `‖x‖ < δ`, and `(δ^2 / (2 ‖x‖^2)) • x` for `‖x‖ ≥ δ`. -/
@[expose] def eshelbyVec (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ‖x‖ < δ then (1 / 2 : ℝ) • x else (δ ^ 2 / (2 * ‖x‖ ^ 2)) • x

/-- Definitional expansion of `eshelbyVec`. -/
theorem eshelbyVec_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyVec δ x =
      if ‖x‖ < δ then (1 / 2 : ℝ) • x else (δ ^ 2 / (2 * ‖x‖ ^ 2)) • x :=
  rfl

/-- Full-space Eshelby displacement `v_ν(x) = ⟪ν, eshelbyVec δ x⟫`. -/
@[expose] def eshelbyDisp (δ : ℝ) (ν x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪ν, eshelbyVec δ x⟫_ℝ

/-- Definitional expansion of `eshelbyDisp`. -/
theorem eshelbyDisp_def (δ : ℝ) (ν x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyDisp δ ν x = ⟪ν, eshelbyVec δ x⟫_ℝ :=
  rfl

/-- Gradient of the full-space Eshelby displacement `∇v_ν(x)`:
`(1 / 2) • ν` for `‖x‖ < δ`, and `(δ^2 / (2 ‖x‖^4)) • (‖x‖^2 • ν - 2 ⟪ν, x⟫ x)`
for `‖x‖ ≥ δ`. -/
@[expose] def eshelbyGrad (δ : ℝ) (ν x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ‖x‖ < δ then (1 / 2 : ℝ) • ν
  else (δ ^ 2 / (2 * ‖x‖ ^ 4)) • (‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x)

/-- Definitional expansion of `eshelbyGrad`. -/
theorem eshelbyGrad_def (δ : ℝ) (ν x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyGrad δ ν x =
      if ‖x‖ < δ then (1 / 2 : ℝ) • ν
      else (δ ^ 2 / (2 * ‖x‖ ^ 4)) • (‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x) :=
  rfl

/-- `eshelbyGrad` vanishes in the zero direction. -/
@[simp]
theorem eshelbyGrad_zero_dir (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyGrad δ 0 x = 0 := by
  simp [eshelbyGrad]

/-- `eshelbyGrad` is homogeneous in the direction `ν`. -/
theorem eshelbyGrad_smul_dir (δ c : ℝ) (ν x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyGrad δ (c • ν) x = c • eshelbyGrad δ ν x := by
  simp only [eshelbyGrad]
  split_ifs
  · rw [smul_comm]
  · rw [inner_smul_left, RCLike.conj_to_real, smul_comm (‖x‖ ^ 2) c ν,
      show (2 * (c * ⟪ν, x⟫_ℝ)) • x = c • ((2 * ⟪ν, x⟫_ℝ) • x) by module,
      ← smul_sub, smul_comm]

/-- `eshelbyGrad` is additive in the direction `ν`. -/
theorem eshelbyGrad_add_dir (δ : ℝ) (ν₁ ν₂ x : EuclideanSpace ℝ (Fin 2)) :
    eshelbyGrad δ (ν₁ + ν₂) x = eshelbyGrad δ ν₁ x + eshelbyGrad δ ν₂ x := by
  simp only [eshelbyGrad]
  split_ifs
  · rw [smul_add]
  · simp only [inner_add_left, smul_add, mul_add, add_smul]
    module

/-- Value of `eshelbyGrad` inside `ball 0 δ`. -/
theorem eshelbyGrad_ball {δ : ℝ} {ν x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 δ) :
    eshelbyGrad δ ν x = (1 / 2 : ℝ) • ν := by
  rw [mem_ball_zero_iff] at hx
  simp [eshelbyGrad, hx]

/-- Value of `eshelbyGrad` outside `ball 0 δ`. -/
theorem eshelbyGrad_notMem_ball {δ : ℝ} {ν x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ ball 0 δ) :
    eshelbyGrad δ ν x =
      (δ ^ 2 / (2 * ‖x‖ ^ 4)) • (‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x) := by
  rw [mem_ball_zero_iff, not_lt] at hx
  simp [eshelbyGrad, not_lt.mpr hx]

/-- Scaling invariance of `eshelbyGrad`: for `0 < δ`, `eshelbyGrad δ ν (δ • z) = eshelbyGrad 1 ν z`.
-/
theorem eshelbyGrad_smul_arg {δ : ℝ} (hδ : 0 < δ) (ν z : EuclideanSpace ℝ (Fin 2)) :
    eshelbyGrad δ ν (δ • z) = eshelbyGrad 1 ν z := by
  have hnorm : ‖δ • z‖ = δ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
  have hlt : ‖δ • z‖ < δ ↔ ‖z‖ < 1 := by
    rw [hnorm]
    constructor <;> intro h <;> nlinarith
  simp only [eshelbyGrad, hlt, one_pow]
  split_ifs with h
  · rfl
  · have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (not_lt.mp h)
    rw [hnorm, inner_smul_right, mul_pow, mul_pow]
    have h1 : (δ ^ 2 * ‖z‖ ^ 2) • ν - (2 * (δ * ⟪ν, z⟫_ℝ)) • (δ • z) =
        δ ^ 2 • (‖z‖ ^ 2 • ν - (2 * ⟪ν, z⟫_ℝ) • z) := by
      module
    rw [h1, smul_smul]
    congr 1
    field_simp [hδ.ne', hz_pos.ne']

/-- Coordinate expression of `eshelbyGrad δ e₂` inside `ball 0 δ`. -/
theorem eshelbyGrad_e₂_ball {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 δ) :
    eshelbyGrad δ e₂ x = !₂[0, 1 / 2] := by
  rw [eshelbyGrad_ball hx]
  ext i
  fin_cases i <;> simp

/-- Coordinate expression of `eshelbyGrad δ e₂` outside `ball 0 δ`. -/
theorem eshelbyGrad_e₂_compl_ball {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ball 0 δ) :
    eshelbyGrad δ e₂ x =
      (δ ^ 2 / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) • !₂[-2 * x 0 * x 1, x 0 ^ 2 - x 1 ^ 2] := by
  rw [eshelbyGrad_notMem_ball hx]
  have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hn4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnsq]
  rw [hn4, inner_e₂_left]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, PiLp.sub_apply, e₂_apply_zero,
      Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_sub]
    ring
  · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, PiLp.sub_apply, e₂_apply_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_one, hnsq]
    ring

/-- Norm of `eshelbyGrad δ ν x` outside `ball 0 δ`. -/
theorem norm_eshelbyGrad_notMem_ball {δ : ℝ} (hδ : 0 < δ) {ν x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ball 0 δ) :
    ‖eshelbyGrad δ ν x‖ = (δ ^ 2 / (2 * ‖x‖ ^ 2)) * ‖ν‖ := by
  rw [eshelbyGrad_notMem_ball hx]
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hδ (by simpa [mem_ball_zero_iff] using hx)
  have hsq : ‖‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x‖ ^ 2 = (‖x‖ ^ 2 * ‖ν‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsqabs : |2 * ⟪ν, x⟫_ℝ| ^ 2 = 4 * ⟪ν, x⟫_ℝ ^ 2 := by
      rw [sq_abs]
      ring
    nlinarith [hsqabs]
  have hnorm_vec : ‖‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x‖ = ‖x‖ ^ 2 * ‖ν‖ := by
    have h1 : 0 ≤ ‖‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ ^ 2 * ‖ν‖ := by positivity
    nlinarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_vec]
  field_simp [hxpos.ne']

/-! ### Differentiability, harmonicity, Lipschitz, and weak derivative of `eshelbyDisp` -/

/-- Inside `ball 0 δ`, `eshelbyDisp δ ν` is Fréchet differentiable with gradient `eshelbyGrad δ ν`.
-/
theorem hasFDerivAt_eshelbyDisp_ball {δ : ℝ} (ν : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 δ) :
    HasFDerivAt (eshelbyDisp δ ν) (innerSL ℝ (eshelbyGrad δ ν x)) x := by
  rw [eshelbyGrad_ball hx]
  have hev : eshelbyDisp δ ν =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * ⟪ν, y⟫_ℝ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [mem_ball_zero_iff] at hy
    simp [eshelbyDisp, eshelbyVec, hy, real_inner_smul_right]
  have hd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪ν, y⟫_ℝ)
      ((1 / 2 : ℝ) • innerSL ℝ ν) x :=
    (innerSL ℝ ν).hasFDerivAt.const_mul (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp

/-- Outside `closedBall 0 δ` (`0 ≤ δ`), `eshelbyDisp δ ν` is Fréchet differentiable with gradient
`eshelbyGrad δ ν`. -/
theorem hasFDerivAt_eshelbyDisp_compl_closedBall {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (closedBall 0 δ)ᶜ) :
    HasFDerivAt (eshelbyDisp δ ν) (innerSL ℝ (eshelbyGrad δ ν x)) x := by
  have hx_not : x ∉ ball 0 δ := fun h ↦ hx (ball_subset_closedBall h)
  rw [eshelbyGrad_notMem_ball hx_not]
  have hx_lt : δ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt hδ hx_lt).ne'
  have hx_norm_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  have hev : eshelbyDisp δ ν =ᶠ[𝓝 x]
      fun y ↦ (δ ^ 2 / 2 : ℝ) * (⟪ν, y⟫_ℝ * (‖y‖ ^ 2)⁻¹) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have hy_lt : δ < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
    have hy_not : ¬ ‖y‖ < δ := not_lt.mpr hy_lt.le
    simp only [eshelbyDisp, eshelbyVec, hy_not, ↓reduceIte, real_inner_smul_right]
    ring
  have h1 : HasFDerivAt (fun y ↦ ⟪ν, y⟫_ℝ) (innerSL ℝ ν) x := (innerSL ℝ ν).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹)
      ((-((‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasDerivAt_inv hx_norm_sq_ne).comp_hasFDerivAt x h2
  have hd : HasFDerivAt (fun y ↦ (δ ^ 2 / 2 : ℝ) * (⟪ν, y⟫_ℝ * (‖y‖ ^ 2)⁻¹))
      ((δ ^ 2 / 2 : ℝ) •
        (⟪ν, x⟫_ℝ • ((-((‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ x)) +
          (‖x‖ ^ 2)⁻¹ • innerSL ℝ ν)) x :=
    (h1.mul hinv).const_mul (δ ^ 2 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, real_inner_smul_left, inner_sub_left]
  field_simp [hx_norm_sq_ne]
  ring

/-- Inside `ball 0 δ`, `eshelbyDisp δ ν` is affine, hence harmonic. -/
theorem harmonicOnNhd_eshelbyDisp_ball (δ : ℝ) (ν : EuclideanSpace ℝ (Fin 2)) :
    HarmonicOnNhd (eshelbyDisp δ ν) (ball 0 δ) := by
  intro x hx
  have hev : eshelbyDisp δ ν =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * ⟪ν, y⟫_ℝ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [mem_ball_zero_iff] at hy
    simp [eshelbyDisp, eshelbyVec, hy, real_inner_smul_right]
  refine (harmonicAt_congr_nhds hev).mpr ?_
  have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪ν, y⟫_ℝ) =
      ⇑((1 / 2 : ℝ) • innerSL ℝ ν) := by
    ext y
    simp
  rw [hlin]
  refine ⟨((1 / 2 : ℝ) • innerSL ℝ ν).contDiff.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [TauCeti.laplacian_eq_traceL]
  have hfun : fderiv ℝ (⇑((1 / 2 : ℝ) • innerSL ℝ ν)) =
      fun _ ↦ (1 / 2 : ℝ) • innerSL ℝ ν := funext fun _ ↦ ContinuousLinearMap.fderiv _
  rw [hfun]
  simp

/-- Outside `closedBall 0 δ` (`0 ≤ δ`), `eshelbyDisp δ ν` is harmonic. -/
theorem harmonicOnNhd_eshelbyDisp_compl_closedBall {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : EuclideanSpace ℝ (Fin 2)) :
    HarmonicOnNhd (eshelbyDisp δ ν) (closedBall 0 δ)ᶜ := by
  intro x hx
  let l : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hx_lt : δ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt hδ hx_lt).ne'
  have hlx_ne : l x ≠ 0 := by simpa using l.injective.ne hx_ne
  have hev : eshelbyDisp δ ν =ᶠ[𝓝 x]
      (fun z : ℂ ↦ (δ ^ 2 / 2 : ℝ) * ((l ν * z⁻¹).re)) ∘ l := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have hy_lt : δ < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
    have hy_not : ¬ ‖y‖ < δ := not_lt.mpr hy_lt.le
    have hnormSq : Complex.normSq (l y) = ‖y‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, l.norm_map]
    have hre : (l ν * (l y)⁻¹).re = ⟪ν, y⟫_ℝ / ‖y‖ ^ 2 := by
      rw [Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ← hnormSq, ← Complex.inner, l.inner_map_map, real_inner_comm,
        div_eq_mul_inv]
    simp only [Function.comp_apply, eshelbyDisp, eshelbyVec, hy_not, ↓reduceIte,
      real_inner_smul_right, hre]
    ring
  refine (harmonicAt_congr_nhds hev).mpr ?_
  rw [TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff]
  have han : AnalyticAt ℂ (fun z : ℂ ↦ l ν * z⁻¹) (l x) :=
    analyticAt_const.mul (analyticAt_id.inv hlx_ne)
  convert han.harmonicAt_re.const_smul (c := δ ^ 2 / 2) using 1

/-- `eshelbyVec δ` is globally `(1 / 2)`-Lipschitz on `ℝ²` when `0 ≤ δ`. -/
theorem lipschitzWith_eshelbyVec {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith (1 / 2 : ℝ≥0) (eshelbyVec δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm]
  have houter : ∀ a b : EuclideanSpace ℝ (Fin 2), δ ≤ ‖a‖ → δ ≤ ‖b‖ → a ≠ 0 → b ≠ 0 →
      ‖(δ ^ 2 / (2 * ‖a‖ ^ 2)) • a - (δ ^ 2 / (2 * ‖b‖ ^ 2)) • b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    intro a b ha hb ha0 hb0
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hid : ‖(1 / ‖a‖ ^ 2) • a - (1 / ‖b‖ ^ 2) • b‖ ^ 2 =
        (‖a - b‖ / (‖a‖ * ‖b‖)) ^ 2 := by
      rw [norm_sub_sq_real, div_pow, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hna.ne', hnb.ne']
      ring
    have hnorm_inv : ‖(1 / ‖a‖ ^ 2) • a - (1 / ‖b‖ ^ 2) • b‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
      have h1 : 0 ≤ ‖(1 / ‖a‖ ^ 2) • a - (1 / ‖b‖ ^ 2) • b‖ := norm_nonneg _
      have h2 : 0 ≤ ‖a - b‖ / (‖a‖ * ‖b‖) := by positivity
      nlinarith
    have hfact : (δ ^ 2 / (2 * ‖a‖ ^ 2)) • a - (δ ^ 2 / (2 * ‖b‖ ^ 2)) • b =
        (δ ^ 2 / 2) • ((1 / ‖a‖ ^ 2) • a - (1 / ‖b‖ ^ 2) • b) := by
      rw [smul_sub, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hfact, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_inv]
    have hδsq : δ ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
    rw [show (δ ^ 2 / 2) * (‖a - b‖ / (‖a‖ * ‖b‖)) =
        (1 / 2 : ℝ) * ‖a - b‖ * (δ ^ 2 / (‖a‖ * ‖b‖)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hδsq)
  have hmixed : ∀ a b : EuclideanSpace ℝ (Fin 2), ‖a‖ < δ → δ ≤ ‖b‖ →
      ‖(1 / 2 : ℝ) • a - (δ ^ 2 / (2 * ‖b‖ ^ 2)) • b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    intro a b ha hb
    have hδ_pos : 0 < δ := lt_of_le_of_lt (norm_nonneg a) ha
    have hnb : 0 < ‖b‖ := lt_of_lt_of_le hδ_pos hb
    set t : ℝ := δ ^ 2 / ‖b‖ ^ 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hcs : ⟪a, b⟫_ℝ ≤ δ * ‖b‖ :=
      (real_inner_le_norm a b).trans (mul_le_mul_of_nonneg_right ha.le (norm_nonneg b))
    have hdiff : ‖a - b‖ ^ 2 - ‖a - t • b‖ ^ 2 =
        (1 - t) * (‖b‖ ^ 2 + δ ^ 2 - 2 * ⟪a, b⟫_ℝ) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0,
        inner_smul_right]
      have htb : t * ‖b‖ ^ 2 = δ ^ 2 := by simp only [t]; field_simp [hnb.ne']
      have ht2b : (t * ‖b‖) ^ 2 = t * δ ^ 2 := by
        rw [mul_pow, ← htb]
        ring
      nlinarith [htb, ht2b]
    have hnn : 0 ≤ (1 - t) * (‖b‖ ^ 2 + δ ^ 2 - 2 * ⟪a, b⟫_ℝ) :=
      mul_nonneg (sub_nonneg.mpr ht1) (by nlinarith [sq_nonneg (‖b‖ - δ)])
    have hle : ‖a - t • b‖ ≤ ‖a - b‖ := by
      have hsq : ‖a - t • b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (a - t • b), norm_nonneg (a - b)]
    have hfact : (1 / 2 : ℝ) • a - (δ ^ 2 / (2 * ‖b‖ ^ 2)) • b = (1 / 2 : ℝ) • (a - t • b) := by
      simp only [t, smul_sub, smul_smul]
      congr 2
      ring
    rw [hfact, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  simp only [eshelbyVec]
  split_ifs with hx hy hy
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  · exact hmixed x y hx (not_lt.mp hy)
  · rw [norm_sub_rev ((δ ^ 2 / (2 * ‖x‖ ^ 2)) • x), norm_sub_rev x y]
    exact hmixed y x hy (not_lt.mp hx)
  · rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp
    · exact houter x y (not_lt.mp hx) (not_lt.mp hy)
        (norm_ne_zero_iff.mp (lt_of_lt_of_le hδ_pos (not_lt.mp hx)).ne')
        (norm_ne_zero_iff.mp (lt_of_lt_of_le hδ_pos (not_lt.mp hy)).ne')

/-- `eshelbyDisp δ ν` is globally Lipschitz, hence locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_eshelbyDisp {δ : ℝ} (hδ : 0 ≤ δ) (ν : EuclideanSpace ℝ (Fin 2)) :
    LocallyLipschitzOn Set.univ (eshelbyDisp δ ν) := by
  have hL : LipschitzWith ((1 / 2 : ℝ≥0) * ‖ν‖₊) (eshelbyDisp δ ν) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, eshelbyDisp_def, eshelbyDisp_def, ← inner_sub_right]
    calc |⟪ν, eshelbyVec δ x - eshelbyVec δ y⟫_ℝ|
        ≤ ‖ν‖ * ‖eshelbyVec δ x - eshelbyVec δ y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ν‖ * (((1 / 2 : ℝ≥0) : ℝ) * dist x y) := by
          gcongr
          simpa [dist_eq_norm] using (lipschitzWith_eshelbyVec hδ).dist_le_mul x y
      _ = ((1 / 2 : ℝ≥0) * ‖ν‖₊ : ℝ) * dist x y := by
          simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, coe_nnNorm]
          ring
  exact locallyLipschitzOn_univ.mpr hL.locallyLipschitz

/-- `eshelbyGrad δ ν` is the weak gradient of `eshelbyDisp δ ν` on all of `ℝ²`. -/
theorem hasWeakFDerivOn_eshelbyDisp {δ : ℝ} (hδ : 0 ≤ δ) (ν : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (eshelbyDisp δ ν) (fun x ↦ innerSL ℝ (eshelbyGrad δ ν x)) := by
  refine (locallyLipschitzOn_eshelbyDisp hδ ν).hasWeakFDerivOn ?_
  have hsphere : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ sphere (0 : _) δ :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 δ)
  filter_upwards [hsphere] with x hx _
  rw [mem_sphere_zero_iff_norm] at hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact hasFDerivAt_eshelbyDisp_ball ν (by simpa [mem_ball_zero_iff] using hlt)
  · exact hasFDerivAt_eshelbyDisp_compl_closedBall hδ ν
      (by simpa [mem_closedBall_zero_iff] using hgt)

/-! ### Weak divergence-free identity for `∇v_ν - 1_{B_δ} ν` -/

private noncomputable def complexFluxForm (w : ℂ → ℂ) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    (innerSL ℝ (Complex.I * w z))

private theorem complexFluxForm_apply (w : ℂ → ℂ) (z u : ℂ) :
    complexFluxForm w z (fun _ ↦ u) = ⟪Complex.I * w z, u⟫_ℝ := rfl

private theorem complexFluxForm_apply_I (w : ℂ → ℂ) (z : ℂ) :
    complexFluxForm w z (fun _ ↦ Complex.I) = (w z).re := by
  rw [complexFluxForm_apply, Complex.inner]
  simp [Complex.mul_re]

private theorem complexFluxForm_apply_one (w : ℂ → ℂ) (z : ℂ) :
    complexFluxForm w z (fun _ ↦ 1) = -(w z).im := by
  rw [complexFluxForm_apply, Complex.inner]
  simp [Complex.mul_re]

private theorem contDiffAt_complexFluxForm {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 1 w z) :
    ContDiffAt ℝ 1 (complexFluxForm w) z := by
  let L : ℂ →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.comp (innerSL ℝ)).comp
      ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)
  have hfun : complexFluxForm w = L ∘ w := by
    ext z v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv, complexFluxForm_apply]
    rfl
  rw [hfun]
  exact L.contDiff.contDiffAt.comp z hw

private theorem extDeriv_complexFluxForm_of_divZero {ψ : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hψ : ContDiffAt ℝ 1 ψ z) (hF : ContDiffAt ℝ 1 F z)
    (hdiv : fderiv ℝ (fun y ↦ (F y).re) z 1 + fderiv ℝ (fun y ↦ (F y).im) z Complex.I = 0) :
    extDeriv (complexFluxForm (fun y ↦ ψ y • F y)) z ![1, Complex.I] =
      ⟪F z, ∇ ψ z⟫_ℝ := by
  have hω : DifferentiableAt ℝ (complexFluxForm (fun y ↦ ψ y • F y)) z :=
    (contDiffAt_complexFluxForm (hψ.smul hF)).differentiableAt one_ne_zero
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hω 1 Complex.I]
  have hre : (fun y ↦ complexFluxForm (fun w ↦ ψ w • F w) y (fun _ ↦ Complex.I)) =
      fun y ↦ ψ y * (F y).re := funext fun y ↦ by
    rw [complexFluxForm_apply_I, Complex.smul_re]
    rfl
  have him : (fun y ↦ complexFluxForm (fun w ↦ ψ w • F w) y (fun _ ↦ 1)) =
      fun y ↦ -(ψ y * (F y).im) := funext fun y ↦ by
    rw [complexFluxForm_apply_one, Complex.smul_im]
    rfl
  rw [hre, him]
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiableAt one_ne_zero
  have hFd : DifferentiableAt ℝ F z := hF.differentiableAt one_ne_zero
  have hFre : DifferentiableAt ℝ (fun y ↦ (F y).re) z := Complex.reCLM.differentiableAt.comp z hFd
  have hFim : DifferentiableAt ℝ (fun y ↦ (F y).im) z := Complex.imCLM.differentiableAt.comp z hFd
  rw [fderiv_fun_mul hψd hFre, fderiv_fun_neg, fderiv_fun_mul hψd hFim]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, sub_neg_eq_add]
  have hgrad : ⟪F z, ∇ ψ z⟫_ℝ =
      (F z).re * fderiv ℝ ψ z 1 + (F z).im * fderiv ℝ ψ z Complex.I := by
    rw [← Complex.orthonormalBasisOneI.sum_inner_mul_inner (F z) (∇ ψ z), Fin.sum_univ_two]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_gradient_right, RCLike.conj_to_real]
    simp [Complex.inner]
  rw [hgrad]
  have hid : ψ z * fderiv ℝ (fun y ↦ (F y).re) z 1 + (F z).re * fderiv ℝ ψ z 1 +
      (ψ z * fderiv ℝ (fun y ↦ (F y).im) z Complex.I + (F z).im * fderiv ℝ ψ z Complex.I) =
      (F z).re * fderiv ℝ ψ z 1 + (F z).im * fderiv ℝ ψ z Complex.I +
        ψ z * (fderiv ℝ (fun y ↦ (F y).re) z 1 + fderiv ℝ (fun y ↦ (F y).im) z Complex.I) := by
    ring
  rw [hid, hdiv, mul_zero, add_zero]

private lemma complex_v_out_div_zero (δ : ℝ) (w₀ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    let F_out : ℂ → ℂ := fun y ↦
      (δ ^ 2 / (2 * ‖y‖ ^ 4)) • (‖y‖ ^ 2 • w₀ - (2 * ⟪w₀, y⟫_ℝ) • y)
    fderiv ℝ (fun y ↦ (F_out y).re) z 1 +
      fderiv ℝ (fun y ↦ (F_out y).im) z Complex.I = 0 := by
  intro F_out
  let v_out : ℂ → ℝ := fun y ↦ (δ ^ 2 / 2 : ℝ) * (⟪w₀, y⟫_ℝ * (‖y‖ ^ 2)⁻¹)
  have hv_out_harm : HarmonicOnNhd v_out {0}ᶜ := by
    intro y hy
    have hnormSq : ∀ u : ℂ, Complex.normSq u = ‖u‖ ^ 2 := fun u ↦ by
      rw [Complex.normSq_eq_norm_sq]
    have hfn : v_out = fun u ↦ (δ ^ 2 / 2 : ℝ) • (w₀ * u⁻¹).re := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [v_out]
      · have hre : (w₀ * u⁻¹).re = ⟪w₀, u⟫_ℝ * (‖u‖ ^ 2)⁻¹ := by
          rw [Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, ← hnormSq, ← Complex.inner, real_inner_comm]
        simp [v_out, hre, smul_eq_mul]
    rw [hfn]
    have han : AnalyticAt ℂ (fun u : ℂ ↦ w₀ * u⁻¹) y :=
      analyticAt_const.mul (analyticAt_id.inv hy)
    convert han.harmonicAt_re.const_smul (c := δ ^ 2 / 2) using 1
  have hFout_grad : ∀ y : ℂ, y ≠ 0 → F_out y = ∇ v_out y := by
    intro y hy
    have h1 : HasFDerivAt (fun u : ℂ ↦ ⟪w₀, u⟫_ℝ) (innerSL ℝ w₀) y := (innerSL ℝ w₀).hasFDerivAt
    have h2 : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) ((2 : ℕ) • innerSL ℝ y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hnsq_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hinv : HasFDerivAt (fun u : ℂ ↦ (‖u‖ ^ 2)⁻¹)
        ((-((‖y‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ y)) y :=
      (hasDerivAt_inv hnsq_ne).comp_hasFDerivAt y h2
    have hd : HasFDerivAt v_out (innerSL ℝ (F_out y)) y := by
      refine ((h1.mul hinv).const_mul (δ ^ 2 / 2 : ℝ)).congr_fderiv ?_
      ext u
      simp only [smul_apply, add_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul, real_inner_smul_left, inner_sub_left, F_out]
      field_simp [hnsq_ne]
      ring
    apply (InnerProductSpace.toDual ℝ ℂ).injective
    rw [toDual_gradient, hd.fderiv]
    rfl
  have heq_f : F_out =ᶠ[𝓝 z] ∇ v_out := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    exact hFout_grad y hy
  have hv_cd : ContDiffAt ℝ 2 v_out z := (hv_out_harm z hz).1
  have hv_lap : Δ v_out z = 0 := (hv_out_harm z hz).2.eq_of_nhds
  have hre_eq : fderiv ℝ (fun y ↦ (F_out y).re) z 1 =
      fderiv ℝ (fun y ↦ fderiv ℝ v_out y 1) z 1 := by
    have hfun : (fun y ↦ (F_out y).re) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ v_out y 1 := by
      filter_upwards [heq_f, (hv_cd.eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt (by simp)] with y hy1 hy2
      have hin1 : (∇ v_out y).re = ⟪(1 : ℂ), ∇ v_out y⟫_ℝ := by
        rw [Complex.inner]
        simp
      rw [hy1, hin1, inner_gradient_right]
      simp
    rw [hfun.fderiv_eq]
  have him_eq : fderiv ℝ (fun y ↦ (F_out y).im) z Complex.I =
      fderiv ℝ (fun y ↦ fderiv ℝ v_out y Complex.I) z Complex.I := by
    have hfun : (fun y ↦ (F_out y).im) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ v_out y Complex.I := by
      filter_upwards [heq_f, (hv_cd.eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt (by simp)] with y hy1 hy2
      have hinI : (∇ v_out y).im = ⟪Complex.I, ∇ v_out y⟫_ℝ := by
        rw [Complex.inner]
        simp
      rw [hy1, hinI, inner_gradient_right]
      simp
    rw [hfun.fderiv_eq]
  rw [hre_eq, him_eq,
    ← TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hv_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    hv_lap]

private lemma complex_F_out_contDiffAt (δ : ℝ) (w₀ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun y : ℂ ↦
      (δ ^ 2 / (2 * ‖y‖ ^ 4)) • (‖y‖ ^ 2 • w₀ - (2 * ⟪w₀, y⟫_ℝ) • y)) z := by
  have h1 : ContDiffAt ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ 2) z := contDiff_norm_sq ℝ |>.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ 4) z := by
    simpa only [show (fun y : ℂ ↦ ‖y‖ ^ 4) = fun y ↦ (‖y‖ ^ 2) ^ 2 by ext y; ring] using
      h1.pow 2
  have h2_ne : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hz)
  have hsc : ContDiffAt ℝ 1 (fun y : ℂ ↦ δ ^ 2 / (2 * ‖y‖ ^ 4)) z :=
    contDiffAt_const.div (contDiffAt_const.mul h2) (by positivity)
  have hvec : ContDiffAt ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ 2 • w₀ - (2 * ⟪w₀, y⟫_ℝ) • y) z :=
    (h1.smul contDiffAt_const).sub
      ((contDiffAt_const.mul (innerSL ℝ w₀).contDiff.contDiffAt).smul contDiffAt_id)
  exact hsc.smul hvec

private lemma complex_flux_integral_eq_zero {δ R : ℝ} (hδ : 0 < δ) (hδR : δ < R) (w₀ : ℂ)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : tsupport ψ ⊆ ball (0 : ℂ) R) :
    let F_in : ℂ → ℂ := fun _ ↦ -(1 / 2 : ℝ) • w₀
    let F_out : ℂ → ℂ := fun z ↦
      (δ ^ 2 / (2 * ‖z‖ ^ 4)) • (‖z‖ ^ 2 • w₀ - (2 * ⟪w₀, z⟫_ℝ) • z)
    (∫ z in closedBall (0 : ℂ) δ, ⟪F_in z, ∇ ψ z⟫_ℝ) +
      (∫ z in {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, ⟪F_out z, ∇ ψ z⟫_ℝ) = 0 := by
  intro F_in F_out
  have hR_pos : 0 < R := hδ.trans hδR
  have hin_stokes := TauCeti.integral_extDeriv_closedBall
    (ω := complexFluxForm (fun y ↦ ψ y • F_in y)) (z₀ := (0 : ℂ)) hδ.le
    (fun z _ ↦ contDiffAt_complexFluxForm
      (((hψ.of_le (by simp)).contDiffAt).smul contDiffAt_const))
  have hout_stokes := TauCeti.integral_extDeriv_annulus
    (ω := complexFluxForm (fun y ↦ ψ y • F_out y)) (z₀ := (0 : ℂ)) hδ.le hδR.le
    (fun z hz ↦ contDiffAt_complexFluxForm
      (((hψ.of_le (by simp)).contDiffAt).smul
        (complex_F_out_contDiffAt δ w₀
          (by simpa using norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hz.1).ne'))))
  have hin_lhs : (∫ z in closedBall (0 : ℂ) δ,
      extDeriv (complexFluxForm (fun y ↦ ψ y • F_in y)) z ![1, Complex.I]) =
      ∫ z in closedBall (0 : ℂ) δ, ⟪F_in z, ∇ ψ z⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
    exact extDeriv_complexFluxForm_of_divZero (hψ.of_le (by simp)).contDiffAt
      contDiffAt_const (by simp only [F_in]; simp)
  have hsub0 : {z : ℂ | δ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} = {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    ext z; simp
  have hout_lhs : (∫ z in {z : ℂ | δ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R},
      extDeriv (complexFluxForm (fun y ↦ ψ y • F_out y)) z ![1, Complex.I]) =
      ∫ z in {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, ⟪F_out z, ∇ ψ z⟫_ℝ := by
    rw [hsub0]
    refine setIntegral_congr_fun (by measurability) fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hz.1).ne'
    exact extDeriv_complexFluxForm_of_divZero (hψ.of_le (by simp)).contDiffAt
      (complex_F_out_contDiffAt δ w₀ hz_ne) (complex_v_out_div_zero δ w₀ hz_ne)
  have hbd_R : (∫ θ in -Real.pi..Real.pi,
      complexFluxForm (fun y ↦ ψ y • F_out y) (circleMap 0 R θ)
        (fun _ ↦ circleMap 0 R θ * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_]
    · exact intervalIntegral.integral_zero
    · have hnot : circleMap 0 R θ ∉ ball (0 : ℂ) R := by
        simp [abs_of_pos hR_pos]
      have hψ0 : ψ (circleMap 0 R θ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (hsupp hmem)
      simp [complexFluxForm_apply, hψ0]
  have hbd_eq : (∫ θ in -Real.pi..Real.pi,
      complexFluxForm (fun y ↦ ψ y • F_in y) (circleMap 0 δ θ)
        (fun _ ↦ circleMap 0 δ θ * Complex.I)) =
      ∫ θ in -Real.pi..Real.pi,
        complexFluxForm (fun y ↦ ψ y • F_out y) (circleMap 0 δ θ)
          (fun _ ↦ circleMap 0 δ θ * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set z := circleMap 0 δ θ
    have hzn : ‖z‖ = δ := by simp [z, abs_of_pos hδ]
    rw [complexFluxForm_apply, complexFluxForm_apply]
    have hrot : ∀ a b : ℂ, ⟪Complex.I * a, b * Complex.I⟫_ℝ = ⟪a, b⟫_ℝ := fun a b ↦ by
      rw [mul_comm b Complex.I, Complex.inner, Complex.inner]
      simp [Complex.mul_re, Complex.mul_im]
    have hin_val : ⟪F_in z, z⟫_ℝ = -(1 / 2 : ℝ) * ⟪w₀, z⟫_ℝ := by
      simp only [F_in, real_inner_smul_left]
    have hout_val : ⟪F_out z, z⟫_ℝ = -(1 / 2 : ℝ) * ⟪w₀, z⟫_ℝ := by
      simp only [F_out, hzn, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
      field_simp [hδ.ne']
      ring
    rw [hrot, hrot, real_inner_smul_left, hin_val, real_inner_smul_left, hout_val]
  rw [hin_lhs] at hin_stokes
  rw [hout_lhs, hbd_R, zero_sub] at hout_stokes
  rw [hin_stokes, hout_stokes, hbd_eq, add_neg_cancel]

/-- Weak divergence-free property of the Eshelby stress perturbation: for every test function
`φ ∈ 𝓓(⊤, ℝ)`, `∫ x, ⟪eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x, ∇ φ x⟫ = 0`.
-/
theorem integral_inner_eshelbyGrad_sub_indicator_gradient_eq_zero {δ : ℝ} (hδ : 0 < δ)
    (ν : EuclideanSpace ℝ (Fin 2)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ x, ⟪eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x,
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  let l : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let w₀ : ℂ := l ν
  let ψ : ℂ → ℝ := (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ l.symm
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := φ.contDiff.comp l.symm.toContinuousLinearEquiv.contDiff
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph l.symm.toHomeomorph
  have hgrad_transport : ∀ x, ⟪eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x,
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ⟪l (eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x), ∇ ψ (l x)⟫_ℝ := by
    intro x
    rw [← l.inner_map_map]
    congr 1
    apply (InnerProductSpace.toDual ℝ ℂ).injective
    rw [toDual_gradient]
    ext v
    rw [toDual_apply_apply, ← l.apply_symm_apply v, l.inner_map_map, inner_gradient_left]
    have hd : HasFDerivAt (fun y ↦ ψ (l y)) ((fderiv ℝ ψ (l x)).comp (l : _ →L[ℝ] ℂ)) x :=
      (hψ_smooth.differentiable (by simp) (l x)).hasFDerivAt.comp x
        l.toContinuousLinearEquiv.hasFDerivAt
    have hcomp : (fun y ↦ ψ (l y)) = (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      ext y; simp [ψ]
    rw [← hcomp, hd.fderiv]
    simp
  let F_in : ℂ → ℂ := fun _ ↦ -(1 / 2 : ℝ) • w₀
  let F_out : ℂ → ℂ := fun z ↦
    (δ ^ 2 / (2 * ‖z‖ ^ 4)) • (‖z‖ ^ 2 • w₀ - (2 * ⟪w₀, z⟫_ℝ) • z)
  have hFin_eq : ∀ z ∈ ball (0 : ℂ) δ,
      l (eshelbyGrad δ ν (l.symm z) - (ball 0 δ).indicator (fun _ ↦ ν) (l.symm z)) = F_in z := by
    intro z hz
    have hlz : l.symm z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      simpa [mem_ball_zero_iff, l.symm.norm_map] using hz
    rw [eshelbyGrad_ball hlz, indicator_of_mem hlz, map_sub, map_smul]
    simp only [F_in, w₀]
    module
  have hFout_eq : ∀ z : ℂ, z ∉ ball (0 : ℂ) δ →
      l (eshelbyGrad δ ν (l.symm z) - (ball 0 δ).indicator (fun _ ↦ ν) (l.symm z)) =
        F_out z := by
    intro z hz
    have hlz : l.symm z ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      simpa [mem_ball_zero_iff, l.symm.norm_map] using hz
    rw [eshelbyGrad_notMem_ball hlz, indicator_of_notMem hlz, sub_zero, map_smul, map_sub,
      map_smul, map_smul, l.apply_symm_apply, l.symm.norm_map,
      show ⟪ν, l.symm z⟫_ℝ = ⟪w₀, z⟫_ℝ by simpa [w₀] using (l.inner_map_map ν (l.symm z)).symm]
  obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max (δ + 1) R₀
  have hδR : δ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsupp_R : tsupport ψ ⊆ ball (0 : ℂ) R :=
    hR₀.trans (ball_subset_ball (le_max_right _ _))
  have hsum_C : (∫ z in closedBall (0 : ℂ) δ, ⟪F_in z, ∇ ψ z⟫_ℝ) +
      (∫ z in {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, ⟪F_out z, ∇ ψ z⟫_ℝ) = 0 :=
    complex_flux_integral_eq_zero hδ hδR w₀ hψ_smooth hsupp_R
  set G : ℂ → ℝ := fun z ↦ ⟪l (eshelbyGrad δ ν (l.symm z) -
    (ball 0 δ).indicator (fun _ ↦ ν) (l.symm z)), ∇ ψ z⟫_ℝ
  have hmain_eq : ∫ x, ⟪eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x,
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = ∫ z : ℂ, G z := by
    have hfun : (fun x ↦ ⟪eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x,
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) = G ∘ l := by
      ext x
      simp [G, hgrad_transport]
    rw [hfun]
    exact Complex.orthonormalBasisOneI.measurePreserving_repr_symm.integral_comp
      l.toHomeomorph.measurableEmbedding G
  rw [hmain_eq]
  have hG_zero : ∀ z ∉ closedBall (0 : ℂ) R, G z = 0 := by
    intro z hz
    have hnot_ball : z ∉ ball (0 : ℂ) R := fun h ↦ hz (ball_subset_closedBall h)
    have hnot_tsupp : z ∉ tsupport ψ := fun h ↦ hnot_ball (hsupp_R h)
    simp [G, gradient, fderiv_of_notMem_tsupport ℝ hnot_tsupp]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero]
  have hsplit_set :
      closedBall (0 : ℂ) R = closedBall (0 : ℂ) δ ∪ {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R} := by
    ext z
    simp only [mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    constructor
    · intro hz
      rcases le_or_gt ‖z‖ δ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hz⟩
    · rintro (h | h)
      · exact h.trans hδR.le
      · exact h.2
  have hdisj : Disjoint (closedBall (0 : ℂ) δ) {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R} := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [mem_closedBall_zero_iff, mem_ofPred_eq] at hz1 hz2
    linarith
  have hG_in_ae : ∀ᵐ z ∂volume, z ∈ closedBall (0 : ℂ) δ → G z = ⟪F_in z, ∇ ψ z⟫_ℝ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 δ)] with z
      hzs hzcb
    rw [mem_sphere_zero_iff_norm] at hzs
    rw [mem_closedBall_zero_iff] at hzcb
    simp only [G, hFin_eq z (mem_ball_zero_iff.mpr (lt_of_le_of_ne hzcb hzs))]
  have hG_out_ae : {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R} =ᵐ[volume]
      {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 δ)] with z hzs
    rw [mem_sphere_zero_iff_norm] at hzs
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hzs), h.2⟩⟩
  have hgrad_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hψ_smooth.continuous_fderiv (by simp))
  have hint_in : IntegrableOn (fun z ↦ ⟪F_in z, ∇ ψ z⟫_ℝ) (closedBall (0 : ℂ) δ) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 δ)
      (continuous_const.inner hgrad_cont).continuousOn
  have hint_out : IntegrableOn (fun z ↦ ⟪F_out z, ∇ ψ z⟫_ℝ) {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    refine ContinuousOn.integrableOn_compact
      ((isCompact_closedBall 0 R).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2) ?_
    have hFc : ContinuousOn F_out {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R} := fun z hz ↦
      (complex_F_out_contDiffAt δ w₀
        (norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hz.1).ne')).continuousAt.continuousWithinAt
    exact hFc.inner hgrad_cont.continuousOn
  have hint_G_in : IntegrableOn G (closedBall (0 : ℂ) δ) :=
    hint_in.congr_fun_ae (Filter.EventuallyEq.symm ((ae_restrict_iff' measurableSet_closedBall).mpr
      hG_in_ae))
  have hG_out_eq : ∀ z ∈ {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R}, G z = ⟪F_out z, ∇ ψ z⟫_ℝ := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    have hz_not : z ∉ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, not_lt]
      exact hz.1.le
    exact congrArg (fun u ↦ ⟪u, ∇ ψ z⟫_ℝ) (hFout_eq z hz_not)
  have hint_G_out : IntegrableOn G {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R} := by
    have hsub : {z : ℂ | δ < ‖z‖ ∧ ‖z‖ ≤ R} ⊆ {z : ℂ | δ ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
      fun z hz ↦ ⟨hz.1.le, hz.2⟩
    exact (hint_out.mono_set hsub).congr_fun (fun z hz ↦ (hG_out_eq z hz).symm) (by measurability)
  rw [hsplit_set, setIntegral_union hdisj (by measurability) hint_G_in hint_G_out,
    setIntegral_congr_ae measurableSet_closedBall hG_in_ae,
    setIntegral_congr_fun (by measurability) hG_out_eq, setIntegral_congr_set hG_out_ae, hsum_C]

/-- Shifted weak divergence-free property of the Eshelby stress perturbation centered at `y`. -/
theorem integral_inner_eshelbyGrad_sub_indicator_gradient_shift_eq_zero {δ : ℝ} (hδ : 0 < δ)
    (y ν : EuclideanSpace ℝ (Fin 2)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ x, ⟪eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x,
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  have hmaps : MapsTo (· + -y)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ _ ↦ trivial
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    TauCeti.translateTestFunction hmaps φ
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) z = ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (z + y) := by
    intro z
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    dsimp only [ψ]
    rw [toDual_gradient, toDual_gradient, TauCeti.fderiv_translateTestFunction hmaps φ z,
      sub_neg_eq_add]
  have hshift : ∫ x, ⟪eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x,
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ z, ⟪eshelbyGrad δ ν z - (ball 0 δ).indicator (fun _ ↦ ν) z,
        ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) z⟫_ℝ := by
    rw [← integral_add_right_eq_self _ y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmem : z + y ∈ ball y δ ↔ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      simp [mem_ball, dist_eq_norm]
    have hind : (ball y δ).indicator (fun _ ↦ ν) (z + y) =
        (ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator (fun _ ↦ ν) z := by
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ
      · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]
    simp only [add_sub_cancel_right, hgrad z, hind]
  rw [hshift]
  exact integral_inner_eshelbyGrad_sub_indicator_gradient_eq_zero hδ ν ψ

/-! ### Exact `L²` energy identity for `∇v_ν(· - y) - 1_{B_δ(y)} ν` -/

private lemma norm_sq_eshelbyGrad_sub_indicator {δ : ℝ} (hδ : 0 < δ)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x‖ ^ 2 =
      (fun r : ℝ ↦ if r < δ then (1 / 4 : ℝ) else δ ^ 4 / (4 * r ^ 4)) ‖x‖ := by
  dsimp only
  split_ifs with hxn
  · have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := mem_ball_zero_iff.mpr hxn
    rw [eshelbyGrad_ball hx, indicator_of_mem hx,
      show (1 / 2 : ℝ) • ν - ν = (-(1 / 2 : ℝ)) • ν by module,
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hν]
    norm_num
  · have hx : x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      simpa [mem_ball_zero_iff] using hxn
    rw [indicator_of_notMem hx, sub_zero, norm_eshelbyGrad_notMem_ball hδ hx, hν, mul_one]
    ring

/-- The stress-perturbation vector field
`eshelbyGrad δ ν (· - y) - (ball y δ).indicator (fun _ ↦ ν)` lies in `L²(ℝ²)` and has exact
`L²` energy `(1 / 2) * (volume (ball 0 δ)).toReal` for `‖ν‖ = 1` and `0 < δ`. -/
theorem memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin 2)) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    MemLp (fun x ↦ eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x) 2 volume ∧
      ∫ x, ‖eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 =
        (1 / 2 : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
  let f : ℝ → ℝ := fun r ↦ if r < δ then (1 / 4 : ℝ) else δ ^ 4 / (4 * r ^ 4)
  have hg_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x) volume := by
    have hm1 : Measurable (eshelbyGrad δ ν) := by
      refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        measurable_const ?_
      have hsc : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ δ ^ 2 / (2 * ‖x‖ ^ 4) :=
        measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 4))
      have hv : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖x‖ ^ 2 • ν - (2 * ⟪ν, x⟫_ℝ) • x :=
        ((continuous_norm.pow 2).smul continuous_const).measurable.sub
          (((continuous_const.mul (innerSL ℝ ν).continuous).smul continuous_id).measurable)
      exact hsc.smul hv
    have hm2 : Measurable ((ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator fun _ ↦ ν) :=
      measurable_const.indicator measurableSet_ball
    exact (hm1.sub hm2).aestronglyMeasurable
  have hr_int1 : IntegrableOn (fun r : ℝ ↦ r * f r) (Ioo 0 δ) := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc
      (f := fun r : ℝ ↦ r / 4) (continuous_id.div_const 4).continuousOn).mono_set
      Ioo_subset_Icc_self |>.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    simp [f, hr.2, div_eq_mul_inv, mul_comm]
  have hr_int2 : IntegrableOn (fun r : ℝ ↦ r * f r) (Ioi δ) := by
    have hrpow : IntegrableOn (fun r : ℝ ↦ (δ ^ 4 / 4 : ℝ) * r ^ (-3 : ℝ)) (Ioi δ) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hδ).const_mul _
    refine hrpow.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := hδ.trans hr
    have hr_not : ¬ r < δ := not_lt.mpr hr.le
    simp only [f, hr_not, ↓reduceIte]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    field_simp [hr_pos.ne']
  have hIoi_split : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hr
      rcases lt_or_ge r δ with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hδ.trans_le h2
  have hIoi_int : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) • f r) (Ioi 0) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    simp only [hfin, Nat.reduceSub, pow_one, smul_eq_mul]
    rw [hIoi_split]
    exact hr_int1.union ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hr_int2)
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖) volume :=
    (integrable_fun_norm_addHaar volume (f := f)).mpr hIoi_int
  have hnorm_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x‖ ^ 2) volume :=
    hf_int.congr (Filter.Eventually.of_forall fun x ↦
      (norm_sq_eshelbyGrad_sub_indicator hδ hν x).symm)
  have hmem0 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
      eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    exact hnorm_sq_int
  have hmem_y : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
      eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x) 2 volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          eshelbyGrad δ ν z - (ball 0 δ).indicator (fun _ ↦ ν) z) ∘ (fun x ↦ x - y) := by
      ext x
      have hmem : x ∈ ball y δ ↔ x - y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
        simp [mem_ball, dist_eq_norm]
      have hind : (ball y δ).indicator (fun _ ↦ ν) x =
          (ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator (fun _ ↦ ν) (x - y) := by
        by_cases hx : x ∈ ball y δ
        · rw [indicator_of_mem hx, indicator_of_mem (hmem.mp hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mpr hx)]
      simp only [Function.comp_apply, hind]
    rw [heq]
    exact hmem0.comp_measurePreserving (measurePreserving_sub_right volume y)
  refine ⟨hmem_y, ?_⟩
  have hshift_int : ∫ x, ‖eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 =
      ∫ x, ‖eshelbyGrad δ ν x - (ball 0 δ).indicator (fun _ ↦ ν) x‖ ^ 2 := by
    rw [← integral_add_right_eq_self _ y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmem : z + y ∈ ball y δ ↔ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      simp [mem_ball, dist_eq_norm]
    have hind : (ball y δ).indicator (fun _ ↦ ν) (z + y) =
        (ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator (fun _ ↦ ν) z := by
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ
      · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]
    simp only [add_sub_cancel_right, hind]
  rw [hshift_int]
  simp_rw [norm_sq_eshelbyGrad_sub_indicator hδ hν]
  rw [integral_fun_norm_addHaar volume f]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  simp only [hfin, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hval1 : ∫ r in Ioo 0 δ, r * f r = δ ^ 2 / 8 := by
    have hcongr : ∫ r in Ioo 0 δ, r * f r = ∫ r in Ioo 0 δ, r / 4 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      simp [f, hr.2, div_eq_mul_inv, mul_comm]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      intervalIntegral.integral_div, integral_id]
    ring
  have hval2 : ∫ r in Ici δ, r * f r = δ ^ 2 / 8 := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hcongr : ∫ r in Ioi δ, r * f r =
        (δ ^ 4 / 4 : ℝ) * ∫ r in Ioi δ, r ^ (-3 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := hδ.trans hr
      have hr_not : ¬ r < δ := not_lt.mpr hr.le
      simp only [f, hr_not, ↓reduceIte]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      field_simp [hr_pos.ne']
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hδ]
    have hpow : δ ^ (-3 + 1 : ℝ) = (δ ^ 2)⁻¹ := by
      rw [show (-3 + 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le,
        Real.rpow_natCast]
    rw [hpow]
    field_simp [hδ.ne']
    norm_num
  have hrad_total : ∫ r in Ioi (0 : ℝ), r * f r = δ ^ 2 / 4 := by
    have hdisj : Disjoint (Ioo 0 δ) (Ici δ) := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      exact (not_le_of_gt hr1.2) hr2
    rw [hIoi_split, setIntegral_union hdisj measurableSet_Ici hr_int1
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hr_int2), hval1, hval2]
    ring
  rw [hrad_total]
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal =
      δ ^ 2 * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    rw [Measure.addHaar_ball_of_pos volume 0 hδ, hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le 2)]
  rw [Measure.real, hvol]
  ring

end Papers.arxiv_2609_37584.ShearBand.FullSpace
