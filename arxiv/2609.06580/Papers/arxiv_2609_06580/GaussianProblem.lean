/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1),
   https://arxiv.org/abs/2609.06580v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_06580.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Example Problem and Isotropic Gaussian Oracle (`S4_Numerics.tex` and `SB_XPs.tex`)

Concrete 2-dimensional nonconvex stochastic simple bilevel optimization problem from Section 4
(`S4_Numerics.tex`) and Appendix B (`SB_XPs.tex`):

1. **Deterministic 2D nonconvex problem**:
   - upper-level objective `f(x) = √(1 + ‖x - c‖²)` with `c = (7.1, 1)` (`fEx`, `gradFEx`),
   - lower-level nonconvex objective `g(x₁, x₂) = 2 - cos(x₁) - exp(-x₂² / 2)` (`gEx`, `gradGEx`),
   - lower-level minimizers `argmin g = {(2π m, 0) : m ∈ ℤ}` (`mem_argminSet_gEx_iff`) and unique
     bilevel solution `x^* = (2π, 0)` (`isBilevelOptimal_fEx_gEx_xStarEx`,
     `eq_xStarEx_of_isBilevelOptimal`),
   - verification of `L_f = 1`, `L_g = 1`, and `G_f = 1` (`hasLipschitzGrad_fEx`,
     `hasLipschitzGrad_gEx`, `norm_grad_fEx_le`).
2. **Isotropic Gaussian gradient oracle**:
   - 2D Gaussian noise measure `μGaussEx = N(0, (1/4) I₂)` (`σ_f = σ_g = 0.5` per coordinate,
     giving squared-norm variance `σfSq = σgSq = 1 / 2`) with additive realizations
     `fStocEx ξ₀ x = fEx x + ⟪ξ₀, x⟫` and `gStocEx ζ₀ x = gEx x + ⟪ζ₀, x⟫`, verifying
     `IsBilevelProblem` (`isBilevelProblem_ex`) and `HasSmoothBoundedVariance`
     (`hasSmoothBoundedVariance_ex`).

## Main declarations

- `Papers.arxiv_2609_06580.ExSpace`, `Papers.arxiv_2609_06580.cEx`,
  `Papers.arxiv_2609_06580.x₀Ex`, `Papers.arxiv_2609_06580.xStarEx`.
- `Papers.arxiv_2609_06580.fEx`, `Papers.arxiv_2609_06580.gradFEx`,
  `Papers.arxiv_2609_06580.gEx`, `Papers.arxiv_2609_06580.gradGEx`.
- `Papers.arxiv_2609_06580.mem_argminSet_gEx_iff`,
  `Papers.arxiv_2609_06580.isBilevelOptimal_fEx_gEx_xStarEx`,
  `Papers.arxiv_2609_06580.eq_xStarEx_of_isBilevelOptimal`.
- `Papers.arxiv_2609_06580.hasLipschitzGrad_fEx`,
  `Papers.arxiv_2609_06580.hasLipschitzGrad_gEx`,
  `Papers.arxiv_2609_06580.norm_grad_fEx_le`.
- `Papers.arxiv_2609_06580.μGaussEx`, `Papers.arxiv_2609_06580.isProbabilityMeasure_μGaussEx`,
  `Papers.arxiv_2609_06580.fStocEx`, `Papers.arxiv_2609_06580.gStocEx`,
  `Papers.arxiv_2609_06580.isBilevelProblem_ex`,
  `Papers.arxiv_2609_06580.hasSmoothBoundedVariance_ex`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S4_Numerics.tex`: Section `Numerical Illustration` (`fEx`, `gEx`, `fStocEx`, `gStocEx`).
- `SB_XPs.tex`: Section `Experimental Setup` (`cEx`, `x₀Ex`, `xStarEx`, `mem_argminSet_gEx_iff`,
  `isBilevelOptimal_fEx_gEx_xStarEx`, `hasLipschitzGrad_fEx`, `hasLipschitzGrad_gEx`,
  `norm_grad_fEx_le`, `μGaussEx`, `isBilevelProblem_ex`, `hasSmoothBoundedVariance_ex`).

## Formalization Notes

None (in `SB_XPs.tex`, `\sigma_f = \sigma_g = 0.5` is the per-coordinate standard deviation of
`\mathcal{N}(0, \sigma^2 I_2)`, whose Euclidean squared-norm variance in `\mathbb{R}^2` equals
`2 \sigma^2 = 1 / 2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### 2D Euclidean space, objectives, and exact gradients -/

section DeterministicExample

/-- Two-dimensional real Euclidean space `\mathbb{R}^2` for the numerical example. -/
abbrev ExSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Target center `c = (7.1, 1)` of the upper-level objective. -/
def cEx : ExSpace :=
  WithLp.toLp 2 ![71 / 10, 1]

/-- Initial point `x_0 = (1.5, 1.5)` of the numerical experiment. -/
def x₀Ex : ExSpace :=
  WithLp.toLp 2 ![3 / 2, 3 / 2]

/-- Unique bilevel solution `x^* = (2π, 0)` of the numerical example. -/
def xStarEx : ExSpace :=
  WithLp.toLp 2 ![2 * Real.pi, 0]

/-- Upper-level objective `f(x) = \sqrt{1 + ‖x - c‖^2}`. -/
def fEx (x : ExSpace) : ℝ :=
  Real.sqrt (1 + ‖x - cEx‖ ^ 2)

/-- Definitional formula for `Papers.arxiv_2609_06580.fEx`. -/
theorem fEx_def (x : ExSpace) : fEx x = Real.sqrt (1 + ‖x - cEx‖ ^ 2) :=
  rfl

/-- Explicit gradient `(1 + ‖x - c‖^2)^{-1/2} (x - c)` of `fEx`. -/
def gradFEx (x : ExSpace) : ExSpace :=
  (Real.sqrt (1 + ‖x - cEx‖ ^ 2))⁻¹ • (x - cEx)

/-- Definitional formula for `Papers.arxiv_2609_06580.gradFEx`. -/
theorem gradFEx_def (x : ExSpace) :
    gradFEx x = (Real.sqrt (1 + ‖x - cEx‖ ^ 2))⁻¹ • (x - cEx) :=
  rfl

/-- Lower-level objective `g(x_1, x_2) = 2 - \cos(x_1) - \exp(-x_2^2 / 2)`. -/
def gEx (x : ExSpace) : ℝ :=
  2 - Real.cos (x 0) - Real.exp (-(x 1) ^ 2 / 2)

/-- Definitional formula for `Papers.arxiv_2609_06580.gEx`. -/
theorem gEx_def (x : ExSpace) :
    gEx x = 2 - Real.cos (x 0) - Real.exp (-(x 1) ^ 2 / 2) :=
  rfl

/-- Explicit gradient `(\sin(x_1), x_2 \exp(-x_2^2 / 2))` of `gEx`. -/
def gradGEx (x : ExSpace) : ExSpace :=
  WithLp.toLp 2 ![Real.sin (x 0), x 1 * Real.exp (-(x 1) ^ 2 / 2)]

/-- Definitional formula for `Papers.arxiv_2609_06580.gradGEx`. -/
theorem gradGEx_def (x : ExSpace) :
    gradGEx x = WithLp.toLp 2 ![Real.sin (x 0), x 1 * Real.exp (-(x 1) ^ 2 / 2)] :=
  rfl

private lemma inner_exSpace (u v : ExSpace) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_exSpace (u : ExSpace) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma hasFDerivAt_radicand_aux (u : ExSpace) :
    HasFDerivAt (fun z : ExSpace ↦ 1 + ‖z‖ ^ 2) (2 • innerSL ℝ u) u := by
  simpa only [zero_add] using ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_add (1 : ℝ)

private lemma hasFDerivAt_sqrtOneAddNormSq (u : ExSpace) :
    HasFDerivAt (fun z : ExSpace ↦ Real.sqrt (1 + ‖z‖ ^ 2))
      ((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • innerSL ℝ u) u := by
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖u‖ ^ 2))) (1 + ‖u‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt u (hasFDerivAt_radicand_aux u)
  refine hcomp.congr_fderiv ?_
  ext v
  have hs_ne : Real.sqrt (1 + ‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  field_simp [hs_ne]

/-- Fréchet differentiability of `fEx` with gradient `gradFEx x`. -/
theorem hasFDerivAt_fEx (x : ExSpace) :
    HasFDerivAt fEx (innerSL ℝ (gradFEx x)) x := by
  have hsub : HasFDerivAt (fun z : ExSpace ↦ z - cEx) (ContinuousLinearMap.id ℝ ExSpace) x := by
    convert (hasFDerivAt_id x).sub_const cEx
    rfl
  have hcomp := (hasFDerivAt_sqrtOneAddNormSq (x - cEx)).comp x hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp [gradFEx_def, innerSL_apply_apply]

private lemma hasGradientAt_of_innerSL {f : ExSpace → ℝ} {g x : ExSpace}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x := by
  refine hasGradientAt_iff_hasFDerivAt.2 (hf.congr_fderiv ?_)
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Exact formula `∇ fEx x = gradFEx x`. -/
theorem grad_fEx_eq (x : ExSpace) : ∇ fEx x = gradFEx x :=
  (hasGradientAt_of_innerSL (hasFDerivAt_fEx x)).gradient

/-- Differentiability of `fEx`. -/
theorem differentiable_fEx : Differentiable ℝ fEx :=
  fun x ↦ (hasFDerivAt_fEx x).differentiableAt

/-- Uniform gradient norm bound `‖∇ fEx x‖ ≤ 1` (`G_f = 1`). -/
theorem norm_grad_fEx_le (x : ExSpace) : ‖∇ fEx x‖ ≤ 1 := by
  rw [grad_fEx_eq, gradFEx_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have hpos : 0 < Real.sqrt (1 + ‖x - cEx‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : ‖x - cEx‖ ≤ Real.sqrt (1 + ‖x - cEx‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [inv_mul_eq_div, div_le_one hpos]
  exact hle

private lemma hasFDerivAt_unitVecUnitRad (u : ExSpace) :
    let s : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)
    let L : ExSpace →L[ℝ] ExSpace :=
      s⁻¹ • ContinuousLinearMap.id ℝ ExSpace - ((s ^ 3)⁻¹ • innerSL ℝ u).smulRight u
    HasFDerivAt (fun z : ExSpace ↦ (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) L u := by
  intro s L
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.2 hpos
  have hinv_s : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s := by
    simpa only [div_eq_mul_inv] using hasDerivAt_inv hs_pos.ne'
  have hinv_rad : HasFDerivAt (fun z : ExSpace ↦ (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹)
      (-(s ^ 3)⁻¹ • innerSL ℝ u) u := by
    have hcomp := hinv_s.comp_hasFDerivAt u (hasFDerivAt_sqrtOneAddNormSq u)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, s]
    field_simp [hs_pos.ne']
  have hprod := hinv_rad.smul (hasFDerivAt_id u)
  refine hprod.congr_fderiv ?_
  ext h
  simp [s, L]
  ring

private lemma opNorm_unitVecUnitRad_le (u : ExSpace) :
    let s : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)
    ‖s⁻¹ • ContinuousLinearMap.id ℝ ExSpace - ((s ^ 3)⁻¹ • innerSL ℝ u).smulRight u‖ ≤ 1 := by
  intro s
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.2 hpos
  have hs_sq : s ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt hpos.le
  have hs_ge1 : 1 ≤ s := by
    have hs1 : (1 : ℝ) ≤ s ^ 2 := by linarith [sq_nonneg ‖u‖]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul]
  have hsq :
      ‖(s⁻¹ • ContinuousLinearMap.id ℝ ExSpace -
          ((s ^ 3)⁻¹ • innerSL ℝ u).smulRight u) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, real_inner_comm u h]
    simp only [starRingEnd_apply, star_trivial]
    have hnorm_u_sq : ‖u‖ ^ 2 = s ^ 2 - 1 := by linarith
    have hcomb :
        (|s⁻¹| * ‖h‖) ^ 2 - 2 * (s⁻¹ * (((s ^ 3)⁻¹ * ⟪u, h⟫) * ⟪u, h⟫)) +
            (|(s ^ 3)⁻¹ * ⟪u, h⟫| * ‖u‖) ^ 2 =
          s⁻¹ ^ 2 * ‖h‖ ^ 2 - ((s ^ 2 + 1) * ⟪u, h⟫ ^ 2) / s ^ 6 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, hnorm_u_sq]
      field_simp [hs_pos.ne']
      ring
    rw [hcomb]
    have hterm1 : s⁻¹ ^ 2 * ‖h‖ ^ 2 ≤ 1 * ‖h‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
      nlinarith [inv_nonneg.2 hs_pos.le]
    have hterm2 : 0 ≤ ((s ^ 2 + 1) * ⟪u, h⟫ ^ 2) / s ^ 6 := by positivity
    linarith
  nlinarith [norm_nonneg ((s⁻¹ • ContinuousLinearMap.id ℝ ExSpace -
    ((s ^ 3)⁻¹ • innerSL ℝ u).smulRight u) h), norm_nonneg h]

/-- `fEx` has `1`-Lipschitz gradient (`L_f = 1`). -/
theorem hasLipschitzGrad_fEx : TauCeti.HasLipschitzGrad 1 fEx (∇ fEx) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [grad_fEx_eq]
    exact hasFDerivAt_fEx x
  · rw [grad_fEx_eq, grad_fEx_eq, gradFEx_def, gradFEx_def, one_mul]
    let φ : ExSpace → ExSpace := fun z ↦ (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := φ)
      (f' := fun u ↦ (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ ExSpace -
        (((Real.sqrt (1 + ‖u‖ ^ 2)) ^ 3)⁻¹ • innerSL ℝ u).smulRight u)
      (C := 1)
      (fun u _ ↦ (hasFDerivAt_unitVecUnitRad u).hasFDerivWithinAt)
      (fun u _ ↦ opNorm_unitVecUnitRad_le u)
      (Set.mem_univ (y - cEx)) (Set.mem_univ (x - cEx))
    simpa only [φ, one_mul, sub_sub_sub_cancel_right] using hmvt

/-- Fréchet differentiability of `gEx` with gradient `gradGEx x`. -/
theorem hasFDerivAt_gEx (x : ExSpace) :
    HasFDerivAt gEx (innerSL ℝ (gradGEx x)) x := by
  have hx0 : HasFDerivAt (fun z : ExSpace ↦ z 0)
      (EuclideanSpace.proj 0 : ExSpace →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : ExSpace →L[ℝ] ℝ).hasFDerivAt
  have hx1 : HasFDerivAt (fun z : ExSpace ↦ z 1)
      (EuclideanSpace.proj 1 : ExSpace →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1 : ExSpace →L[ℝ] ℝ).hasFDerivAt
  have hcos : HasFDerivAt (fun z : ExSpace ↦ Real.cos (z 0))
      ((-Real.sin (x 0)) • (EuclideanSpace.proj 0 : ExSpace →L[ℝ] ℝ)) x := by
    convert (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hx0
    rfl
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (-x 1 * Real.exp (-(x 1) ^ 2 / 2)) (x 1) := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x 1) (x 1) := by
      have hp := ((hasDerivAt_pow 2 (x 1)).neg).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    convert (Real.hasDerivAt_exp _).comp (x 1) hpoly using 1
    · rfl
    · ring
  have hexp : HasFDerivAt (fun z : ExSpace ↦ Real.exp (-(z 1) ^ 2 / 2))
      ((-x 1 * Real.exp (-(x 1) ^ 2 / 2)) • (EuclideanSpace.proj 1 : ExSpace →L[ℝ] ℝ)) x := by
    convert hexp1.comp_hasFDerivAt x hx1
    rfl
  have hsub := ((hasFDerivAt_const (2 : ℝ) x).sub hcos).sub hexp
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_sub, neg_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, innerSL_apply_apply]
  rw [inner_exSpace, gradGEx_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact formula `∇ gEx x = gradGEx x`. -/
theorem grad_gEx_eq (x : ExSpace) : ∇ gEx x = gradGEx x :=
  (hasGradientAt_of_innerSL (hasFDerivAt_gEx x)).gradient

/-- Differentiability of `gEx`. -/
theorem differentiable_gEx : Differentiable ℝ gEx :=
  fun x ↦ (hasFDerivAt_gEx x).differentiableAt

private lemma two_mul_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul1 : 2 * u ≤ Real.exp 1 * u := mul_le_mul_of_nonneg_right h2 hu
  have hmul2 : Real.exp 1 * u ≤ Real.exp 1 * Real.exp (u - 1) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  have hexp : Real.exp 1 * Real.exp (u - 1) = Real.exp u := by
    rw [← Real.exp_add]
    ring_nf
  linarith

private lemma abs_deriv_expNegHalfSq_le_one (t : ℝ) :
    |(1 - t ^ 2) * Real.exp (-t ^ 2 / 2)| ≤ 1 := by
  have hu : 0 ≤ t ^ 2 / 2 := by positivity
  have hexp_pos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hrew :
      (1 - t ^ 2) * Real.exp (-t ^ 2 / 2) =
        (1 - 2 * (t ^ 2 / 2)) / Real.exp (t ^ 2 / 2) := by
    rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, div_eq_mul_inv]
    ring
  rw [hrew, abs_div, abs_of_pos hexp_pos, div_le_one hexp_pos, abs_le]
  have hexp_ge1 : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp hu
  have h2u : 2 * (t ^ 2 / 2) ≤ Real.exp (t ^ 2 / 2) := two_mul_le_exp_of_nonneg hu
  constructor <;> linarith

private lemma abs_mul_expNegHalfSq_sub_le (x y : ℝ) :
    |x * Real.exp (-x ^ 2 / 2) - y * Real.exp (-y ^ 2 / 2)| ≤ |x - y| := by
  let ψ : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2 / 2)
  let ψ' : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      have hp := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hexp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (Real.exp (-t ^ 2 / 2) * (-t)) t :=
      (Real.hasDerivAt_exp _).comp t hpoly
    refine ((hasDerivAt_id t).mul hexp).congr_deriv ?_
    simp only [id_eq, one_mul, ψ']
    ring
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (f' := ψ')
    (C := 1) (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_expNegHalfSq_le_one t)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [ψ, Real.norm_eq_abs, one_mul] using hmvt

/-- `gEx` has `1`-Lipschitz gradient (`L_g = 1`). -/
theorem hasLipschitzGrad_gEx : TauCeti.HasLipschitzGrad 1 gEx (∇ gEx) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [grad_gEx_eq]
    exact hasFDerivAt_gEx x
  · rw [grad_gEx_eq, grad_gEx_eq, one_mul]
    have hsq : ‖gradGEx x - gradGEx y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sq_exSpace, norm_sq_exSpace]
      simp only [PiLp.sub_apply, gradGEx_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        have hsin := Real.abs_sin_sub_sin_le (x 0) (y 0)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have h1 :
          (x 1 * Real.exp (-(x 1) ^ 2 / 2) - y 1 * Real.exp (-(y 1) ^ 2 / 2)) ^ 2 ≤
            (x 1 - y 1) ^ 2 := by
        have hψ := abs_mul_expNegHalfSq_sub_le (x 1) (y 1)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hψ 2
      linarith
    nlinarith [norm_nonneg (gradGEx x - gradGEx y), norm_nonneg (x - y)]

/-- Nonnegativity `0 ≤ gEx x` for every `x ∈ ℝ^2`. -/
theorem gEx_nonneg (x : ExSpace) : 0 ≤ gEx x := by
  rw [gEx_def]
  have hcos : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
  have hexp : Real.exp (-(x 1) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num))
  linarith

/-- Evaluating `gEx` at `xStarEx = (2π, 0)` gives `0`. -/
@[simp]
theorem gEx_xStarEx : gEx xStarEx = 0 := by
  rw [gEx_def, xStarEx]
  simp
  norm_num

/-- Exact description of `argminSet gEx = {(2π m, 0) : m ∈ ℤ}`. -/
theorem mem_argminSet_gEx_iff (x : ExSpace) :
    x ∈ argminSet gEx ↔ (∃ m : ℤ, x 0 = 2 * Real.pi * m) ∧ x 1 = 0 := by
  constructor
  · intro hx
    have hle : gEx x ≤ gEx xStarEx := hx (Set.mem_univ xStarEx)
    rw [gEx_xStarEx] at hle
    have h0 : gEx x = 0 := le_antisymm hle (gEx_nonneg x)
    rw [gEx_def] at h0
    have hcos_le : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
    have hexp_le : Real.exp (-(x 1) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num))
    have hcos_eq : Real.cos (x 0) = 1 := by linarith
    have hexp_eq : Real.exp (-(x 1) ^ 2 / 2) = 1 := by linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (x 0)).1 hcos_eq
    have hx1_sq : -(x 1) ^ 2 / 2 = 0 := by simpa using hexp_eq
    have hx1 : x 1 = 0 := sq_eq_zero_iff.1 (by linarith)
    exact ⟨⟨m, by rw [← hm]; ring⟩, hx1⟩
  · rintro ⟨⟨m, hm⟩, hx1⟩ y _
    have hgx : gEx x = 0 := by
      rw [gEx_def, hm, hx1, show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi]
      norm_num
    rw [hgx]
    exact gEx_nonneg y

/-- `xStarEx = (2π, 0)` is a bilevel optimal point for `(fEx, gEx)`. -/
theorem isBilevelOptimal_fEx_gEx_xStarEx : IsBilevelOptimal fEx gEx xStarEx := by
  refine ⟨(mem_argminSet_gEx_iff xStarEx).2 ⟨⟨1, by simp [xStarEx]⟩, by simp [xStarEx]⟩, ?_⟩
  intro x hx
  obtain ⟨⟨m, hm⟩, hx1⟩ := (mem_argminSet_gEx_iff x).1 hx
  change fEx xStarEx ≤ fEx x
  rw [fEx_def, fEx_def]
  refine Real.sqrt_le_sqrt ?_
  rw [add_le_add_iff_left, norm_sq_exSpace, norm_sq_exSpace]
  simp only [PiLp.sub_apply, cEx, xStarEx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hm, hx1]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hstar_sq : (2 * Real.pi - 71 / 10) ^ 2 < 121 / 100 := by
    have habs : |2 * Real.pi - 71 / 10| < 11 / 10 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hsq : |2 * Real.pi - 71 / 10| ^ 2 < (11 / 10) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
    rw [sq_abs] at hsq
    linarith
  have hm_sq : (2 * Real.pi - 71 / 10) ^ 2 ≤ (2 * Real.pi * (m : ℝ) - 71 / 10) ^ 2 := by
    rcases lt_trichotomy m 1 with hm_lt | rfl | hm_gt
    · have hm_le0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
      have hm_nonpos : 2 * Real.pi * (m : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hm_le0
      have hbig : 71 / 10 ≤ -(2 * Real.pi * (m : ℝ) - 71 / 10) := by linarith
      nlinarith
    · simp
    · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm_gt
      have hmul : 4 * Real.pi ≤ 2 * Real.pi * (m : ℝ) := by nlinarith
      have hbig : 49 / 10 < 2 * Real.pi * (m : ℝ) - 71 / 10 := by linarith
      nlinarith
  linarith

/-- Uniqueness of `xStarEx = (2π, 0)` as the bilevel solution to `(fEx, gEx)`. -/
theorem eq_xStarEx_of_isBilevelOptimal {x : ExSpace} (hx : IsBilevelOptimal fEx gEx x) :
    x = xStarEx := by
  obtain ⟨⟨m, hm⟩, hx1⟩ := (mem_argminSet_gEx_iff x).1 hx.1
  have hle : fEx x ≤ fEx xStarEx := hx.2 isBilevelOptimal_fEx_gEx_xStarEx.1
  rw [fEx_def, fEx_def] at hle
  have hrad_le : 1 + ‖x - cEx‖ ^ 2 ≤ 1 + ‖xStarEx - cEx‖ ^ 2 := by
    rw [← Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ 1 + ‖xStarEx - cEx‖ ^ 2)]
    exact hle
  rw [add_le_add_iff_left, norm_sq_exSpace, norm_sq_exSpace] at hrad_le
  simp only [PiLp.sub_apply, cEx, xStarEx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrad_le
  rw [hm, hx1] at hrad_le
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hstar_sq : (2 * Real.pi - 71 / 10) ^ 2 < 121 / 100 := by
    have habs : |2 * Real.pi - 71 / 10| < 11 / 10 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hsq : |2 * Real.pi - 71 / 10| ^ 2 < (11 / 10) ^ 2 :=
      pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
    rw [sq_abs] at hsq
    linarith
  have hm_eq : m = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm_lt | hm_gt
    · have hm_le0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
      have hm_nonpos : 2 * Real.pi * (m : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hm_le0
      have hbig : 71 / 10 ≤ -(2 * Real.pi * (m : ℝ) - 71 / 10) := by linarith
      nlinarith
    · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm_gt
      have hmul : 4 * Real.pi ≤ 2 * Real.pi * (m : ℝ) := by nlinarith
      have hbig : 49 / 10 < 2 * Real.pi * (m : ℝ) - 71 / 10 := by linarith
      nlinarith
  subst hm_eq
  ext i
  fin_cases i
  · simpa [xStarEx] using hm
  · simpa [xStarEx] using hx1

end DeterministicExample

/-! ### Gaussian gradient oracle and standing assumptions -/

section GaussianOracle

/-- Standard 2D Gaussian noise measure `\mathcal{N}(0, (1/4) I_2)` (per-coordinate standard
deviation `\sigma = 0.5`). -/
def μGaussEx : Measure ExSpace :=
  (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)).map
    (WithLp.toLp 2)

private lemma μGaussEx_def :
    μGaussEx =
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)).map
        (WithLp.toLp 2) :=
  rfl

/-- `μGaussEx` is a probability measure on `ExSpace`. -/
instance instIsProbabilityMeasureMuGaussEx : IsProbabilityMeasure μGaussEx :=
  (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable).2 inferInstance

/-- `μGaussEx` is a probability measure on `ExSpace`. -/
theorem isProbabilityMeasure_μGaussEx : IsProbabilityMeasure μGaussEx :=
  instIsProbabilityMeasureMuGaussEx

/-- Stochastic upper-level realization `f_\xi(x) = f(x) + ⟪\xi, x⟫`. -/
def fStocEx (ξ₀ x : ExSpace) : ℝ :=
  fEx x + ⟪ξ₀, x⟫

/-- Definitional formula for `Papers.arxiv_2609_06580.fStocEx`. -/
theorem fStocEx_def (ξ₀ x : ExSpace) : fStocEx ξ₀ x = fEx x + ⟪ξ₀, x⟫ :=
  rfl

/-- Stochastic lower-level realization `g_\zeta(x) = g(x) + ⟪\zeta, x⟫`. -/
def gStocEx (ζ₀ x : ExSpace) : ℝ :=
  gEx x + ⟪ζ₀, x⟫

/-- Definitional formula for `Papers.arxiv_2609_06580.gStocEx`. -/
theorem gStocEx_def (ζ₀ x : ExSpace) : gStocEx ζ₀ x = gEx x + ⟪ζ₀, x⟫ :=
  rfl

private lemma hasFDerivAt_fStocEx (ξ₀ x : ExSpace) :
    HasFDerivAt (fStocEx ξ₀) (innerSL ℝ (gradFEx x + ξ₀)) x := by
  have hf := (hasFDerivAt_fEx x).add (innerSL ℝ ξ₀).hasFDerivAt
  refine hf.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]

private lemma hasFDerivAt_gStocEx (ζ₀ x : ExSpace) :
    HasFDerivAt (gStocEx ζ₀) (innerSL ℝ (gradGEx x + ζ₀)) x := by
  have hg := (hasFDerivAt_gEx x).add (innerSL ℝ ζ₀).hasFDerivAt
  refine hg.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]

/-- Exact formula `∇ (fStocEx ξ₀) x = gradFEx x + ξ₀`. -/
theorem grad_fStocEx_eq (ξ₀ x : ExSpace) : ∇ (fStocEx ξ₀) x = gradFEx x + ξ₀ :=
  (hasGradientAt_of_innerSL (hasFDerivAt_fStocEx ξ₀ x)).gradient

/-- Exact formula `∇ (gStocEx ζ₀) x = gradGEx x + ζ₀`. -/
theorem grad_gStocEx_eq (ζ₀ x : ExSpace) : ∇ (gStocEx ζ₀) x = gradGEx x + ζ₀ :=
  (hasGradientAt_of_innerSL (hasFDerivAt_gStocEx ζ₀ x)).gradient

/-- Continuity of `x ↦ ∇ (fStocEx ξ₀) x`. -/
theorem continuous_grad_fStocEx (ξ₀ : ExSpace) :
    Continuous (fun x ↦ ∇ (fStocEx ξ₀) x) := by
  have heq : (fun x ↦ ∇ (fStocEx ξ₀) x) = fun x ↦ ∇ fEx x + ξ₀ := by
    ext x
    rw [grad_fStocEx_eq, grad_fEx_eq]
  rw [heq]
  exact hasLipschitzGrad_fEx.continuous_grad.add continuous_const

/-- Strong measurability of `ξ₀ ↦ ∇ (fStocEx ξ₀) x`. -/
theorem stronglyMeasurable_grad_fStocEx (x : ExSpace) :
    StronglyMeasurable (fun ξ₀ ↦ ∇ (fStocEx ξ₀) x) := by
  have heq : (fun ξ₀ ↦ ∇ (fStocEx ξ₀) x) = fun ξ₀ ↦ gradFEx x + ξ₀ := by
    funext ξ₀
    exact grad_fStocEx_eq ξ₀ x
  rw [heq]
  exact (continuous_const.add continuous_id).stronglyMeasurable

/-- Continuity of `x ↦ ∇ (gStocEx ζ₀) x`. -/
theorem continuous_grad_gStocEx (ζ₀ : ExSpace) :
    Continuous (fun x ↦ ∇ (gStocEx ζ₀) x) := by
  have heq : (fun x ↦ ∇ (gStocEx ζ₀) x) = fun x ↦ ∇ gEx x + ζ₀ := by
    ext x
    rw [grad_gStocEx_eq, grad_gEx_eq]
  rw [heq]
  exact hasLipschitzGrad_gEx.continuous_grad.add continuous_const

/-- Strong measurability of `ζ₀ ↦ ∇ (gStocEx ζ₀) x`. -/
theorem stronglyMeasurable_grad_gStocEx (x : ExSpace) :
    StronglyMeasurable (fun ζ₀ ↦ ∇ (gStocEx ζ₀) x) := by
  have heq : (fun ζ₀ ↦ ∇ (gStocEx ζ₀) x) = fun ζ₀ ↦ gradGEx x + ζ₀ := by
    funext ζ₀
    exact grad_gStocEx_eq ζ₀ x
  rw [heq]
  exact (continuous_const.add continuous_id).stronglyMeasurable

private def e₀Ex : ExSpace := WithLp.toLp 2 ![1, 0]
private def e₁Ex : ExSpace := WithLp.toLp 2 ![0, 1]

private lemma toLp_fin2_decomp (y : Fin 2 → ℝ) :
    WithLp.toLp 2 y = y 0 • e₀Ex + y 1 • e₁Ex := by
  ext i
  fin_cases i <;> simp [e₀Ex, e₁Ex]

private lemma integrable_coord_μPi (i : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ y i)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) :=
  (measurePreserving_eval (fun _ : Fin 2 ↦
    ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) i).integrable_comp_of_integrable
    ((memLp_id_gaussianReal 2).integrable one_le_two)

private lemma integral_coord_μPi (i : Fin 2) :
    ∫ y : Fin 2 → ℝ, y i
        ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) = 0 := by
  have hmp :=
    measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) i
  have heq :
      ∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) =
        ∫ y : Fin 2 → ℝ, y i
          ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact MeasureTheory.integral_map (φ := fun y : Fin 2 → ℝ ↦ y i)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← heq, ProbabilityTheory.integral_id_gaussianReal]

private lemma integrable_coord_sq_μPi (i : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ (y i) ^ 2)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) := by
  have hmp :=
    measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) i
  have hint :
      Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) := by
    have h2 : Integrable (fun t : ℝ ↦ ‖t‖ ^ 2) (ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) :=
      (memLp_id_gaussianReal 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    exact h2.congr (Eventually.of_forall fun t ↦ by simp)
  exact hmp.integrable_comp_of_integrable hint

private lemma integral_coord_sq_μPi (i : Fin 2) :
    ∫ y : Fin 2 → ℝ, (y i) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) =
      1 / 4 := by
  have hmp :=
    measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) i
  have heq :
      ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) =
        ∫ y : Fin 2 → ℝ, (y i) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact MeasureTheory.integral_map (φ := fun y : Fin 2 → ℝ ↦ y i)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← heq]
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 / 4 : ℝ≥0))
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq] at hvar
  rw [ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hvar

private lemma integrable_id_μGaussEx : Integrable (fun ξ₀ : ExSpace ↦ ξ₀) μGaussEx := by
  change Integrable id μGaussEx
  rw [μGaussEx_def, integrable_map_measure continuous_id.aestronglyMeasurable
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable]
  have h0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 • e₀Ex)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) :=
    (integrable_coord_μPi 0).smul_const e₀Ex
  have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 • e₁Ex)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) :=
    (integrable_coord_μPi 1).smul_const e₁Ex
  exact (h0.add h1).congr (Eventually.of_forall fun y ↦ (toLp_fin2_decomp y).symm)

private lemma integral_id_μGaussEx : ∫ ξ₀ : ExSpace, ξ₀ ∂μGaussEx = 0 := by
  change ∫ ξ₀ : ExSpace, id ξ₀ ∂μGaussEx = 0
  rw [μGaussEx_def, integral_map (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable
    continuous_id.aestronglyMeasurable]
  have hrew : (fun y : Fin 2 → ℝ ↦ id (WithLp.toLp 2 y)) =
      fun y ↦ y 0 • e₀Ex + y 1 • e₁Ex := by
    funext y
    exact toLp_fin2_decomp y
  rw [hrew, integral_add ((integrable_coord_μPi 0).smul_const e₀Ex)
      ((integrable_coord_μPi 1).smul_const e₁Ex),
    integral_smul_const, integral_smul_const, integral_coord_μPi 0, integral_coord_μPi 1,
    zero_smul, zero_smul, add_zero]

private lemma integrable_inner_μGaussEx (x : ExSpace) :
    Integrable (fun ξ₀ : ExSpace ↦ ⟪ξ₀, x⟫) μGaussEx :=
  ((innerSL ℝ).flip x).integrable_comp integrable_id_μGaussEx

private lemma integral_inner_μGaussEx (x : ExSpace) :
    ∫ ξ₀ : ExSpace, ⟪ξ₀, x⟫ ∂μGaussEx = 0 := by
  have heq := ((innerSL ℝ).flip x).integral_comp_comm integrable_id_μGaussEx
  have hrew :
      (fun ξ₀ : ExSpace ↦ ((innerSL ℝ : ExSpace →L[ℝ] ExSpace →L[ℝ] ℝ).flip x) ξ₀) =
        fun ξ₀ ↦ ⟪ξ₀, x⟫ := by
    ext ξ₀
    rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_comm]
  rw [hrew, integral_id_μGaussEx, map_zero] at heq
  exact heq

private lemma integrable_norm_sq_μGaussEx :
    Integrable (fun ξ₀ : ExSpace ↦ ‖ξ₀‖ ^ 2) μGaussEx := by
  rw [μGaussEx_def, integrable_map_measure (g := fun ξ₀ : ExSpace ↦ ‖ξ₀‖ ^ 2)
    (continuous_norm.pow 2).aestronglyMeasurable
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable]
  have hrew : (fun y : Fin 2 → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) =
      fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y
    rw [norm_sq_exSpace, PiLp.toLp_apply, PiLp.toLp_apply]
  exact ((integrable_coord_sq_μPi 0).add (integrable_coord_sq_μPi 1)).congr
    (Eventually.of_forall fun y ↦ (congrFun hrew y).symm)

private lemma integral_norm_sq_μGaussEx :
    ∫ ξ₀ : ExSpace, ‖ξ₀‖ ^ 2 ∂μGaussEx = 1 / 2 := by
  rw [μGaussEx_def, integral_map (f := fun ξ₀ : ExSpace ↦ ‖ξ₀‖ ^ 2)
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable]
  have hrew : (fun y : Fin 2 → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) =
      fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y
    rw [norm_sq_exSpace, PiLp.toLp_apply, PiLp.toLp_apply]
  change ∫ y : Fin 2 → ℝ, ‖WithLp.toLp 2 y‖ ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (1 / 4 : ℝ≥0)) = 1 / 2
  rw [hrew, integral_add (integrable_coord_sq_μPi 0) (integrable_coord_sq_μPi 1),
    integral_coord_sq_μPi 0, integral_coord_sq_μPi 1]
  norm_num

/-- `isBilevelProblem` holds for the 2D Gaussian example `(μGaussEx, μGaussEx, fEx, gEx,
fStocEx, gStocEx)`. -/
theorem isBilevelProblem_ex :
    IsBilevelProblem μGaussEx μGaussEx fEx gEx fStocEx gStocEx := by
  have := isProbabilityMeasure_μGaussEx
  refine ⟨fun ξ₀ x ↦ (hasFDerivAt_fStocEx ξ₀ x).differentiableAt,
    fun ζ₀ x ↦ (hasFDerivAt_gStocEx ζ₀ x).differentiableAt,
    fun x ↦ ?_, fun x ↦ ?_, differentiable_fEx, differentiable_gEx,
    fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have hint : Integrable (fun ξ₀ ↦ fStocEx ξ₀ x) μGaussEx :=
      (integrable_const (fEx x)).add (integrable_inner_μGaussEx x)
    refine ⟨hint, ?_⟩
    rw [show (fun ξ₀ ↦ fStocEx ξ₀ x) = fun ξ₀ ↦ fEx x + ⟪ξ₀, x⟫ from rfl,
      integral_add (integrable_const (fEx x)) (integrable_inner_μGaussEx x),
      integral_const, probReal_univ, one_smul, integral_inner_μGaussEx x, add_zero]
  · have hint : Integrable (fun ζ₀ ↦ gStocEx ζ₀ x) μGaussEx :=
      (integrable_const (gEx x)).add (integrable_inner_μGaussEx x)
    refine ⟨hint, ?_⟩
    rw [show (fun ζ₀ ↦ gStocEx ζ₀ x) = fun ζ₀ ↦ gEx x + ⟪ζ₀, x⟫ from rfl,
      integral_add (integrable_const (gEx x)) (integrable_inner_μGaussEx x),
      integral_const, probReal_univ, one_smul, integral_inner_μGaussEx x, add_zero]
  · have hrew : (fun ξ₀ ↦ ∇ (fStocEx ξ₀) x) = fun ξ₀ ↦ gradFEx x + ξ₀ := by
      funext ξ₀
      exact grad_fStocEx_eq ξ₀ x
    have hint : Integrable (fun ξ₀ ↦ ∇ (fStocEx ξ₀) x) μGaussEx := by
      rw [hrew]
      exact (integrable_const (gradFEx x)).add integrable_id_μGaussEx
    refine ⟨hint, ?_⟩
    rw [hrew, integral_add (integrable_const (gradFEx x)) integrable_id_μGaussEx,
      integral_const, probReal_univ, one_smul, integral_id_μGaussEx, add_zero, grad_fEx_eq]
  · have hrew : (fun ζ₀ ↦ ∇ (gStocEx ζ₀) x) = fun ζ₀ ↦ gradGEx x + ζ₀ := by
      funext ζ₀
      exact grad_gStocEx_eq ζ₀ x
    have hint : Integrable (fun ζ₀ ↦ ∇ (gStocEx ζ₀) x) μGaussEx := by
      rw [hrew]
      exact (integrable_const (gradGEx x)).add integrable_id_μGaussEx
    refine ⟨hint, ?_⟩
    rw [hrew, integral_add (integrable_const (gradGEx x)) integrable_id_μGaussEx,
      integral_const, probReal_univ, one_smul, integral_id_μGaussEx, add_zero, grad_gEx_eq]
  · exact ⟨xStarEx, isBilevelOptimal_fEx_gEx_xStarEx.1⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [fEx_def]
    exact Real.sqrt_nonneg _

/-- `HasSmoothBoundedVariance` holds for the 2D Gaussian example with `L_f = 1`, `L_g = 1`,
`G_f = 1`, `σ_f² = 1 / 2`, and `σ_g² = 1 / 2` (since each coordinate has variance `1 / 4`). -/
theorem hasSmoothBoundedVariance_ex :
    HasSmoothBoundedVariance μGaussEx μGaussEx fEx gEx fStocEx gStocEx
      1 1 1 (1 / 2) (1 / 2) := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    hasLipschitzGrad_fEx, hasLipschitzGrad_gEx, norm_grad_fEx_le, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hrew : (fun ξ₀ ↦ ‖∇ (fStocEx ξ₀) x - ∇ fEx x‖ ^ 2) = fun ξ₀ ↦ ‖ξ₀‖ ^ 2 := by
      ext ξ₀
      rw [grad_fStocEx_eq, grad_fEx_eq, add_sub_cancel_left]
    rw [hrew]
    exact ⟨integrable_norm_sq_μGaussEx, integral_norm_sq_μGaussEx.le⟩
  · have hrew : (fun ζ₀ ↦ ‖∇ (gStocEx ζ₀) x - ∇ gEx x‖ ^ 2) = fun ζ₀ ↦ ‖ζ₀‖ ^ 2 := by
      ext ζ₀
      rw [grad_gStocEx_eq, grad_gEx_eq, add_sub_cancel_left]
    rw [hrew]
    exact ⟨integrable_norm_sq_μGaussEx, integral_norm_sq_μGaussEx.le⟩

end GaussianOracle

end Papers.arxiv_2609_06580

end
