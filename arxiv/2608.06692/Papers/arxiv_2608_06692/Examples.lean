module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "Stationarity
   Floors and Vanishing Perturbations in Sharpness-Aware Minimization", arXiv:2608.06692,
   https://arxiv.org/abs/2608.06692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06692.Basic
public import Papers.arxiv_2608_06692.ConstantAlpha
public import Papers.arxiv_2608_06692.QuadraticExample
public import Papers.arxiv_2608_06692.ClippedSam
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Numerical Examples and Joint Non-Vacuity Instantiations (Section 5)

Section 5 numerical illustrations and joint intended-domain non-vacuity witnesses from Samir Adly
and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization*
(`arXiv:2608.06692`, 2026-08-07), formalized under standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2608_06692`:

* Section 5.1 (1D quadratic numerical parameters `L = 1`, `ρ = 1 / 10`, `θ = 4 / 5`):
  `samFloor_section5_alpha_one`, `samFloor_section5_alpha_half`,
  `samFloor_section5_alpha_three_quarters`, `quadratic_section5_limits`,
  `quadratic_section5_clipped_alpha_one`, `quadratic_section5_localRobustIncrease_eq_max`,
  `quadratic_section5_joint_instantiation`.
* Section 5.2 (Rosenbrock function on `EuclideanSpace ℝ (Fin 2)`):
  `rosenbrock`, `rosenbrock_def`, `rosenbrock_apply`, `rosenbrock_nonneg`,
  `rosenbrock_eq_zero_iff`, `rosenbrock_min_point`, `hasGradientAt_rosenbrock`,
  `gradient_rosenbrock`, `not_exists_hasLipschitzGrad_rosenbrock`.
* Section 5.3 (Five-dimensional smooth nonconvex problem on `EuclideanSpace ℝ (Fin 5)`):
  `fiveDimObj`, `fiveDimObj_def`, `fiveDimObj_apply`, `fiveDimGrad`, `fiveDimGrad_def`,
  `fiveDimGrad_apply`, `hasGradientAt_fiveDimObj`, `gradient_fiveDimObj`,
  `hasLipschitzGrad_fiveDimObj`, `fiveDimObj_ge_neg_fifteen`, `bddBelow_range_fiveDimObj`,
  `neg_fifteen_le_sInf_range_fiveDimObj`, `gradient_fiveDimObj_init_ne_zero`,
  `fiveDimObj_joint_instantiation`, `fiveDimObj_nonvacuity_witness`.

## Source correspondence

From `Adly_Le_2026.tex` (`arXiv:2608.06692`, 2026-08-07),
Section :

*  and Section 5.1 (Quadratic floor): `samFloor_section5_alpha_one`,
  `samFloor_section5_alpha_half`, `samFloor_section5_alpha_three_quarters`,
  `quadratic_section5_limits`, `quadratic_section5_clipped_alpha_one`,
  `quadratic_section5_localRobustIncrease_eq_max`, `quadratic_section5_joint_instantiation`.
* Section 5.2, : `rosenbrock`, `rosenbrock_min_point`,
  `hasGradientAt_rosenbrock`, `gradient_rosenbrock`, `not_exists_hasLipschitzGrad_rosenbrock`.
* Section 5.3, : `fiveDimObj`, `fiveDimGrad`,
  `hasGradientAt_fiveDimObj`, `gradient_fiveDimObj`, `hasLipschitzGrad_fiveDimObj`,
  `fiveDimObj_ge_neg_fifteen`, `bddBelow_range_fiveDimObj`, `fiveDimObj_joint_instantiation`,
  `fiveDimObj_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_06692

/-! ### Section 5.1: Quadratic floor numerical parameters and joint instantiation -/

section QuadraticSection5

/-- Exact stationarity floor `samFloor 1 (1 / 10) 1 = 1 / 10` for `α = 1` in Section 5.1. -/
theorem samFloor_section5_alpha_one : samFloor 1 (1 / 10) 1 = 1 / 10 := by
  simp

/-- Exact stationarity floor `samFloor 1 (1 / 10) (1 / 2) = 1 / 100` for `α = 1 / 2` in
Section 5.1. -/
theorem samFloor_section5_alpha_half : samFloor 1 (1 / 10) (1 / 2) = 1 / 100 := by
  rw [samFloor_def, one_mul, one_div_one_div, Real.rpow_two]
  norm_num

/-- Exact stationarity floor `samFloor 1 (1 / 10) (3 / 4) = (1 / 10) ^ (4 / 3)` for `α = 3 / 4`
in Section 5.1. -/
theorem samFloor_section5_alpha_three_quarters :
    samFloor 1 (1 / 10) (3 / 4) = (1 / 10 : ℝ) ^ (4 / 3 : ℝ) := by
  rw [samFloor_def, one_mul]
  norm_num

/-- Asymptotic gradient-norm limits for Section 5.1 on `quadObj 1` (`h = 1`, `ρ = 1 / 10`,
`x₀ = 2`) at `α = 1`, `3 / 4`, and `1 / 2`. -/
theorem quadratic_section5_limits :
    Tendsto
        (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) 1 2 k)‖)
        atTop (𝓝 (1 / 10)) ∧
      Tendsto
        (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) (3 / 4) 2 k)‖)
        atTop (𝓝 ((1 / 10 : ℝ) ^ (4 / 3 : ℝ))) ∧
      Tendsto
        (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) (1 / 2) 2 k)‖)
        atTop (𝓝 (1 / 100)) := by
  have h1 : Tendsto
      (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) (1 / 1) (1 / 10) 1 2 k)‖)
      atTop (𝓝 (((1 : ℝ) * (1 / 10)) ^ (1 / (1 : ℝ)))) :=
    quadratic_samAlpha_limit zero_lt_one (by norm_num) zero_lt_one le_rfl (by norm_num)
  have h34 : Tendsto
      (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) (1 / 1) (1 / 10) (3 / 4) 2 k)‖)
      atTop (𝓝 (((1 : ℝ) * (1 / 10)) ^ (1 / (3 / 4 : ℝ)))) :=
    quadratic_samAlpha_limit zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Tendsto
      (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) (1 / 1) (1 / 10) (1 / 2) 2 k)‖)
      atTop (𝓝 (((1 : ℝ) * (1 / 10)) ^ (1 / (1 / 2 : ℝ)))) :=
    quadratic_samAlpha_limit zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← samFloor_def, samFloor_section5_alpha_one, one_div_one] at h1
  rw [← samFloor_def, samFloor_section5_alpha_three_quarters, one_div_one] at h34
  rw [← samFloor_def, samFloor_section5_alpha_half, one_div_one] at h12
  exact ⟨h1, h34, h12⟩

/-- Clipped $\mathrm{SAM}_1$ behavior on `quadObj 1` with Section 5.1 parameters (`h = 1`,
`ρ = 1 / 10`, `θ = 4 / 5`, `x₀ = 2`): clipping activates at `k = 1`, after which the gradient norm
decays geometrically as `(4 / 5) ^ d * (1 / 10)` and converges to `0`. -/
theorem quadratic_section5_clipped_alpha_one :
    (∀ d : ℕ,
      ‖gradient (quadObj 1) (clippedSamIter (quadObj 1) 1 1 (1 / 10) 1 (4 / 5) 2 (1 + d))‖ =
        (4 / 5) ^ d * (1 / 10)) ∧
      Tendsto
        (fun m ↦ ‖gradient (quadObj 1) (clippedSamIter (quadObj 1) 1 1 (1 / 10) 1 (4 / 5) 2 m)‖)
        atTop (𝓝 0) := by
  have hunclip : (1 / 10 : ℝ) ≤ (4 / 5 : ℝ) / 1 * ‖gradient (quadObj 1) 2‖ ^ (1 : ℝ) := by
    rw [norm_gradient_quadObj]
    norm_num
  have hx1 : clippedSamIter (quadObj 1) 1 (1 / 1) (1 / 10) 1 (4 / 5) 2 1 = -(1 / 10) := by
    rw [clippedSamIter_succ, clippedSamIter_zero, clippedSamStep_eq_samAlphaStep_of_le _ hunclip,
      samAlphaStep_quadObj_of_ne zero_lt_one (by norm_num),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hclip : (4 / 5 : ℝ) / 1 *
      ‖gradient (quadObj 1) (clippedSamIter (quadObj 1) 1 (1 / 1) (1 / 10) 1 (4 / 5) 2 1)‖ ^
        (1 : ℝ) ≤ 1 / 10 := by
    rw [hx1, norm_gradient_quadObj]
    norm_num
  have hpow : ∀ d : ℕ,
      ‖gradient (quadObj 1)
          (clippedSamIter (quadObj 1) 1 (1 / 1) (1 / 10) 1 (4 / 5) 2 (1 + d))‖ =
        (4 / 5) ^ d * (1 / 10) := by
    intro d
    rw [quadratic_clipped_eq_pow_of_active zero_lt_one (by norm_num) (by norm_num) zero_le_one
      hclip d, hx1, norm_gradient_quadObj]
    norm_num
  have htend := quadratic_clipped_tendsto_zero_of_active zero_lt_one (by norm_num)
    (by norm_num : (4 / 5 : ℝ) < 1) zero_le_one hclip
  rw [one_div_one] at hpow htend
  exact ⟨hpow, htend⟩

/-- Attainment of `localRobustIncrease` on `quadObj 1` over `Metric.closedBall (0 : ℝ) r` for
every `0 ≤ r` and `x : ℝ` (via `ProperSpace ℝ`). -/
theorem quadratic_section5_localRobustIncrease_eq_max {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ∃ u ∈ Metric.closedBall (0 : ℝ) r,
      IsMaxOn (fun v ↦ quadObj 1 (x + v) - quadObj 1 x) (Metric.closedBall (0 : ℝ) r) u ∧
        localRobustIncrease (quadObj 1) r x = quadObj 1 (x + u) - quadObj 1 x :=
  localRobustIncrease_eq_max (hasLipschitzGrad_quadObj zero_le_one) hr x

/-- Joint instantiation of `localRobustIncrease_eq_max`, `epsilon_complexity`,
`best_gradient_bound`, `usam_convergence`, `clippedSam_convergence`, and
`clippedSam_robust_sharpness` on `quadObj 1` with Section 5.1 parameters `L = 1`, `h = 1`,
`ρ = 1 / 10`, `α = 1 / 2`, `θ = 4 / 5`, `x₀ = 2`. -/
theorem quadratic_section5_joint_instantiation :
    (∃ u ∈ Metric.closedBall (0 : ℝ) (1 / 10),
      IsMaxOn (fun v ↦ quadObj 1 (2 + v) - quadObj 1 2) (Metric.closedBall (0 : ℝ) (1 / 10)) u ∧
        localRobustIncrease (quadObj 1) (1 / 10) 2 = quadObj 1 (2 + u) - quadObj 1 2) ∧
    (∃ k < (106 : ℕ),
      ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) (1 / 2) 2 k)‖ ≤ 1 / 5) ∧
    (∀ T : ℕ, 0 < T →
      minGradNorm (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) (1 / 2) 2) T ≤
        ((1 : ℝ) ^ 2 * (1 / 10) ^ 2 +
          2 * (quadObj 1 2 - sInf (Set.range (quadObj 1))) /
            (1 * samBestGradConst 1 (1 / 10) (1 / 2) * (T : ℝ))) ^ (1 / (2 * (1 / 2 : ℝ)))) ∧
    ((∀ T : ℕ, 0 < T →
      minGradNorm (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) 0 2) T ≤
        Real.sqrt (2 * (quadObj 1 2 - sInf (Set.range (quadObj 1))) /
          (1 * (1 - 1 ^ 2 * (1 / 10) ^ 2) * (T : ℝ)))) ∧
      Tendsto (fun k ↦ ‖gradient (quadObj 1) (samAlphaIter (quadObj 1) 1 (1 / 10) 0 2 k)‖)
        atTop (𝓝 0)) ∧
    ((∀ k, quadObj 1 (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 (k + 1)) ≤
      quadObj 1 (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k) -
        1 / 2 * (1 - (4 / 5) ^ 2) *
          ‖gradient (quadObj 1)
            (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)‖ ^ 2) ∧
      (∀ T, 0 < T → minGradNorm (quadObj 1)
        (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2) T ≤
          Real.sqrt (2 * (quadObj 1 2 - sInf (Set.range (quadObj 1))) /
            (1 * (1 - (4 / 5) ^ 2) * (T : ℝ)))) ∧
      (Summable (fun k ↦ ‖gradient (quadObj 1)
        (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)‖ ^ 2) ∧
        ∑' k, ‖gradient (quadObj 1)
          (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)‖ ^ 2 ≤
          2 * (quadObj 1 2 - sInf (Set.range (quadObj 1))) / (1 * (1 - (4 / 5) ^ 2))) ∧
      Tendsto (fun k ↦ ‖gradient (quadObj 1)
        (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)‖) atTop (𝓝 0)) ∧
    ((∀ k, localRobustIncrease (quadObj 1)
        ‖clippedSamPerturb (quadObj 1) 1 (1 / 10) (1 / 2) (4 / 5)
            (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k) -
          clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k‖
        (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k) ≤
        ((4 / 5 : ℝ) + (4 / 5) ^ 2 / 2) / 1 *
          ‖gradient (quadObj 1)
            (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)‖ ^ 2) ∧
      Tendsto (fun k ↦ localRobustIncrease (quadObj 1)
        ‖clippedSamPerturb (quadObj 1) 1 (1 / 10) (1 / 2) (4 / 5)
            (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k) -
          clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k‖
        (clippedSamIter (quadObj 1) 1 1 (1 / 10) (1 / 2) (4 / 5) 2 k)) atTop (𝓝 0)) := by
  have hsmooth : HasLipschitzGrad 1 (quadObj 1) (gradient (quadObj 1)) :=
    hasLipschitzGrad_quadObj zero_le_one
  have hbdd : BddBelow (Set.range (quadObj 1)) := bddBelow_range_quadObj zero_le_one
  have hsInf : sInf (Set.range (quadObj 1)) = 0 := sInf_range_quadObj zero_le_one
  have hε : samFloor 1 (1 / 10) (1 / 2) < 1 / 5 := by
    rw [samFloor_section5_alpha_half]
    norm_num
  have hT : 2 * (quadObj 1 2 - sInf (Set.range (quadObj 1))) /
      (1 * (1 / 5 : ℝ) ^ (2 * (1 - (1 / 2 : ℝ))) *
        ((1 / 5 : ℝ) ^ (2 * (1 / 2 : ℝ)) - 1 ^ 2 * (1 / 10) ^ 2)) < ((106 : ℕ) : ℝ) := by
    rw [hsInf, quadObj_apply]
    norm_num
  have hhL : (1 : ℝ) ≤ 1 / 1 := by norm_num
  refine ⟨quadratic_section5_localRobustIncrease_eq_max (by norm_num) 2,
    epsilon_complexity zero_lt_one hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hhL hε hT,
    fun T hT0 ↦ best_gradient_bound zero_lt_one hsmooth hbdd (by norm_num) (by norm_num)
      (by norm_num) zero_lt_one hhL 2 hT0,
    usam_convergence zero_lt_one hsmooth hbdd (by norm_num) (by norm_num) zero_lt_one hhL 2,
    clippedSam_convergence zero_lt_one hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hhL 2,
    clippedSam_robust_sharpness zero_lt_one hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hhL 2⟩

end QuadraticSection5

/-! ### Section 5.2: Rosenbrock function -/

section Rosenbrock

/-- Two-dimensional Rosenbrock test objective from Section 5.2:
$f(x_1, x_2) = 100 (x_2 - x_1^2)^2 + (1 - x_1)^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2

/-- Definitional formula for `rosenbrock`. -/
theorem rosenbrock_def :
    rosenbrock = fun x : EuclideanSpace ℝ (Fin 2) ↦
      100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2 := by rfl

/-- Pointwise evaluation of `rosenbrock`. -/
@[simp, grind =]
theorem rosenbrock_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2 := by rfl

/-- The Rosenbrock function is everywhere nonnegative. -/
theorem rosenbrock_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_apply]
  positivity

/-- Zero-level characterization for the Rosenbrock function. -/
theorem rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 0 ↔ x 0 = 1 ∧ x 1 = 1 := by
  rw [rosenbrock_apply]
  constructor
  · intro h
    have h1 : 100 * (x 1 - (x 0) ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x 0)]
    have h2 : (1 - x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - (x 0) ^ 2)]
    have hx0 : x 0 = 1 := by linarith [sq_eq_zero_iff.1 h2]
    have h1' : (x 1 - (x 0) ^ 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 1 := by
      have := sq_eq_zero_iff.1 h1'
      rw [hx0] at this
      linarith
    exact ⟨hx0, hx1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    norm_num

/-- Global minimum of `rosenbrock` at `x₁ = (1, 1)` with value `0`. -/
theorem rosenbrock_min_point :
    rosenbrock ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) = 0 ∧
      IsMinOn rosenbrock Set.univ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) := by
  have h0 : rosenbrock ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) = 0 := by
    rw [rosenbrock_apply]
    norm_num
  refine ⟨h0, fun y _ ↦ ?_⟩
  rw [h0]
  exact rosenbrock_nonneg y

/-- Explicit Fréchet gradient witness `HasGradientAt` for `rosenbrock` at every
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt rosenbrock
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-400 * x 0 * (x 1 - (x 0) ^ 2) - 2 * (1 - x 0), 200 * (x 1 - (x 0) ^ 2)]) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := by
    dsimp only [p0]
    rw [← EuclideanSpace.coe_proj (ι := Fin 2) (𝕜 := ℝ) (i := 0)]
    exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := by
    dsimp only [p1]
    rw [← EuclideanSpace.coe_proj (ι := Fin 2) (𝕜 := ℝ) (i := 1)]
    exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).hasFDerivAt
  have hp0_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      (((2 : ℕ) * x 0 ^ (2 - 1)) • p0) x := by
    simpa only [Function.comp_def] using (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x hp0
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - (y 0) ^ 2)
      (p1 - ((2 : ℕ) * x 0 ^ (2 - 1)) • p0) x :=
    hp1.sub hp0_sq
  have hu_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - (y 0) ^ 2) ^ 2)
      (((2 : ℕ) * (x 1 - (x 0) ^ 2) ^ (2 - 1)) •
        (p1 - ((2 : ℕ) * x 0 ^ (2 - 1)) • p0)) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_pow 2 (x 1 - (x 0) ^ 2)).comp_hasFDerivAt x hu
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 100 * (y 1 - (y 0) ^ 2) ^ 2)
      ((100 : ℝ) • (((2 : ℕ) * (x 1 - (x 0) ^ 2) ^ (2 - 1)) •
        (p1 - ((2 : ℕ) * x 0 ^ (2 - 1)) • p0))) x :=
    hu_sq.const_mul 100
  have hv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 0) (-p0) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub hp0 |>.congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - y 0) ^ 2)
      (((2 : ℕ) * (1 - x 0) ^ (2 - 1)) • (-p0)) x := by
    simpa only [Function.comp_def] using (hasDerivAt_pow 2 (1 - x 0)).comp_hasFDerivAt x hv
  have hf := h1.add h2
  change HasFDerivAt rosenbrock _ x at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp only [p0, p1, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, add_apply, smul_apply, sub_apply, neg_apply,
    EuclideanSpace.coe_proj, PiLp.coe_symm_continuousLinearEquiv,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

/-- Explicit formula for `gradient rosenbrock x`. -/
theorem gradient_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-400 * x 0 * (x 1 - (x 0) ^ 2) - 2 * (1 - x 0), 200 * (x 1 - (x 0) ^ 2)] :=
  (hasGradientAt_rosenbrock x).gradient

/-- The Rosenbrock function does not have a globally Lipschitz continuous gradient on
`EuclideanSpace ℝ (Fin 2)`, confirming that Section 5.2 lies outside Assumption 1. -/
theorem not_exists_hasLipschitzGrad_rosenbrock :
    ¬ ∃ L : ℝ, HasLipschitzGrad L rosenbrock (gradient rosenbrock) := by
  rintro ⟨L, hL⟩
  let x : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![L + 1, (L + 1) ^ 2]
  let y : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![L + 1, (L + 1) ^ 2 + 1]
  have hxy_norm : ‖y - x‖ = 1 := by
    have hsq : ‖y - x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      dsimp only [x, y]
      simp [PiLp.sub_apply]
    nlinarith [norm_nonneg (y - x)]
  have hlip := hL.lipschitz y x
  rw [hxy_norm, mul_one] at hlip
  have hg0 : |(gradient rosenbrock y - gradient rosenbrock x) 0| = 400 * (L + 1) := by
    rw [PiLp.sub_apply, gradient_rosenbrock, gradient_rosenbrock]
    dsimp only [x, y]
    simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hdiff :
        (-400 * (L + 1) * ((L + 1) ^ 2 + 1 - (L + 1) ^ 2) - 2 * (1 - (L + 1))) -
          (-400 * (L + 1) * ((L + 1) ^ 2 - (L + 1) ^ 2) - 2 * (1 - (L + 1))) =
          -(400 * (L + 1)) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith [hL.nonneg])]
  have hcoord : |(gradient rosenbrock y - gradient rosenbrock x) 0| ≤
      ‖gradient rosenbrock y - gradient rosenbrock x‖ := by
    have hsq : ((gradient rosenbrock y - gradient rosenbrock x) 0) ^ 2 ≤
        ‖gradient rosenbrock y - gradient rosenbrock x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg ((gradient rosenbrock y - gradient rosenbrock x) 1)]
    nlinarith [abs_nonneg ((gradient rosenbrock y - gradient rosenbrock x) 0),
      norm_nonneg (gradient rosenbrock y - gradient rosenbrock x),
      sq_abs ((gradient rosenbrock y - gradient rosenbrock x) 0)]
  linarith [hL.nonneg]

end Rosenbrock

/-! ### Section 5.3: Five-dimensional smooth nonconvex problem -/

section FiveDimensional

/-- Five-dimensional smooth nonconvex test objective from Section 5.3: $f(x) = \sum_{i=1}^5
x_i^2 + 3 \sum_{i=1}^5 \sin(x_i + x_{i+1})$
with periodic indices on `Fin 5`. -/
def fiveDimObj (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ i : Fin 5, (x i) ^ 2 + 3 * ∑ i : Fin 5, Real.sin (x i + x (i + 1))

/-- Definitional formula for `fiveDimObj`. -/
theorem fiveDimObj_def :
    fiveDimObj = fun x : EuclideanSpace ℝ (Fin 5) ↦
      ∑ i : Fin 5, (x i) ^ 2 + 3 * ∑ i : Fin 5, Real.sin (x i + x (i + 1)) := by rfl

/-- Pointwise evaluation of `fiveDimObj`. -/
@[simp, grind =]
theorem fiveDimObj_apply (x : EuclideanSpace ℝ (Fin 5)) :
    fiveDimObj x = ∑ i : Fin 5, (x i) ^ 2 + 3 * ∑ i : Fin 5, Real.sin (x i + x (i + 1)) := by rfl

/-- Explicit gradient field of `fiveDimObj` with component
`2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i)`. -/
def fiveDimGrad (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦
    2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i)

/-- Definitional formula for `fiveDimGrad`. -/
theorem fiveDimGrad_def :
    fiveDimGrad = fun x : EuclideanSpace ℝ (Fin 5) ↦
      WithLp.toLp 2 fun i : Fin 5 ↦
        2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i) := by rfl

/-- Coordinatewise evaluation of `fiveDimGrad`. -/
@[simp, grind =]
theorem fiveDimGrad_apply (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    fiveDimGrad x i =
      2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i) := by rfl

/-- Explicit Fréchet gradient witness `HasGradientAt` for `fiveDimObj` at every
`x : EuclideanSpace ℝ (Fin 5)`. -/
theorem hasGradientAt_fiveDimObj (x : EuclideanSpace ℝ (Fin 5)) :
    HasGradientAt fiveDimObj (fiveDimGrad x) x := by
  let p : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
    fun i ↦ EuclideanSpace.proj (ι := Fin 5) (𝕜 := ℝ) i
  have hp : ∀ i : Fin 5, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i) (p i) x := by
    intro i
    dsimp only [p]
    rw [← EuclideanSpace.coe_proj (ι := Fin 5) (𝕜 := ℝ) (i := i)]
    exact (EuclideanSpace.proj (ι := Fin 5) (𝕜 := ℝ) i).hasFDerivAt
  have hsq : ∀ i : Fin 5,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (y i) ^ 2)
        (((2 : ℕ) * x i ^ (2 - 1)) • p i) x := by
    intro i
    simpa only [Function.comp_def] using (hasDerivAt_pow 2 (x i)).comp_hasFDerivAt x (hp i)
  have hsum1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ ∑ i : Fin 5, (y i) ^ 2)
        (∑ i : Fin 5, ((2 : ℕ) * x i ^ (2 - 1)) • p i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hsq i
  have hsin : ∀ j : Fin 5,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (y j + y (j + 1)))
        (Real.cos (x j + x (j + 1)) • (p j + p (j + 1))) x := by
    intro j
    have hadd :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y j + y (j + 1))
          (p j + p (j + 1)) x :=
      (hp j).add (hp (j + 1))
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (x j + x (j + 1))).comp_hasFDerivAt x hadd
  have hsum2 :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 5) ↦ 3 * ∑ j : Fin 5, Real.sin (y j + y (j + 1)))
        ((3 : ℝ) • ∑ j : Fin 5, Real.cos (x j + x (j + 1)) • (p j + p (j + 1))) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ hsin j).const_mul 3
  have hf := hsum1.add hsum2
  change HasFDerivAt fiveDimObj _ x at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp only [p, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, add_apply, FunLike.coe_sum, smul_apply, Finset.sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    fiveDimGrad_apply]
  have hshift :
      ∑ i : Fin 5, 3 * Real.cos (x (i - 1) + x i) * v i =
        ∑ j : Fin 5, 3 * Real.cos (x j + x (j + 1)) * v (j + 1) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin 5)) _ _ fun i ↦ ?_
    simp [Equiv.subRight_apply, sub_add_cancel]
  have hrhs :
      ∑ i : Fin 5,
        v i * (2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i)) =
      ∑ i : Fin 5, 2 * x i * v i +
        3 * ∑ j : Fin 5, Real.cos (x j + x (j + 1)) * (v j + v (j + 1)) := by
    calc ∑ i : Fin 5,
          v i * (2 * x i + 3 * Real.cos (x i + x (i + 1)) + 3 * Real.cos (x (i - 1) + x i))
        = ∑ i : Fin 5,
            (2 * x i * v i + 3 * Real.cos (x i + x (i + 1)) * v i +
              3 * Real.cos (x (i - 1) + x i) * v i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin 5, 2 * x i * v i +
            ∑ i : Fin 5, 3 * Real.cos (x i + x (i + 1)) * v i +
            ∑ i : Fin 5, 3 * Real.cos (x (i - 1) + x i) * v i := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ i : Fin 5, 2 * x i * v i +
            (∑ j : Fin 5, 3 * Real.cos (x j + x (j + 1)) * v j +
              ∑ j : Fin 5, 3 * Real.cos (x j + x (j + 1)) * v (j + 1)) := by
          rw [hshift, add_assoc]
      _ = ∑ i : Fin 5, 2 * x i * v i +
            3 * ∑ j : Fin 5, Real.cos (x j + x (j + 1)) * (v j + v (j + 1)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hrhs]

/-- Exact formula for `gradient fiveDimObj x`. -/
theorem gradient_fiveDimObj (x : EuclideanSpace ℝ (Fin 5)) :
    gradient fiveDimObj x = fiveDimGrad x :=
  (hasGradientAt_fiveDimObj x).gradient

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hmul :
      |-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)| =
        2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| := by
    rw [abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
  rw [hmul]
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |(a - b) / 2| := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (abs_nonneg _)
          (by positivity)
    _ = |a - b| := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        ring

/-- Global `14`-smoothness of `fiveDimObj`
(`HasLipschitzGrad 14 fiveDimObj (gradient fiveDimObj)`), proved via row-sum / Cauchy–Schwarz
bound `8 + 3 + 3 = 14`. -/
theorem hasLipschitzGrad_fiveDimObj :
    HasLipschitzGrad 14 fiveDimObj (gradient fiveDimObj) := by
  refine hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_fiveDimObj]
    exact (hasGradientAt_fiveDimObj x).hasFDerivAt
  · rw [gradient_fiveDimObj, gradient_fiveDimObj]
    let d : Fin 5 → ℝ := fun i ↦ |x i - y i|
    have hcomp : ∀ i : Fin 5,
        |fiveDimGrad x i - fiveDimGrad y i| ≤ 8 * d i + 3 * d (i + 1) + 3 * d (i - 1) := by
      intro i
      have hc1 : |Real.cos (x i + x (i + 1)) - Real.cos (y i + y (i + 1))| ≤
          d i + d (i + 1) := by
        refine (abs_cos_sub_cos_le _ _).trans ?_
        have hre : (x i + x (i + 1)) - (y i + y (i + 1)) =
            (x i - y i) + (x (i + 1) - y (i + 1)) := by ring
        rw [hre]
        exact abs_add_le _ _
      have hc2 : |Real.cos (x (i - 1) + x i) - Real.cos (y (i - 1) + y i)| ≤
          d (i - 1) + d i := by
        refine (abs_cos_sub_cos_le _ _).trans ?_
        have hre : (x (i - 1) + x i) - (y (i - 1) + y i) =
            (x (i - 1) - y (i - 1)) + (x i - y i) := by ring
        rw [hre]
        exact abs_add_le _ _
      have hdiff : fiveDimGrad x i - fiveDimGrad y i =
          2 * (x i - y i) +
            3 * (Real.cos (x i + x (i + 1)) - Real.cos (y i + y (i + 1))) +
            3 * (Real.cos (x (i - 1) + x i) - Real.cos (y (i - 1) + y i)) := by
        simp only [fiveDimGrad_apply]
        ring
      have h1 : |2 * (x i - y i)| = 2 * d i := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h2 : |3 * (Real.cos (x i + x (i + 1)) - Real.cos (y i + y (i + 1)))| ≤
          3 * (d i + d (i + 1)) := by
        rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
        linarith
      have h3 : |3 * (Real.cos (x (i - 1) + x i) - Real.cos (y (i - 1) + y i))| ≤
          3 * (d (i - 1) + d i) := by
        rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
        linarith
      have htri1 := abs_add_le (2 * (x i - y i))
        (3 * (Real.cos (x i + x (i + 1)) - Real.cos (y i + y (i + 1))))
      have htri2 := abs_add_le
        (2 * (x i - y i) + 3 * (Real.cos (x i + x (i + 1)) - Real.cos (y i + y (i + 1))))
        (3 * (Real.cos (x (i - 1) + x i) - Real.cos (y (i - 1) + y i)))
      rw [hdiff]
      linarith
    have hcs : ∀ i : Fin 5,
        (fiveDimGrad x i - fiveDimGrad y i) ^ 2 ≤
          14 * (8 * d i ^ 2 + 3 * d (i + 1) ^ 2 + 3 * d (i - 1) ^ 2) := by
      intro i
      have hi := hcomp i
      have hsq1 : (fiveDimGrad x i - fiveDimGrad y i) ^ 2 ≤
          (8 * d i + 3 * d (i + 1) + 3 * d (i - 1)) ^ 2 := by
        rw [← sq_abs (fiveDimGrad x i - fiveDimGrad y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      have hsq2 : (8 * d i + 3 * d (i + 1) + 3 * d (i - 1)) ^ 2 ≤
          14 * (8 * d i ^ 2 + 3 * d (i + 1) ^ 2 + 3 * d (i - 1) ^ 2) := by
        linarith [sq_nonneg (d i - d (i + 1)), sq_nonneg (d i - d (i - 1)),
          sq_nonneg (d (i + 1) - d (i - 1))]
      exact hsq1.trans hsq2
    have hshift_add : ∑ i : Fin 5, d (i + 1) ^ 2 = ∑ i : Fin 5, d i ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) _ _ fun _ ↦ rfl
    have hshift_sub : ∑ i : Fin 5, d (i - 1) ^ 2 = ∑ i : Fin 5, d i ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin 5)) _ _ fun _ ↦ rfl
    have hnorm_sq : ‖fiveDimGrad x - fiveDimGrad y‖ ^ 2 ≤ (14 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 5, ((fiveDimGrad x - fiveDimGrad y) i) ^ 2
          = ∑ i : Fin 5, (fiveDimGrad x i - fiveDimGrad y i) ^ 2 := rfl
        _ ≤ ∑ i : Fin 5, 14 * (8 * d i ^ 2 + 3 * d (i + 1) ^ 2 + 3 * d (i - 1) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcs i
        _ = 14 * (8 * ∑ i : Fin 5, d i ^ 2 + 3 * ∑ i : Fin 5, d (i + 1) ^ 2 +
              3 * ∑ i : Fin 5, d (i - 1) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 14 * (14 * ∑ i : Fin 5, d i ^ 2) := by
            rw [hshift_add, hshift_sub]
            ring
        _ = (14 : ℝ) ^ 2 * ∑ i : Fin 5, ((x - y) i) ^ 2 := by
            have hdsq : ∀ i : Fin 5, d i ^ 2 = ((x - y) i) ^ 2 := fun i ↦ by
              simp only [d, PiLp.sub_apply, sq_abs]
            simp_rw [hdsq]
            ring
    nlinarith [norm_nonneg (fiveDimGrad x - fiveDimGrad y), norm_nonneg (x - y)]

/-- Explicit global lower bound `-15 ≤ fiveDimObj x` on `EuclideanSpace ℝ (Fin 5)`. -/
theorem fiveDimObj_ge_neg_fifteen (x : EuclideanSpace ℝ (Fin 5)) : -15 ≤ fiveDimObj x := by
  rw [fiveDimObj_apply]
  have h1 : 0 ≤ ∑ i : Fin 5, (x i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : (-5 : ℝ) ≤ ∑ i : Fin 5, Real.sin (x i + x (i + 1)) := by
    calc (-5 : ℝ) = ∑ _i : Fin 5, (-1 : ℝ) := by simp
      _ ≤ ∑ i : Fin 5, Real.sin (x i + x (i + 1)) :=
        Finset.sum_le_sum fun i _ ↦ Real.neg_one_le_sin _
  linarith

/-- The range of `fiveDimObj` is bounded below. -/
theorem bddBelow_range_fiveDimObj : BddBelow (Set.range fiveDimObj) :=
  ⟨-15, by rintro _ ⟨x, rfl⟩; exact fiveDimObj_ge_neg_fifteen x⟩

/-- Consequently, `-15 ≤ sInf (Set.range fiveDimObj)`. -/
theorem neg_fifteen_le_sInf_range_fiveDimObj : -15 ≤ sInf (Set.range fiveDimObj) := by
  refine le_csInf (Set.range_nonempty fiveDimObj) ?_
  rintro _ ⟨x, rfl⟩
  exact fiveDimObj_ge_neg_fifteen x

/-- Non-degeneracy of the Section 5.3 starting point
`x₀ = (3 / 2, -1, 1 / 2, 2, -3 / 2)`: `gradient fiveDimObj x₀ ≠ 0`. -/
theorem gradient_fiveDimObj_init_ne_zero :
    gradient fiveDimObj
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm ![3 / 2, -1, 1 / 2, 2, -3 / 2]) ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 5) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm ![3 / 2, -1, 1 / 2, 2, -3 / 2]
  have h0 : 3 ≤ (gradient fiveDimObj x₀) 0 := by
    rw [gradient_fiveDimObj, fiveDimGrad_apply]
    have hx0 : x₀ 0 = 3 / 2 := rfl
    have hx1 : x₀ ((0 : Fin 5) + 1) = -1 := rfl
    have hx4 : x₀ ((0 : Fin 5) - 1) = -3 / 2 := rfl
    rw [hx0, hx1, hx4]
    have hcos_lb : -1 ≤ Real.cos (3 / 2 + (-1)) := Real.neg_one_le_cos _
    have hcos0 : Real.cos (-3 / 2 + 3 / 2) = 1 := by norm_num
    linarith
  intro hg0
  change gradient fiveDimObj x₀ = 0 at hg0
  have hzero : (gradient fiveDimObj x₀) 0 = 0 := by
    rw [hg0]
    rfl
  linarith

/-- Parametric joint instantiation of `epsilon_complexity`, `best_gradient_bound`,
`clippedSam_convergence`, `clippedSam_robust_sharpness`, and `usam_convergence` on `fiveDimObj`
with Section 5.3 parameters `L = 14`, `h = 1 / 20 ≤ 1 / 14`, `ρ = 1 / 1000`, `α = 1 / 2`,
`θ = 4 / 5`, and `x₀ = (3 / 2, -1, 1 / 2, 2, -3 / 2)`. -/
theorem fiveDimObj_joint_instantiation :
    let x₀ : EuclideanSpace ℝ (Fin 5) :=
      (EuclideanSpace.equiv (Fin 5) ℝ).symm ![3 / 2, -1, 1 / 2, 2, -3 / 2]
    (∀ (ε : ℝ) (T : ℕ), samFloor 14 (1 / 1000) (1 / 2) < ε →
      2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
          (1 / 20 * ε ^ (2 * (1 - (1 / 2 : ℝ))) *
            (ε ^ (2 * (1 / 2 : ℝ)) - 14 ^ 2 * (1 / 1000) ^ 2)) < (T : ℝ) →
        ∃ k < T,
          ‖gradient fiveDimObj (samAlphaIter fiveDimObj (1 / 20) (1 / 1000) (1 / 2) x₀ k)‖ ≤ ε) ∧
    (∀ T : ℕ, 0 < T →
      minGradNorm fiveDimObj (samAlphaIter fiveDimObj (1 / 20) (1 / 1000) (1 / 2) x₀) T ≤
        ((14 : ℝ) ^ 2 * (1 / 1000) ^ 2 +
          2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
            ((1 / 20 : ℝ) * samBestGradConst 14 (1 / 1000) (1 / 2) * (T : ℝ))) ^
          (1 / (2 * (1 / 2 : ℝ)))) ∧
    ((∀ k, fiveDimObj
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ (k + 1)) ≤
      fiveDimObj (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k) -
        (1 / 20 : ℝ) / 2 * (1 - (4 / 5) ^ 2) *
          ‖gradient fiveDimObj
            (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k)‖ ^ 2) ∧
      (∀ T, 0 < T → minGradNorm fiveDimObj
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀) T ≤
          Real.sqrt (2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
            ((1 / 20 : ℝ) * (1 - (4 / 5) ^ 2) * (T : ℝ)))) ∧
      (Summable (fun k ↦ ‖gradient fiveDimObj
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k)‖ ^ 2) ∧
        ∑' k, ‖gradient fiveDimObj
          (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k)‖ ^ 2 ≤
          2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
            ((1 / 20 : ℝ) * (1 - (4 / 5) ^ 2))) ∧
      Tendsto (fun k ↦ ‖gradient fiveDimObj
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k)‖)
        atTop (𝓝 0)) ∧
    ((∀ k, localRobustIncrease fiveDimObj
        ‖clippedSamPerturb fiveDimObj 14 (1 / 1000) (1 / 2) (4 / 5)
            (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k) -
          clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k‖
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k) ≤
        ((4 / 5 : ℝ) + (4 / 5) ^ 2 / 2) / 14 *
          ‖gradient fiveDimObj
            (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ localRobustIncrease fiveDimObj
        ‖clippedSamPerturb fiveDimObj 14 (1 / 1000) (1 / 2) (4 / 5)
            (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k) -
          clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k‖
        (clippedSamIter fiveDimObj 14 (1 / 20) (1 / 1000) (1 / 2) (4 / 5) x₀ k))
        atTop (𝓝 0)) ∧
    ((∀ T : ℕ, 0 < T →
      minGradNorm fiveDimObj (samAlphaIter fiveDimObj (1 / 20) (1 / 1000) 0 x₀) T ≤
        Real.sqrt (2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
          ((1 / 20 : ℝ) * (1 - 14 ^ 2 * (1 / 1000) ^ 2) * (T : ℝ)))) ∧
      Tendsto (fun k ↦ ‖gradient fiveDimObj (samAlphaIter fiveDimObj (1 / 20) (1 / 1000) 0 x₀ k)‖)
        atTop (𝓝 0)) := by
  intro x₀
  have hsmooth := hasLipschitzGrad_fiveDimObj
  have hbdd := bddBelow_range_fiveDimObj
  refine ⟨fun ε T hε hT ↦
      epsilon_complexity (by norm_num) hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hε hT,
    fun T hT ↦
      best_gradient_bound (by norm_num) hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) x₀ hT,
    clippedSam_convergence (by norm_num) hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) x₀,
    clippedSam_robust_sharpness (by norm_num) hsmooth hbdd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) x₀,
    usam_convergence (by norm_num) hsmooth hbdd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) x₀⟩

/-- Closed concrete non-vacuity witness for `fiveDimObj` at `ε = 1` and `T = 3201`, together with
`gradient fiveDimObj x₀ ≠ 0`. -/
theorem fiveDimObj_nonvacuity_witness :
    let x₀ : EuclideanSpace ℝ (Fin 5) :=
      (EuclideanSpace.equiv (Fin 5) ℝ).symm ![3 / 2, -1, 1 / 2, 2, -3 / 2]
    gradient fiveDimObj x₀ ≠ 0 ∧
      (∃ k < (3201 : ℕ),
        ‖gradient fiveDimObj
          (samAlphaIter fiveDimObj (1 / 20) (1 / 1000) (1 / 2) x₀ k)‖ ≤ 1) := by
  intro x₀
  have hfloor : samFloor 14 (1 / 1000) (1 / 2) < 1 := by
    rw [samFloor_def, one_div_one_div, Real.rpow_two]
    norm_num
  have hf_ub : fiveDimObj x₀ ≤ 25 := by
    rw [fiveDimObj_apply]
    have hquad : ∑ i : Fin 5, (x₀ i) ^ 2 = 39 / 4 := by
      rw [Fin.sum_univ_five]
      dsimp only [x₀]
      simp only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num
    have hsin : ∑ i : Fin 5, Real.sin (x₀ i + x₀ (i + 1)) ≤ 5 := by
      calc ∑ i : Fin 5, Real.sin (x₀ i + x₀ (i + 1))
          ≤ ∑ _i : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.sin_le_one _
        _ = 5 := by simp
    linarith
  have hgap : fiveDimObj x₀ - sInf (Set.range fiveDimObj) ≤ 40 := by
    linarith [neg_fifteen_le_sInf_range_fiveDimObj]
  have hden : (1 / 40 : ℝ) <
      1 / 20 * (1 : ℝ) ^ (2 * (1 - (1 / 2 : ℝ))) *
        ((1 : ℝ) ^ (2 * (1 / 2 : ℝ)) - 14 ^ 2 * (1 / 1000) ^ 2) := by
    norm_num
  have hT : 2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
      (1 / 20 * (1 : ℝ) ^ (2 * (1 - (1 / 2 : ℝ))) *
        ((1 : ℝ) ^ (2 * (1 / 2 : ℝ)) - 14 ^ 2 * (1 / 1000) ^ 2)) < ((3201 : ℕ) : ℝ) := by
    have hnum : 2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) ≤ 80 := by linarith
    have h1 : 2 * (fiveDimObj x₀ - sInf (Set.range fiveDimObj)) /
        (1 / 20 * (1 : ℝ) ^ (2 * (1 - (1 / 2 : ℝ))) *
          ((1 : ℝ) ^ (2 * (1 / 2 : ℝ)) - 14 ^ 2 * (1 / 1000) ^ 2)) ≤
        80 / (1 / 40 : ℝ) :=
      div_le_div₀ (by norm_num) hnum (by norm_num) hden.le
    linarith
  exact ⟨gradient_fiveDimObj_init_ne_zero,
    fiveDimObj_joint_instantiation.1 1 3201 hfloor hT⟩

end FiveDimensional

end Papers.arxiv_2608_06692

end
