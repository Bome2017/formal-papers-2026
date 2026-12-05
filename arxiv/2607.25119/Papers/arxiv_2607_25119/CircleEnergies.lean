module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshed Gal, Eldad Haber, Uri Ascher,
   "Score-Based Stabilization for Time-Dependent Problems", arXiv:2607.25119 (v1),
   https://arxiv.org/abs/2607.25119v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2607_25119.CircleModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quartic Score Potential and Globally Smooth Radial Energy on the Unit Circle

Radial score fields, Gibbs densities, annular Polyak–Łojasiewicz basins, and globally smooth radial
energies on `EuclideanSpace ℝ (Fin 2)` for the planar unit-circle model of `arXiv:2607.25119v1`
under standard Lean axioms. This module formalizes:

1. **Quartic potential and radial score field**: the potential `U(x) = (1 / 4) (‖x‖² - 1)²`, score
   vector field `s(x) = -∇ U(x) = -(‖x‖² - 1) • x`, Gibbs density `p(x) = exp(-U(x))` with
   `-log p = U` and `∇ log p = s`, annular sublevel basin `energyBasin circlePotential (9 / 64)`
   with quadratic distance bounds, Polyak–Łojasiewicz inequality (`μ = 1 / 2`), and `(9 / 2)`
   gradient Lipschitz continuity on `Metric.closedBall 0 (√(7 / 4))`.
2. **Globally `L`-smooth radial energy**: `circleGlobalEnergy(x) = (1 / 2) (√(‖x‖² + 1) - √2)²`,
   satisfying sharp global `(1 + √2)`-smoothness (and `3`-smoothness) on `ℝ²`, global quadratic
   distance sandwich bounds, and the Polyak–Łojasiewicz inequality (`μ = 1 / 9`) on
   `energyBasin circleGlobalEnergy (1 / 16)`.

## Main declarations

* `Papers.arxiv_2607_25119.circlePotential`, `Papers.arxiv_2607_25119.circleScore`,
  `Papers.arxiv_2607_25119.circleGibbsDensity`,
  `Papers.arxiv_2607_25119.gradient_circlePotential`,
  `Papers.arxiv_2607_25119.circleScore_eq_neg_gradient`,
  `Papers.arxiv_2607_25119.logDensityScore_circleGibbsDensity`:
  quartic potential, radial score field, and Gibbs density log-score identities.
* `Papers.arxiv_2607_25119.circlePotential_ge_constraintResidual_sq`,
  `Papers.arxiv_2607_25119.circlePotential_le_constraintResidual_sq`,
  `Papers.arxiv_2607_25119.pl_inequality_circlePotential`,
  `Papers.arxiv_2607_25119.lipschitzOnWith_gradient_circlePotential`,
  `Papers.arxiv_2607_25119.mapsTo_gradDescentStep_circlePotential_closedBall`:
  annular quadratic sandwich bounds, PL inequality, and closed-ball Lipschitz/invariance properties.
* `Papers.arxiv_2607_25119.circleGlobalEnergy`,
  `Papers.arxiv_2607_25119.hasLipschitzGrad_circleGlobalEnergy_exact`,
  `Papers.arxiv_2607_25119.hasLipschitzGrad_circleGlobalEnergy`,
  `Papers.arxiv_2607_25119.circleGlobalEnergy_ge_constraintResidual_sq`,
  `Papers.arxiv_2607_25119.circleGlobalEnergy_le_constraintResidual_sq`,
  `Papers.arxiv_2607_25119.pl_inequality_circleGlobalEnergy`:
  globally smooth radial energy and its global smoothness, distance sandwich, and PL bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{sec:simple-example}`, `\label{eq:circle-score}`: `circlePotential`, `circleScore`,
  `circleGibbsDensity`, `hasGradientAt_circlePotential`, `gradient_circlePotential`,
  `circleScore_eq_neg_gradient`, `negLogDensityEnergy_circleGibbsDensity`,
  `logDensityScore_circleGibbsDensity`, `gradDescentStep_circlePotential`,
  `scoreStep_circleScore`, `circlePotential_ge_constraintResidual_sq`,
  `circlePotential_le_constraintResidual_sq`, `pl_inequality_circlePotential`,
  `lipschitzOnWith_gradient_circlePotential`, `lipschitzOnWith_circleScore`,
  `mapsTo_gradDescentStep_circlePotential_closedBall`, `circleGlobalEnergy`,
  `hasLipschitzGrad_circleGlobalEnergy_exact`, `hasLipschitzGrad_circleGlobalEnergy`,
  `pl_inequality_circleGlobalEnergy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Filter Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Quartic potential energy, score vector field, and annular sublevel basin -/

/-- Quartic potential energy `U(x) = (1 / 4) (‖x‖² - 1)²` vanishing on `unitCircleManifold`. -/
def circlePotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 4) * (‖x‖ ^ 2 - 1) ^ 2

/-- Unapplied characterization of `circlePotential`. -/
theorem circlePotential_def : circlePotential = fun x ↦ (1 / 4) * (‖x‖ ^ 2 - 1) ^ 2 := by rfl

@[simp, grind =] theorem circlePotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circlePotential x = (1 / 4) * (‖x‖ ^ 2 - 1) ^ 2 := by rfl

/-- Radial score field `s(x) = -(‖x‖² - 1) • x` pointing toward `unitCircleManifold`. -/
def circleScore (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -((‖x‖ ^ 2 - 1) • x)

/-- Unapplied characterization of `circleScore`. -/
theorem circleScore_def : circleScore = fun x ↦ -((‖x‖ ^ 2 - 1) • x) := by rfl

@[simp, grind =] theorem circleScore_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circleScore x = -((‖x‖ ^ 2 - 1) • x) := by rfl

/-- Unnormalized Gibbs density `p(x) = exp(-U(x))` concentrated around `unitCircleManifold`. -/
def circleGibbsDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-circlePotential x)

/-- Unapplied characterization of `circleGibbsDensity`. -/
theorem circleGibbsDensity_def : circleGibbsDensity = fun x ↦ Real.exp (-circlePotential x) := by
  rfl

@[simp, grind =] theorem circleGibbsDensity_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circleGibbsDensity x = Real.exp (-circlePotential x) := by rfl

/-- Strict positivity of `circleGibbsDensity`. -/
theorem circleGibbsDensity_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < circleGibbsDensity x :=
  Real.exp_pos _

/-- Nonnegativity of `circlePotential`. -/
theorem circlePotential_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ circlePotential x := by
  rw [circlePotential_apply]; positivity

/-- Zero-locus characterization `circlePotential x = 0 ↔ x ∈ unitCircleManifold`. -/
theorem circlePotential_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    circlePotential x = 0 ↔ x ∈ unitCircleManifold := by
  rw [circlePotential_apply, mem_unitCircleManifold_iff]
  refine ⟨fun h ↦ by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)], fun h ↦ ?_⟩
  rw [h, sub_self, sq, mul_zero, mul_zero]

/-- Riesz gradient derivative `HasGradientAt circlePotential ((‖x‖² - 1) • x) x`. -/
theorem hasGradientAt_circlePotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt circlePotential ((‖x‖ ^ 2 - 1) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1
  have h2 := (hasDerivAt_pow 2 (‖x‖ ^ 2 - 1)).const_mul (1 / 4 : ℝ)
  refine (h2.comp_hasFDerivAt x h1).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left]
  push_cast; ring

/-- Explicit Riesz gradient formula `∇ U(x) = (‖x‖² - 1) • x`. -/
@[simp, grind =]
theorem gradient_circlePotential (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ circlePotential x = (‖x‖ ^ 2 - 1) • x :=
  (hasGradientAt_circlePotential x).gradient

/-- Anti-gradient score identity `circleScore x = -∇ circlePotential x`. -/
theorem circleScore_eq_neg_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    circleScore x = -∇ circlePotential x := by
  rw [circleScore_apply, gradient_circlePotential]

/-- Stationarity `∇ circlePotential u = 0` at every point `u ∈ unitCircleManifold`. -/
theorem gradient_circlePotential_eq_zero_of_mem {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCircleManifold) : ∇ circlePotential u = 0 := by
  rw [gradient_circlePotential, mem_unitCircleManifold_iff.mp hu, sub_self, zero_smul]

/-- The radial score field `circleScore` vanishes on `unitCircleManifold`. -/
theorem circleScore_eq_zero_of_mem {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ unitCircleManifold) :
    circleScore u = 0 := by
  rw [circleScore_eq_neg_gradient, gradient_circlePotential_eq_zero_of_mem hu, neg_zero]

/-- Negative log-density energy of `circleGibbsDensity` recovers `circlePotential`. -/
theorem negLogDensityEnergy_circleGibbsDensity (x : EuclideanSpace ℝ (Fin 2)) :
    negLogDensityEnergy circleGibbsDensity x = circlePotential x := by
  rw [negLogDensityEnergy_apply, circleGibbsDensity_apply, Real.log_exp, neg_neg]

/-- Log-density score `∇ log p` of `circleGibbsDensity` recovers `circleScore`. -/
theorem logDensityScore_circleGibbsDensity (x : EuclideanSpace ℝ (Fin 2)) :
    logDensityScore circleGibbsDensity x = circleScore x := by
  have hneg := gradient_negLogDensityEnergy circleGibbsDensity x
  have heq : negLogDensityEnergy circleGibbsDensity = circlePotential :=
    funext negLogDensityEnergy_circleGibbsDensity
  rw [heq] at hneg
  rw [circleScore_eq_neg_gradient, hneg, neg_neg]

/-- Radial contraction formula `gradDescentStep circlePotential η x = (1 - η (‖x‖² - 1)) • x`. -/
theorem gradDescentStep_circlePotential (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradDescentStep circlePotential η x = (1 - η * (‖x‖ ^ 2 - 1)) • x := by
  rw [gradDescentStep_apply, gradient_circlePotential, smul_smul]
  symm; rw [sub_smul, one_smul]

/-- Forward-Euler stepping along `circleScore` coincides with `gradDescentStep circlePotential`. -/
theorem scoreStep_circleScore (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scoreStep circleScore η x = gradDescentStep circlePotential η x := by
  rw [scoreStep_apply, circleScore_eq_neg_gradient, smul_neg, ← sub_eq_add_neg,
    gradDescentStep_apply, gradient_circlePotential]

/-- Annular characterization `x ∈ energyBasin circlePotential (9 / 64) ↔ 1 / 4 ≤ ‖x‖² ≤ 7 / 4`. -/
theorem mem_energyBasin_circlePotential_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ energyBasin circlePotential (9 / 64) ↔ 1 / 4 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 7 / 4 := by
  rw [mem_energyBasin_iff, circlePotential_apply]
  have hsq_iff : (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 ≤ 9 / 64 ↔ (‖x‖ ^ 2 - 1) ^ 2 ≤ (3 / 4) ^ 2 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsq_iff, sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Norm-interval characterization `1 / 2 ≤ ‖x‖ ≤ √(7 / 4)` of
`energyBasin circlePotential (9 / 64)`. -/
theorem mem_energyBasin_circlePotential_iff_norm {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ energyBasin circlePotential (9 / 64) ↔ 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt (7 / 4) := by
  rw [mem_energyBasin_circlePotential_iff]
  have h1 : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 ↔ 1 / 2 ≤ ‖x‖ := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  let r : ℝ := Real.sqrt (7 / 4)
  have hr2 : r ^ 2 = 7 / 4 := Real.sq_sqrt (by norm_num)
  have h2 : ‖x‖ ^ 2 ≤ 7 / 4 ↔ ‖x‖ ≤ r := by
    rw [← hr2, sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)]
  rw [h1, h2]

/-- States within distance `1 / 4` of `unitCircleManifold` lie in
`energyBasin circlePotential (9 / 64)`. -/
theorem mem_energyBasin_circlePotential_of_constraintResidual_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : constraintResidual unitCircleManifold x ≤ 1 / 4) :
    x ∈ energyBasin circlePotential (9 / 64) := by
  rw [constraintResidual_unitCircleManifold, abs_le] at hx
  rw [mem_energyBasin_circlePotential_iff]
  exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

/-- Inclusion of `energyBasin circlePotential (9 / 64)` inside `Metric.closedBall 0 (√(7 / 4))`. -/
theorem subset_closedBall_energyBasin_circlePotential :
    energyBasin circlePotential (9 / 64) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)) :=
  fun _ hx ↦ mem_closedBall_zero_iff.mpr (mem_energyBasin_circlePotential_iff_norm.mp hx).2

/-- Quadratic lower bound `(9 / 16) dist(x, M)² ≤ circlePotential x` on
`energyBasin circlePotential (9 / 64)`. -/
theorem circlePotential_ge_constraintResidual_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ energyBasin circlePotential (9 / 64)) :
    (9 / 16) * constraintResidual unitCircleManifold x ^ 2 ≤ circlePotential x := by
  have hlo : 1 / 2 ≤ ‖x‖ := (mem_energyBasin_circlePotential_iff_norm.mp hx).1
  rw [constraintResidual_unitCircleManifold, sq_abs, circlePotential_apply,
    show (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 = (1 / 4) * (‖x‖ + 1) ^ 2 * (‖x‖ - 1) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- Quadratic upper bound `circlePotential x ≤ 2 dist(x, M)²` on
`energyBasin circlePotential (9 / 64)`. -/
theorem circlePotential_le_constraintResidual_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ energyBasin circlePotential (9 / 64)) :
    circlePotential x ≤ 2 * constraintResidual unitCircleManifold x ^ 2 := by
  have hhi : ‖x‖ ^ 2 ≤ 7 / 4 := (mem_energyBasin_circlePotential_iff.mp hx).2
  have hnorm_le : ‖x‖ ≤ 3 / 2 := by nlinarith [norm_nonneg x]
  rw [constraintResidual_unitCircleManifold, sq_abs, circlePotential_apply,
    show (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 = (1 / 4) * (‖x‖ + 1) ^ 2 * (‖x‖ - 1) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (sq_nonneg _)

/-- Polyak–Łojasiewicz inequality `2 * (1 / 2) * U(x) ≤ ‖∇ U(x)‖²` (`μ = 1 / 2`) on
`energyBasin circlePotential (9 / 64)`. -/
theorem pl_inequality_circlePotential {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ energyBasin circlePotential (9 / 64)) :
    2 * (1 / 2) * circlePotential x ≤ ‖∇ circlePotential x‖ ^ 2 := by
  have hlo : 1 / 4 ≤ ‖x‖ ^ 2 := (mem_energyBasin_circlePotential_iff.mp hx).1
  rw [gradient_circlePotential, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    circlePotential_apply]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

/-- Explicit Lipschitz bound `‖∇ U(x) - ∇ U(y)‖ ≤ (9 / 2) ‖x - y‖` on
`Metric.closedBall 0 (√(7 / 4))`. -/
theorem norm_gradient_circlePotential_sub_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :
    ‖∇ circlePotential x - ∇ circlePotential y‖ ≤ (9 / 2) * ‖x - y‖ := by
  rw [mem_closedBall_zero_iff] at hx hy
  have hx2 : ‖x‖ ^ 2 ≤ 7 / 4 :=
    (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (Real.sq_sqrt (by norm_num))
  have habs : |‖x‖ ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg ‖x‖], by linarith⟩
  have hprod : (‖x‖ + ‖y‖) * ‖y‖ ≤ 7 / 2 := by
    calc
      (‖x‖ + ‖y‖) * ‖y‖ ≤ (Real.sqrt (7 / 4) + Real.sqrt (7 / 4)) * Real.sqrt (7 / 4) :=
        mul_le_mul (add_le_add hx hy) hy (norm_nonneg y) (by positivity)
      _ = 2 * Real.sqrt (7 / 4) ^ 2 := by ring
      _ = 7 / 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 4)]; norm_num
  have hsplit : ∇ circlePotential x - ∇ circlePotential y =
      (‖x‖ ^ 2 - 1) • (x - y) + (‖x‖ ^ 2 - ‖y‖ ^ 2) • y := by
    rw [gradient_circlePotential, gradient_circlePotential, smul_sub (‖x‖ ^ 2 - 1) x y,
      ← sub_sub_sub_cancel_right (‖x‖ ^ 2) (‖y‖ ^ 2) 1,
      sub_smul (‖x‖ ^ 2 - 1) (‖y‖ ^ 2 - 1) y]
    abel
  have hsq_diff : |‖x‖ ^ 2 - ‖y‖ ^ 2| = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  calc
    ‖∇ circlePotential x - ∇ circlePotential y‖
        ≤ ‖(‖x‖ ^ 2 - 1) • (x - y)‖ + ‖(‖x‖ ^ 2 - ‖y‖ ^ 2) • y‖ := hsplit ▸ norm_add_le _ _
    _ = |‖x‖ ^ 2 - 1| * ‖x - y‖ + (‖x‖ + ‖y‖) * ‖y‖ * |‖x‖ - ‖y‖| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsq_diff]; ring
    _ ≤ 1 * ‖x - y‖ + (7 / 2) * ‖x - y‖ := add_le_add
        (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
        ((mul_le_mul_of_nonneg_right hprod (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)))
    _ = (9 / 2) * ‖x - y‖ := by ring

/-- Local `(9 / 2)`-Lipschitz continuity of `∇ circlePotential` on
`Metric.closedBall 0 (√(7 / 4))`. -/
theorem lipschitzOnWith_gradient_circlePotential :
    LipschitzOnWith (9 / 2 : NNReal) (∇ circlePotential)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy ↦ by
    simpa [dist_eq_norm] using norm_gradient_circlePotential_sub_le hx hy

/-- Local `(9 / 2)`-Lipschitz continuity of `circleScore` on `Metric.closedBall 0 (√(7 / 4))`. -/
theorem lipschitzOnWith_circleScore :
    LipschitzOnWith (9 / 2 : NNReal) circleScore
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_eq_norm, dist_eq_norm, circleScore_eq_neg_gradient, circleScore_eq_neg_gradient,
      neg_sub_neg, norm_sub_rev]
    simpa using norm_gradient_circlePotential_sub_le hx hy

/-- For `0 ≤ η ≤ 2 / 9` (`= 1 / (9 / 2)`), `gradDescentStep circlePotential η` maps
`energyBasin circlePotential (9 / 64)` into `Metric.closedBall 0 (√(7 / 4))`. -/
theorem mapsTo_gradDescentStep_circlePotential_closedBall {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9) :
    Set.MapsTo (gradDescentStep circlePotential η)
      (energyBasin circlePotential (9 / 64))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) := by
  intro x hx
  have ⟨hlo, hhi⟩ := mem_energyBasin_circlePotential_iff.mp hx
  have hx_ball : ‖x‖ ≤ Real.sqrt (7 / 4) := (mem_energyBasin_circlePotential_iff_norm.mp hx).2
  rw [mem_closedBall_zero_iff, gradDescentStep_circlePotential, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith : 0 ≤ 1 - η * (‖x‖ ^ 2 - 1))]
  rcases le_or_gt 1 (‖x‖ ^ 2) with hge | hlt
  · exact (mul_le_mul_of_nonneg_right (by nlinarith : 1 - η * (‖x‖ ^ 2 - 1) ≤ 1)
      (norm_nonneg x)).trans (by simpa using hx_ball)
  · have hx_le_one : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    have h76 : (7 / 6 : ℝ) ≤ Real.sqrt (7 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 6)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (mul_le_mul (by nlinarith : 1 - η * (‖x‖ ^ 2 - 1) ≤ 7 / 6) hx_le_one
      (norm_nonneg x) (by norm_num)).trans (by linarith)

/-! ### Globally `L`-smooth radial energy on `EuclideanSpace ℝ (Fin 2)` -/

/-- Globally smooth radial energy `E(x) = (1 / 2) (√(‖x‖² + 1) - √2)²`. -/
def circleGlobalEnergy (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) ^ 2

/-- Unapplied characterization of `circleGlobalEnergy`. -/
theorem circleGlobalEnergy_def :
    circleGlobalEnergy = fun x ↦ (1 / 2) * (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) ^ 2 := by rfl

@[simp, grind =] theorem circleGlobalEnergy_apply (x : EuclideanSpace ℝ (Fin 2)) :
    circleGlobalEnergy x = (1 / 2) * (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) ^ 2 := by rfl

/-- Nonnegativity of `circleGlobalEnergy`. -/
theorem circleGlobalEnergy_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ circleGlobalEnergy x := by
  rw [circleGlobalEnergy_apply]; positivity

/-- Zero-locus characterization `circleGlobalEnergy x = 0 ↔ x ∈ unitCircleManifold`. -/
theorem circleGlobalEnergy_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    circleGlobalEnergy x = 0 ↔ x ∈ unitCircleManifold := by
  rw [circleGlobalEnergy_apply, mem_unitCircleManifold_iff]
  have hsq : (1 / 2 : ℝ) * (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) ^ 2 = 0 ↔
      Real.sqrt (‖x‖ ^ 2 + 1) = Real.sqrt 2 :=
    ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      fun h ↦ by rw [h, sub_self, sq, mul_zero, mul_zero]⟩
  rw [hsq, Real.sqrt_inj (by positivity) (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasFDerivAt_circleGlobalEnergy_aux (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt circleGlobalEnergy
      (innerSL ℝ ((1 - Real.sqrt 2 / Real.sqrt (‖x‖ ^ 2 + 1)) • x)) x := by
  let r : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + 1) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).add_const 1
  have hsqrt :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖y‖ ^ 2 + 1) - Real.sqrt 2)
        ((1 / (2 * r)) • (2 • innerSL ℝ x)) x :=
    (hsq.sqrt (by positivity)).sub_const (Real.sqrt 2)
  have hout : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2)
      ((1 / 2) * ((2 : ℕ) * (r - Real.sqrt 2) ^ 1)) (r - Real.sqrt 2) :=
    (hasDerivAt_pow 2 (r - Real.sqrt 2)).const_mul (1 / 2)
  refine (hout.comp_hasFDerivAt x hsqrt).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  change (1 / 2 * ((2 : ℝ) * (r - Real.sqrt 2) ^ 1)) * (1 / (2 * r) * (2 * ⟪x, v⟫)) =
    (1 - Real.sqrt 2 / r) * ⟪x, v⟫
  field_simp [hr]

/-- Riesz gradient derivative of `circleGlobalEnergy`. -/
theorem hasGradientAt_circleGlobalEnergy (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt circleGlobalEnergy
      ((1 - Real.sqrt 2 / Real.sqrt (‖x‖ ^ 2 + 1)) • x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_circleGlobalEnergy_aux x)

/-- Explicit Riesz gradient formula `∇ circleGlobalEnergy x = (1 - √2 / √(‖x‖² + 1)) • x`. -/
@[simp, grind =]
theorem gradient_circleGlobalEnergy (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ circleGlobalEnergy x = (1 - Real.sqrt 2 / Real.sqrt (‖x‖ ^ 2 + 1)) • x :=
  (hasGradientAt_circleGlobalEnergy x).gradient

/-- Stationarity `∇ circleGlobalEnergy u = 0` at every point `u ∈ unitCircleManifold`. -/
theorem gradient_circleGlobalEnergy_eq_zero_of_mem {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCircleManifold) : ∇ circleGlobalEnergy u = 0 := by
  rw [gradient_circleGlobalEnergy, mem_unitCircleManifold_iff.mp hu,
    show (1 : ℝ) + 1 = 2 by norm_num, div_self (Real.sqrt_pos.mpr zero_lt_two).ne', sub_self,
    zero_smul]

/-- Radial contraction formula for `gradDescentStep circleGlobalEnergy`. -/
theorem gradDescentStep_circleGlobalEnergy (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradDescentStep circleGlobalEnergy η x =
      (1 - η * (1 - Real.sqrt 2 / Real.sqrt (‖x‖ ^ 2 + 1))) • x := by
  rw [gradDescentStep_apply, gradient_circleGlobalEnergy, smul_smul]
  symm; rw [sub_smul, one_smul]

private lemma norm_inv_sqrt_norm_sq_add_one_smul_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖(Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x - (Real.sqrt (‖y‖ ^ 2 + 1))⁻¹ • y‖ ≤ ‖x - y‖ := by
  set a : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  set b : ℝ := Real.sqrt (‖y‖ ^ 2 + 1)
  have ha1 : 1 ≤ a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
  have hb1 : 1 ≤ b := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have ha2 : a ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hab_nonneg : 0 ≤ a * b - 1 := by nlinarith
  have hprod_le : ‖x‖ * ‖y‖ ≤ a * b - 1 := by
    have hsq_diff : (a * b - 1) ^ 2 - (‖x‖ * ‖y‖) ^ 2 = (a - b) ^ 2 := by
      rw [mul_pow, show ‖x‖ ^ 2 = a ^ 2 - 1 by linarith, show ‖y‖ ^ 2 = b ^ 2 - 1 by linarith]
      ring
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) hab_nonneg).mp
      (by linarith [sq_nonneg (a - b)])
  have hinner_le : ⟪x, y⟫ ≤ a * b - 1 := (real_inner_le_norm x y).trans hprod_le
  have hdiff_nonneg : 0 ≤ a ^ 2 * b ^ 2 * (‖x - y‖ ^ 2 - ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2) := by
    rw [norm_sub_sq_real x y, norm_sub_sq_real (a⁻¹ • x) (b⁻¹ • y), norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      real_inner_smul_left, real_inner_smul_right,
      show ‖x‖ ^ 2 = a ^ 2 - 1 by linarith, show ‖y‖ ^ 2 = b ^ 2 - 1 by linarith]
    have hpoly : a ^ 2 * b ^ 2 * (a ^ 2 - 1 - 2 * ⟪x, y⟫ + (b ^ 2 - 1) -
          ((a⁻¹ * ‖x‖) ^ 2 - 2 * (a⁻¹ * (b⁻¹ * ⟪x, y⟫)) + (b⁻¹ * ‖y‖) ^ 2)) =
        (a ^ 2 * b ^ 2 + 1) * (a - b) ^ 2 +
          2 * a * b * (a * b - 1) * (a * b - 1 - ⟪x, y⟫) := by
      have hne_a : a ≠ 0 := ha_pos.ne'
      have hne_b : b ≠ 0 := hb_pos.ne'
      rw [mul_pow, mul_pow, show ‖x‖ ^ 2 = a ^ 2 - 1 by linarith,
        show ‖y‖ ^ 2 = b ^ 2 - 1 by linarith]
      field_simp [hne_a, hne_b]; ring
    rw [hpoly]
    have hd : 0 ≤ a * b - 1 - ⟪x, y⟫ := sub_nonneg.mpr hinner_le
    positivity
  have hsub := nonneg_of_mul_nonneg_right hdiff_nonneg (by positivity : 0 < a ^ 2 * b ^ 2)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Sharp global `(1 + √2)`-smoothness of `circleGlobalEnergy` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasLipschitzGrad_circleGlobalEnergy_exact :
    TauCeti.HasLipschitzGrad (1 + Real.sqrt 2) circleGlobalEnergy (∇ circleGlobalEnergy) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_circleGlobalEnergy]; exact hasFDerivAt_circleGlobalEnergy_aux x
  · let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • z
    have hrewrite : ∀ z, ∇ circleGlobalEnergy z = z - Real.sqrt 2 • ψ z := fun z ↦ by
      rw [gradient_circleGlobalEnergy, sub_smul, one_smul, div_eq_mul_inv, mul_smul]
    rw [hrewrite x, hrewrite y]
    have hsplit : (x - Real.sqrt 2 • ψ x) - (y - Real.sqrt 2 • ψ y) =
        (x - y) - Real.sqrt 2 • (ψ x - ψ y) := by rw [smul_sub]; abel
    calc
      ‖(x - Real.sqrt 2 • ψ x) - (y - Real.sqrt 2 • ψ y)‖
          ≤ ‖x - y‖ + ‖Real.sqrt 2 • (ψ x - ψ y)‖ := hsplit ▸ norm_sub_le _ _
      _ = ‖x - y‖ + Real.sqrt 2 * ‖ψ x - ψ y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ ‖x - y‖ + Real.sqrt 2 * ‖x - y‖ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (norm_inv_sqrt_norm_sq_add_one_smul_sub_le x y)
            (Real.sqrt_nonneg 2))
      _ = (1 + Real.sqrt 2) * ‖x - y‖ := by ring

/-- Global `3`-smoothness `TauCeti.HasLipschitzGrad 3 circleGlobalEnergy (∇ circleGlobalEnergy)`. -/
theorem hasLipschitzGrad_circleGlobalEnergy :
    TauCeti.HasLipschitzGrad 3 circleGlobalEnergy (∇ circleGlobalEnergy) := by
  refine hasLipschitzGrad_circleGlobalEnergy_exact.mono ?_
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Global `3`-Lipschitz continuity of `∇ circleGlobalEnergy`. -/
theorem lipschitzWith_gradient_circleGlobalEnergy : LipschitzWith 3 (∇ circleGlobalEnergy) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using hasLipschitzGrad_circleGlobalEnergy.lipschitz x y

private lemma sqrt_norm_sq_add_one_sub_sqrt_two_eq (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2 =
      ((‖x‖ + 1) / (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2)) * (‖x‖ - 1) := by
  have hden : 0 < Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2 := by positivity
  have hprod : (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) *
      (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2) = (‖x‖ + 1) * (‖x‖ - 1) := by
    calc
      (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) * (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2)
          = Real.sqrt (‖x‖ ^ 2 + 1) ^ 2 - Real.sqrt 2 ^ 2 := by ring
      _ = (‖x‖ ^ 2 + 1) - 2 := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
      _ = (‖x‖ + 1) * (‖x‖ - 1) := by ring
  rw [div_mul_eq_mul_div, eq_div_iff hden.ne', hprod]

/-- Global quadratic lower bound `(1 / 18) dist(x, M)² ≤ circleGlobalEnergy x` for all `x ∈ ℝ²`. -/
theorem circleGlobalEnergy_ge_constraintResidual_sq (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 18) * constraintResidual unitCircleManifold x ^ 2 ≤ circleGlobalEnergy x := by
  have hden_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2 := by positivity
  have h1 : Real.sqrt (‖x‖ ^ 2 + 1) ≤ ‖x‖ + 1 :=
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x] : ‖x‖ ^ 2 + 1 ≤ (‖x‖ + 1) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hq : 1 / 3 ≤ (‖x‖ + 1) / (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith [norm_nonneg x]
  rw [constraintResidual_unitCircleManifold, sq_abs, circleGlobalEnergy_apply,
    sqrt_norm_sq_add_one_sub_sqrt_two_eq, mul_pow, ← mul_assoc]
  have hq2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hq 2
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Global quadratic upper bound `circleGlobalEnergy x ≤ (1 / 2) dist(x, M)²` for all `x ∈ ℝ²`. -/
theorem circleGlobalEnergy_le_constraintResidual_sq (x : EuclideanSpace ℝ (Fin 2)) :
    circleGlobalEnergy x ≤ (1 / 2) * constraintResidual unitCircleManifold x ^ 2 := by
  have hden_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2 := by positivity
  have h1 : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) :=
    (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hq : (‖x‖ + 1) / (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hq0 : 0 ≤ (‖x‖ + 1) / (Real.sqrt (‖x‖ ^ 2 + 1) + Real.sqrt 2) :=
    div_nonneg (by positivity) hden_pos.le
  rw [constraintResidual_unitCircleManifold, sq_abs, circleGlobalEnergy_apply,
    sqrt_norm_sq_add_one_sub_sqrt_two_eq, mul_pow, ← mul_assoc]
  have hq2 := pow_le_pow_left₀ hq0 hq 2
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Any state with `constraintResidual unitCircleManifold x ≤ √2 / 4` lies in
`energyBasin circleGlobalEnergy (1 / 16)`. -/
theorem mem_energyBasin_circleGlobalEnergy_of_constraintResidual_le
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : constraintResidual unitCircleManifold x ≤ Real.sqrt 2 / 4) :
    x ∈ energyBasin circleGlobalEnergy (1 / 16) := by
  rw [mem_energyBasin_iff]
  have hsq : constraintResidual unitCircleManifold x ^ 2 ≤ (Real.sqrt 2 / 4) ^ 2 :=
    pow_le_pow_left₀ (constraintResidual_nonneg unitCircleManifold x) hx 2
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
  linarith [circleGlobalEnergy_le_constraintResidual_sq x]

/-- Squared-norm annular bounds `1 / 8 ≤ ‖x‖² ≤ 17 / 8` on
`energyBasin circleGlobalEnergy (1 / 16)`. -/
theorem norm_sq_bounds_of_mem_energyBasin_circleGlobalEnergy {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ energyBasin circleGlobalEnergy (1 / 16)) :
    1 / 8 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 17 / 8 := by
  rw [mem_energyBasin_iff, circleGlobalEnergy_apply] at hx
  have hsq : (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) ^ 2 ≤ (Real.sqrt 2 / 4) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
  have habs := abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_pos (by positivity)))
  have hlo2 := pow_le_pow_left₀ (by positivity)
    (by linarith [habs.1] : (3 / 4) * Real.sqrt 2 ≤ Real.sqrt (‖x‖ ^ 2 + 1)) 2
  have hhi2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (by linarith [habs.2] : Real.sqrt (‖x‖ ^ 2 + 1) ≤ (5 / 4) * Real.sqrt 2) 2
  rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)] at hlo2 hhi2
  exact ⟨by linarith, by linarith⟩

/-- Exact squared-gradient identity
`‖∇ circleGlobalEnergy x‖² = 2 * (‖x‖² / (‖x‖² + 1)) * circleGlobalEnergy x`. -/
theorem norm_gradient_circleGlobalEnergy_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ circleGlobalEnergy x‖ ^ 2 =
      2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 1)) * circleGlobalEnergy x := by
  have hne : Real.sqrt (‖x‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : 1 - Real.sqrt 2 / Real.sqrt (‖x‖ ^ 2 + 1) =
      (Real.sqrt (‖x‖ ^ 2 + 1) - Real.sqrt 2) / Real.sqrt (‖x‖ ^ 2 + 1) := by field_simp [hne]
  rw [gradient_circleGlobalEnergy, h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt (by positivity), circleGlobalEnergy_apply]
  ring

/-- Polyak–Łojasiewicz inequality `2 * (1 / 9) * circleGlobalEnergy x ≤ ‖∇ circleGlobalEnergy x‖²`
(`μ = 1 / 9`) on `energyBasin circleGlobalEnergy (1 / 16)`. -/
theorem pl_inequality_circleGlobalEnergy {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ energyBasin circleGlobalEnergy (1 / 16)) :
    2 * (1 / 9) * circleGlobalEnergy x ≤ ‖∇ circleGlobalEnergy x‖ ^ 2 := by
  have hlo : 1 / 8 ≤ ‖x‖ ^ 2 := (norm_sq_bounds_of_mem_energyBasin_circleGlobalEnergy hx).1
  have hrat : 1 / 9 ≤ ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [norm_gradient_circleGlobalEnergy_sq]
  nlinarith [circleGlobalEnergy_nonneg x]

end Papers.arxiv_2607_25119
