module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Benchmark Test Functions and Coupled Quartic Schematic Objective

Formalization of the six numerical benchmark test problems and the two-dimensional coupled quartic
schematic objective used to evaluate the CLUSTER derivative-free trust-region optimization
algorithm on `EuclideanSpace ℝ (Fin d)`. For each objective we establish smoothness (`C^∞` or
local `C^2`), nonnegativity, boundedness from below, exact characterization of the unique global
minimizer, benchmark initialization data (`x₀`, initial trust-region radius `R₀`, and convergence
threshold), and the second-order Hessian coupling, sparsity, or singularity structure highlighted
in the paper.

## Main declarations

- **Helical Valley (3D)**: `helicalTheta` (`helicalTheta_def`..`helicalTheta_zero_zero`),
  `helicalValley` (`helicalValley_def`), `helicalStart`, `helicalR0`, `helicalThreshold`,
  `helicalOpt`, `helicalValley_nonneg`, `bddBelow_range_helicalValley`, `helicalValley_helicalOpt`,
  `helicalValley_helicalStart`, `helicalValley_eq_zero_iff`, `isMinOn_helicalValley_univ`,
  `contDiffAt_helicalValley_of_pos`.
- **Wood Function (4D)**: `woodFun` (`woodFun_def`), `woodStart`, `woodR0`, `woodThreshold`,
  `woodOpt`, `contDiff_woodFun`, `contDiff_two_woodFun`, `woodFun_nonneg`,
  `bddBelow_range_woodFun`, `woodFun_woodOpt`, `woodFun_eq_zero_iff`, `isMinOn_woodFun_univ`,
  `inner_gradHessian_woodFun_single_one_three`,
  `inner_gradHessian_woodFun_woodOpt_single_one_three`,
  `inner_gradHessian_woodFun_woodOpt_single_one_three_ne_zero`.
- **Powell Singular Function (4D)**: `powellSingularFun` (`powellSingularFun_def`),
  `powellSingularStart`, `powellSingularR0`, `powellSingularThreshold`, `powellSingularNullVec`,
  `contDiff_powellSingularFun`, `contDiff_two_powellSingularFun`, `powellSingularFun_nonneg`,
  `bddBelow_range_powellSingularFun`, `powellSingularFun_zero`, `powellSingularFun_eq_zero_iff`,
  `isMinOn_powellSingularFun_univ`, `powellSingularNullVec_ne_zero`,
  `gradHessian_powellSingularFun_zero_nullVec`,
  `not_injective_gradHessian_powellSingularFun_zero`.
- **Extended Rosenbrock Function (8D)**: `extendedRosenbrockFun` (`extendedRosenbrockFun_def`),
  `rosenbrockStart`, `rosenbrockR0`, `rosenbrockThreshold`, `rosenbrockOpt`,
  `contDiff_extendedRosenbrockFun`, `contDiff_two_extendedRosenbrockFun`,
  `extendedRosenbrockFun_nonneg`, `bddBelow_range_extendedRosenbrockFun`,
  `extendedRosenbrockFun_rosenbrockOpt`, `extendedRosenbrockFun_eq_zero_iff`,
  `isMinOn_extendedRosenbrockFun_univ`,
  `inner_gradHessian_extendedRosenbrockFun_rosenbrockOpt_single_zero_one`,
  `inner_gradHessian_extendedRosenbrockFun_rosenbrockOpt_single_zero_one_ne_zero`.
- **Arwhead Function (20D)**: `arwheadFun` (`arwheadFun_def`), `arwheadStart`, `arwheadR0`,
  `arwheadThreshold`, `arwheadOpt`, `contDiff_arwheadFun`, `contDiff_two_arwheadFun`,
  `arwheadFun_nonneg`, `bddBelow_range_arwheadFun`, `arwheadFun_arwheadOpt`,
  `arwheadFun_eq_zero_iff`, `isMinOn_arwheadFun_univ`,
  `inner_gradHessian_arwheadFun_single_eq_zero`, `inner_gradHessian_arwheadFun_single_zero_last`,
  `inner_gradHessian_arwheadFun_single_zero_last_ne_zero`.
- **Quartic Function (`d`-dimensional and 30D)**: `quarticFun` (`quarticFun_def`), `quarticOpt`,
  `quartic30Fun`, `quartic30Start`, `quartic30R0`, `quartic30Threshold`, `contDiff_quarticFun`,
  `contDiff_two_quarticFun`, `contDiff_two_quartic30Fun`, `quarticFun_nonneg`,
  `bddBelow_range_quarticFun`, `quarticFun_quarticOpt`, `quarticFun_eq_zero_iff`,
  `isMinOn_quarticFun_univ`, `gradient_quarticFun_apply`, `gradHessian_quarticFun_apply`,
  `inner_gradHessian_quarticFun_single_eq_zero`,
  `norm_gradHessian_quarticFun_le_of_mem_closedBall`,
  `lipschitzOnWith_gradient_quarticFun_closedBall`,
  `exists_lipschitzOnWith_gradient_quarticFun_closedBall`.
- **Coupled Quartic Schematic Objective (2D)**: `fig2Matrix` (`fig2Matrix_def`), `fig2Opt`,
  `fig2QuadTerm` (`fig2QuadTerm_def`, `fig2QuadTerm_eq`), `fig2CoupledQuartic`
  (`fig2CoupledQuartic_def`, `fig2CoupledQuartic_eq`), `contDiff_fig2CoupledQuartic`,
  `contDiff_two_fig2CoupledQuartic`, `fig2CoupledQuartic_nonneg`,
  `bddBelow_range_fig2CoupledQuartic`, `fig2CoupledQuartic_fig2Opt`,
  `fig2CoupledQuartic_eq_zero_iff`, `isMinOn_fig2CoupledQuartic_univ`,
  `inner_gradHessian_fig2CoupledQuartic_fig2Opt_single_zero_one`,
  `inner_gradHessian_fig2CoupledQuartic_fig2Opt_single_zero_one_ne_zero`.

## Source correspondence

- `article.tex`: `fig2Matrix`, `fig2Opt`,
  `fig2QuadTerm`, `fig2CoupledQuartic`, and their smoothness, global minimizer, and mixed
  second-derivative coupling properties.
- `article.tex`: mixed-derivative variable
  coupling (`Wood`, `Extended Rosenbrock`, `fig2CoupledQuartic`), arrowhead sparsity (`Arwhead`),
  and complete coordinate uncoupling (`quarticFun`).
- `article.tex`: `helicalTheta`,
  `helicalValley`, `woodFun`, `powellSingularFun`, `extendedRosenbrockFun`, `arwheadFun`,
  `quarticFun`, `quartic30Fun`, and their benchmark starting points, initial radii, and thresholds.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2606_20498

section Helpers

private lemma contDiff_coord {d : ℕ} {n : ℕ∞ω} (i : Fin d) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiffAt_coord {d : ℕ} {n : ℕ∞ω} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) x :=
  (contDiff_coord i).contDiffAt

private lemma differentiableAt_of_contDiff_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℝ} (hf : ContDiff ℝ 2 f) (x : X) :
    DifferentiableAt ℝ f x :=
  (hf.differentiable (by decide)) x

private lemma differentiableAt_gradient_of_contDiff_two {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} (hf : ContDiff ℝ 2 f) (x : X) :
    DifferentiableAt ℝ (gradient f) x := by
  rw [Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv]
  exact ((hf.fderiv_right (le_refl 2)).differentiable one_ne_zero) x

private lemma hasDerivAt_line_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x u : X) :
    HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x

private lemma hasDerivAt_fderiv_apply_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (u : X) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • u)) ((fderiv ℝ f x) u) 0 := by
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [Function.comp_def] using hfx.comp_hasDerivAt 0 (hasDerivAt_line_zero x u)

private lemma gradient_apply_eq_of_hasDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) c 0) :
    (gradient f x).ofLp i = c := by
  have heq : (fderiv ℝ f x) (EuclideanSpace.single i 1) = c :=
    (hasDerivAt_fderiv_apply_zero hf (EuclideanSpace.single i 1)).unique hd
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right] at heq
  simpa using heq

private lemma hasDerivAt_inner_gradHessian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ}
    (hf : ContDiff ℝ 2 f) (x u v : X) :
    HasDerivAt (fun t : ℝ ↦ ⟪gradient f (x + t • u), v⟫_ℝ)
      ⟪Optimization.gradHessian f x u, v⟫_ℝ 0 := by
  have hH : HasFDerivAt (gradient f) (Optimization.gradHessian f x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using
      Optimization.hasFDerivAt_gradHessian (differentiableAt_gradient_of_contDiff_two hf x)
  have hcurve : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • u))
      (Optimization.gradHessian f x u) 0 := by
    simpa only [Function.comp_def] using hH.comp_hasDerivAt 0 (hasDerivAt_line_zero x u)
  exact (hcurve.inner ℝ (hasDerivAt_const 0 v)).congr_deriv (by simp)

private lemma gradHessian_apply_eq_of_hasDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x u : EuclideanSpace ℝ (Fin d)) (j : Fin d) {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ (gradient f (x + t • u)).ofLp j) c 0) :
    (Optimization.gradHessian f x u).ofLp j = c := by
  have h1 := hasDerivAt_inner_gradHessian hf x u (EuclideanSpace.single j 1)
  have hfun : (fun t : ℝ ↦ ⟪gradient f (x + t • u), EuclideanSpace.single j 1⟫_ℝ) =
      fun t ↦ (gradient f (x + t • u)).ofLp j := by
    ext t; rw [EuclideanSpace.inner_single_right]; simp
  rw [hfun] at h1
  have heq := h1.unique hd
  rw [EuclideanSpace.inner_single_right] at heq
  simpa using heq

private lemma inner_gradHessian_single_eq_of_hasDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) {c : ℝ}
    (hd : HasDerivAt
      (fun t : ℝ ↦ (gradient f (x + t • EuclideanSpace.single i 1)).ofLp j) c 0) :
    ⟪Optimization.gradHessian f x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = c := by
  rw [EuclideanSpace.inner_single_right]
  simpa using gradHessian_apply_eq_of_hasDerivAt hf x (EuclideanSpace.single i 1) j hd

private lemma hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t) b 0 := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a

private lemma hasDerivAt_comp_pow_zero {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (g t) ^ n) ((n : ℝ) * (g 0) ^ (n - 1) * g') 0 :=
  ((hasDerivAt_pow n (g 0)).comp (0 : ℝ) hg).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_affine_pow_zero (a b : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (a + b * t) ^ n) ((n : ℝ) * a ^ (n - 1) * b) 0 :=
  (hasDerivAt_comp_pow_zero (hasDerivAt_affine_zero a b) n).congr_deriv (by simp)

end Helpers

/-! ### 1. Helical Valley Function (3D) -/

section HelicalValley

/-- Angular coordinate `Θ(x₁, x₂)` for the 3D Helical Valley test function, taking values in
`[-1/4, 3/4]` on `ℝ² \ {(0, 0)}` and totalized to `0` at the origin `(0, 0)`. -/
noncomputable def helicalTheta (x₁ x₂ : ℝ) : ℝ :=
  if 0 < x₁ then Real.arctan (x₂ / x₁) / (2 * Real.pi)
  else if x₁ < 0 then Real.arctan (x₂ / x₁) / (2 * Real.pi) + (1 / 2 : ℝ)
  else if 0 < x₂ then (1 / 4 : ℝ)
  else if x₂ < 0 then -(1 / 4 : ℝ)
  else 0

/-- Definitional unfolding of `helicalTheta`. -/
lemma helicalTheta_def (x₁ x₂ : ℝ) :
    helicalTheta x₁ x₂ =
      if 0 < x₁ then Real.arctan (x₂ / x₁) / (2 * Real.pi)
      else if x₁ < 0 then Real.arctan (x₂ / x₁) / (2 * Real.pi) + (1 / 2 : ℝ)
      else if 0 < x₂ then (1 / 4 : ℝ)
      else if x₂ < 0 then -(1 / 4 : ℝ)
      else 0 := rfl

/-- Right half-plane branch (`x₁ > 0`) of `helicalTheta`. -/
@[simp, grind =]
lemma helicalTheta_of_pos {x₁ : ℝ} (hx₁ : 0 < x₁) (x₂ : ℝ) :
    helicalTheta x₁ x₂ = Real.arctan (x₂ / x₁) / (2 * Real.pi) := by
  simp [helicalTheta_def, hx₁]

/-- Left half-plane branch (`x₁ < 0`) of `helicalTheta`. -/
@[simp, grind =]
lemma helicalTheta_of_neg {x₁ : ℝ} (hx₁ : x₁ < 0) (x₂ : ℝ) :
    helicalTheta x₁ x₂ = Real.arctan (x₂ / x₁) / (2 * Real.pi) + (1 / 2 : ℝ) := by
  have hnot : ¬ (0 < x₁) := not_lt.mpr hx₁.le
  simp [helicalTheta_def, hnot, hx₁]

/-- Positive vertical semi-axis branch (`x₁ = 0, x₂ > 0`) of `helicalTheta`. -/
@[simp, grind =]
lemma helicalTheta_zero_of_pos {x₂ : ℝ} (hx₂ : 0 < x₂) :
    helicalTheta 0 x₂ = (1 / 4 : ℝ) := by
  simp [helicalTheta_def, hx₂]

/-- Negative vertical semi-axis branch (`x₁ = 0, x₂ < 0`) of `helicalTheta`. -/
@[simp, grind =]
lemma helicalTheta_zero_of_neg {x₂ : ℝ} (hx₂ : x₂ < 0) :
    helicalTheta 0 x₂ = -(1 / 4 : ℝ) := by
  have hnot : ¬ (0 < x₂) := not_lt.mpr hx₂.le
  simp [helicalTheta_def, hnot, hx₂]

/-- Totalized value of `helicalTheta` at the origin `(0, 0)`. -/
@[simp, grind =]
lemma helicalTheta_zero_zero : helicalTheta 0 0 = 0 := by
  simp [helicalTheta_def]

/-- The 3D Helical Valley test function
`100 (x₃ - 10 Θ(x₁, x₂))² + 100 (√(x₁² + x₂²) - 1)² + x₃²` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def helicalValley (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  100 * (x.ofLp 2 - 10 * helicalTheta (x.ofLp 0) (x.ofLp 1)) ^ 2 +
    100 * (Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) - 1) ^ 2 +
    (x.ofLp 2) ^ 2

/-- Definitional unfolding of `helicalValley`. -/
lemma helicalValley_def (x : EuclideanSpace ℝ (Fin 3)) :
    helicalValley x =
      100 * (x.ofLp 2 - 10 * helicalTheta (x.ofLp 0) (x.ofLp 1)) ^ 2 +
        100 * (Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) - 1) ^ 2 +
        (x.ofLp 2) ^ 2 := rfl

/-- Standard starting point `(-1, 0, 0)` for the 3D Helical Valley benchmark. -/
def helicalStart : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1, 0, 0]

/-- Initial trust-region radius `R₀ = 1/2` for the Helical Valley benchmark. -/
noncomputable def helicalR0 : ℝ := 1 / 2

/-- Convergence threshold `10⁻⁷` for the Helical Valley benchmark. -/
noncomputable def helicalThreshold : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Unique global minimizer `(1, 0, 0)` of `helicalValley`. -/
def helicalOpt : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- `helicalValley` is everywhere nonnegative. -/
theorem helicalValley_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ helicalValley x := by
  rw [helicalValley_def]; positivity

/-- The range of `helicalValley` is bounded from below. -/
theorem bddBelow_range_helicalValley : BddBelow (Set.range helicalValley) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact helicalValley_nonneg x⟩

/-- `helicalValley` vanishes at `helicalOpt = (1, 0, 0)`. -/
@[simp, grind =]
theorem helicalValley_helicalOpt : helicalValley helicalOpt = 0 := by
  simp [helicalValley_def, helicalOpt]

/-- Benchmark value `helicalValley helicalStart = 2500` at `(-1, 0, 0)`. -/
theorem helicalValley_helicalStart : helicalValley helicalStart = 2500 := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  rw [helicalValley_def]
  simp only [helicalStart, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, helicalTheta_of_neg hneg, zero_div, Real.arctan_zero]
  norm_num

/-- `helicalValley x = 0` if and only if `x = helicalOpt`. -/
@[simp, grind =]
theorem helicalValley_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    helicalValley x = 0 ↔ x = helicalOpt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ helicalValley_helicalOpt⟩
  rw [helicalValley_def] at h
  have hs1 : 0 ≤ (x.ofLp 2 - 10 * helicalTheta (x.ofLp 0) (x.ofLp 1)) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) - 1) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (x.ofLp 2) ^ 2 := sq_nonneg _
  have hx2 : x.ofLp 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hth : helicalTheta (x.ofLp 0) (x.ofLp 1) = 0 := by
    have hsub := sq_eq_zero_iff.mp
      (by linarith : (x.ofLp 2 - 10 * helicalTheta (x.ofLp 0) (x.ofLp 1)) ^ 2 = 0)
    linarith
  have hrad : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by
    have hsqrt : Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) = 1 := by
      linarith [sq_eq_zero_iff.mp
        (by linarith : (Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) - 1) ^ 2 = 0)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)]
  have hx0_pos : 0 < x.ofLp 0 := by
    rcases lt_trichotomy (x.ofLp 0) 0 with hlt | heq | hgt
    · rw [helicalTheta_of_neg hlt] at hth
      have harc := Real.neg_pi_div_two_lt_arctan (x.ofLp 1 / x.ofLp 0)
      have hdiv : -(1 / 4 : ℝ) < Real.arctan (x.ofLp 1 / x.ofLp 0) / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
      linarith
    · rw [heq] at hrad hth
      rcases lt_trichotomy (x.ofLp 1) 0 with h1lt | h1eq | h1gt
      · rw [helicalTheta_zero_of_neg h1lt] at hth; norm_num at hth
      · rw [h1eq] at hrad; norm_num at hrad
      · rw [helicalTheta_zero_of_pos h1gt] at hth; norm_num at hth
    · exact hgt
  rw [helicalTheta_of_pos hx0_pos] at hth
  have harc_zero : Real.arctan (x.ofLp 1 / x.ofLp 0) = 0 :=
    (div_eq_zero_iff.mp hth).resolve_right (by positivity)
  have hx1 : x.ofLp 1 = 0 :=
    (div_eq_zero_iff.mp (Real.arctan_eq_zero_iff.mp harc_zero)).resolve_right hx0_pos.ne'
  have hx0 : x.ofLp 0 = 1 := by nlinarith
  ext i
  fin_cases i <;> simp [helicalOpt, hx0, hx1, hx2]

/-- `helicalOpt` is a global minimizer of `helicalValley` on `Set.univ`. -/
theorem isMinOn_helicalValley_univ : IsMinOn helicalValley Set.univ helicalOpt := fun x _ ↦ by
  change helicalValley helicalOpt ≤ helicalValley x
  rw [helicalValley_helicalOpt]; exact helicalValley_nonneg x

/-- Local `C^2` smoothness of `helicalValley` on the open right half-space `{x | 0 < x₀}`
containing the global minimizer `helicalOpt`. -/
theorem contDiffAt_helicalValley_of_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < x.ofLp 0) :
    ContDiffAt ℝ 2 helicalValley x := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    100 * (y.ofLp 2 - 10 * (Real.arctan (y.ofLp 1 / y.ofLp 0) / (2 * Real.pi))) ^ 2 +
      100 * (Real.sqrt ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) - 1) ^ 2 + (y.ofLp 2) ^ 2
  have heq : helicalValley =ᶠ[𝓝 x] g := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < y.ofLp 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [helicalValley_def, g, helicalTheta_of_pos hy]
  have htheta : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.arctan (y.ofLp 1 / y.ofLp 0) / (2 * Real.pi)) x :=
    ((contDiffAt_coord 1 x).div (contDiffAt_coord 0 x) hx.ne').arctan.div_const (2 * Real.pi)
  have hsqrt : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2)) x :=
    (((contDiffAt_coord 0 x).pow 2).add ((contDiffAt_coord 1 x).pow 2)).sqrt (by positivity)
  have hg : ContDiffAt ℝ 2 g x :=
    (((contDiffAt_const.mul
      (((contDiffAt_coord 2 x).sub (contDiffAt_const.mul htheta)).pow 2)).add
      (contDiffAt_const.mul ((hsqrt.sub contDiffAt_const).pow 2))).add
      ((contDiffAt_coord 2 x).pow 2))
  exact hg.congr_of_eventuallyEq heq

end HelicalValley

/-! ### 2. Wood Function (4D) -/

section Wood

/-- The 4D Wood test function `∑_{k=1}^6 f_k(x)` on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def woodFun (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  100 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 +
    (1 - x.ofLp 0) ^ 2 +
    90 * (x.ofLp 3 - (x.ofLp 2) ^ 2) ^ 2 +
    (1 - x.ofLp 2) ^ 2 +
    10 * (x.ofLp 1 + x.ofLp 3 - 2) ^ 2 +
    (1 / 10 : ℝ) * (x.ofLp 1 - x.ofLp 3) ^ 2

/-- Definitional unfolding of `woodFun`. -/
lemma woodFun_def (x : EuclideanSpace ℝ (Fin 4)) :
    woodFun x =
      100 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 + (1 - x.ofLp 0) ^ 2 +
        90 * (x.ofLp 3 - (x.ofLp 2) ^ 2) ^ 2 + (1 - x.ofLp 2) ^ 2 +
        10 * (x.ofLp 1 + x.ofLp 3 - 2) ^ 2 + (1 / 10 : ℝ) * (x.ofLp 1 - x.ofLp 3) ^ 2 := rfl

/-- Standard starting point `(-3, -1, -3, -1)` for the 4D Wood benchmark. -/
def woodStart : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-3, -1, -3, -1]

/-- Initial trust-region radius `R₀ = 1` for the Wood benchmark. -/
def woodR0 : ℝ := 1

/-- Convergence threshold `10⁻⁷` for the Wood benchmark. -/
noncomputable def woodThreshold : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Unique global minimizer `(1, 1, 1, 1)` of `woodFun`. -/
def woodOpt : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]

/-- `woodFun` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_woodFun : ContDiff ℝ ∞ woodFun := by
  have c0 := contDiff_coord (d := 4) (n := ∞) 0
  have c1 := contDiff_coord (d := 4) (n := ∞) 1
  have c2 := contDiff_coord (d := 4) (n := ∞) 2
  have c3 := contDiff_coord (d := 4) (n := ∞) 3
  exact ((((((contDiff_const.mul ((c1.sub (c0.pow 2)).pow 2)).add
    ((contDiff_const.sub c0).pow 2)).add
    (contDiff_const.mul ((c3.sub (c2.pow 2)).pow 2))).add
    ((contDiff_const.sub c2).pow 2)).add
    (contDiff_const.mul (((c1.add c3).sub contDiff_const).pow 2))).add
    (contDiff_const.mul ((c1.sub c3).pow 2)))

/-- `woodFun` is `C^2` smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_two_woodFun : ContDiff ℝ 2 woodFun := contDiff_woodFun.of_le (by simp)

/-- `woodFun` is everywhere nonnegative. -/
theorem woodFun_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ woodFun x := by
  rw [woodFun_def]; positivity

/-- The range of `woodFun` is bounded from below. -/
theorem bddBelow_range_woodFun : BddBelow (Set.range woodFun) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact woodFun_nonneg x⟩

/-- `woodFun` vanishes at `woodOpt = (1, 1, 1, 1)`. -/
@[simp, grind =]
theorem woodFun_woodOpt : woodFun woodOpt = 0 := by
  simp [woodFun_def, woodOpt]; norm_num

/-- `woodFun x = 0` if and only if `x = woodOpt`. -/
@[simp, grind =]
theorem woodFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    woodFun x = 0 ↔ x = woodOpt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ woodFun_woodOpt⟩
  rw [woodFun_def] at h
  have h1 : 0 ≤ (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - x.ofLp 0) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (x.ofLp 3 - (x.ofLp 2) ^ 2) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ (1 - x.ofLp 2) ^ 2 := sq_nonneg _
  have h5 : 0 ≤ (x.ofLp 1 + x.ofLp 3 - 2) ^ 2 := sq_nonneg _
  have h6 : 0 ≤ (x.ofLp 1 - x.ofLp 3) ^ 2 := sq_nonneg _
  have hx0 : x.ofLp 0 = 1 := by linarith [sq_eq_zero_iff.mp (by linarith : (1 - x.ofLp 0) ^ 2 = 0)]
  have hx1 : x.ofLp 1 = 1 := by
    nlinarith [sq_eq_zero_iff.mp (by linarith : (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 = 0)]
  have hx2 : x.ofLp 2 = 1 := by linarith [sq_eq_zero_iff.mp (by linarith : (1 - x.ofLp 2) ^ 2 = 0)]
  have hx3 : x.ofLp 3 = 1 := by
    nlinarith [sq_eq_zero_iff.mp (by linarith : (x.ofLp 3 - (x.ofLp 2) ^ 2) ^ 2 = 0)]
  ext i
  fin_cases i <;> simp [woodOpt, hx0, hx1, hx2, hx3]

/-- `woodOpt` is a global minimizer of `woodFun` on `Set.univ`. -/
theorem isMinOn_woodFun_univ : IsMinOn woodFun Set.univ woodOpt := fun x _ ↦ by
  change woodFun woodOpt ≤ woodFun x
  rw [woodFun_woodOpt]; exact woodFun_nonneg x

private lemma gradient_woodFun_three (z : EuclideanSpace ℝ (Fin 4)) :
    (gradient woodFun z).ofLp 3 =
      180 * (z.ofLp 3 - (z.ofLp 2) ^ 2) +
        20 * (z.ofLp 1 + z.ofLp 3 - 2) -
        (1 / 5 : ℝ) * (z.ofLp 1 - z.ofLp 3) := by
  refine gradient_apply_eq_of_hasDerivAt (differentiableAt_of_contDiff_two contDiff_two_woodFun z)
    3 ?_
  have hfun : (fun t : ℝ ↦ woodFun (z + t • EuclideanSpace.single 3 1)) = fun t ↦
      (100 * (z.ofLp 1 - (z.ofLp 0) ^ 2) ^ 2 + (1 - z.ofLp 0) ^ 2 + (1 - z.ofLp 2) ^ 2) +
        90 * ((z.ofLp 3 - (z.ofLp 2) ^ 2) + 1 * t) ^ 2 +
        10 * ((z.ofLp 1 + z.ofLp 3 - 2) + 1 * t) ^ 2 +
        (1 / 10 : ℝ) * ((z.ofLp 1 - z.ofLp 3) + (-1) * t) ^ 2 := by
    ext t
    have h30 : (0 : Fin 4) ≠ 3 := by decide
    have h31 : (1 : Fin 4) ≠ 3 := by decide
    have h32 : (2 : Fin 4) ≠ 3 := by decide
    simp only [woodFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h30, Pi.single_eq_of_ne h31, Pi.single_eq_of_ne h32]
    ring
  rw [hfun]
  have hd1 := (hasDerivAt_affine_pow_zero (z.ofLp 3 - (z.ofLp 2) ^ 2) 1 2).const_mul 90
  have hd2 := (hasDerivAt_affine_pow_zero (z.ofLp 1 + z.ofLp 3 - 2) 1 2).const_mul 10
  have hd3 := (hasDerivAt_affine_pow_zero (z.ofLp 1 - z.ofLp 3) (-1) 2).const_mul (1 / 10 : ℝ)
  exact ((((hasDerivAt_const (0 : ℝ) _).add hd1).add hd2).add hd3).congr_deriv (by ring)

/-- Exact constant mixed second partial derivative `(99 / 5 = 19.8)` of `woodFun` between the
second and fourth coordinates (`Fin 4` indices `1` and `3`) at every point. -/
theorem inner_gradHessian_woodFun_single_one_three (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪Optimization.gradHessian woodFun x (EuclideanSpace.single 1 1),
      EuclideanSpace.single 3 1⟫_ℝ = (99 : ℝ) / 5 := by
  refine inner_gradHessian_single_eq_of_hasDerivAt contDiff_two_woodFun x 1 3 ?_
  have hfun : (fun t : ℝ ↦ (gradient woodFun (x + t • EuclideanSpace.single 1 1)).ofLp 3) =
      fun t ↦
        (180 * (x.ofLp 3 - (x.ofLp 2) ^ 2) + 20 * (x.ofLp 1 + x.ofLp 3 - 2) -
          (1 / 5 : ℝ) * (x.ofLp 1 - x.ofLp 3)) + ((99 : ℝ) / 5) * t := by
    ext t
    rw [gradient_woodFun_three]
    have h12 : (2 : Fin 4) ≠ 1 := by decide
    have h13 : (3 : Fin 4) ≠ 1 := by decide
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
    ring
  rw [hfun]
  exact hasDerivAt_affine_zero _ ((99 : ℝ) / 5)

/-- Variable coupling of `woodFun` at the global minimizer `woodOpt`: the `(1, 3)` mixed second
derivative equals `99 / 5` (`19.8 ≠ 0`). -/
theorem inner_gradHessian_woodFun_woodOpt_single_one_three :
    ⟪Optimization.gradHessian woodFun woodOpt (EuclideanSpace.single 1 1),
      EuclideanSpace.single 3 1⟫_ℝ = (99 : ℝ) / 5 :=
  inner_gradHessian_woodFun_single_one_three woodOpt

/-- The `(1, 3)` mixed second derivative of `woodFun` at `woodOpt` is nonzero. -/
theorem inner_gradHessian_woodFun_woodOpt_single_one_three_ne_zero :
    ⟪Optimization.gradHessian woodFun woodOpt (EuclideanSpace.single 1 1),
      EuclideanSpace.single 3 1⟫_ℝ ≠ 0 := by
  rw [inner_gradHessian_woodFun_woodOpt_single_one_three]; norm_num

end Wood

/-! ### 3. Powell Singular Function (4D) -/

section PowellSingular

/-- The 4D Powell Singular test function
`(x₁ + 10 x₂)² + 5 (x₃ - x₄)² + (x₂ - 2 x₃)⁴ + 10 (x₁ - x₄)²` on `EuclideanSpace ℝ (Fin 4)`. -/
def powellSingularFun (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x.ofLp 0 + 10 * x.ofLp 1) ^ 2 + 5 * (x.ofLp 2 - x.ofLp 3) ^ 2 +
    (x.ofLp 1 - 2 * x.ofLp 2) ^ 4 + 10 * (x.ofLp 0 - x.ofLp 3) ^ 2

/-- Definitional unfolding of `powellSingularFun`. -/
lemma powellSingularFun_def (x : EuclideanSpace ℝ (Fin 4)) :
    powellSingularFun x =
      (x.ofLp 0 + 10 * x.ofLp 1) ^ 2 + 5 * (x.ofLp 2 - x.ofLp 3) ^ 2 +
        (x.ofLp 1 - 2 * x.ofLp 2) ^ 4 + 10 * (x.ofLp 0 - x.ofLp 3) ^ 2 := rfl

/-- Standard starting point `(-3, 1, 0, 1)` for the 4D Powell Singular benchmark. -/
def powellSingularStart : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-3, 1, 0, 1]

/-- Initial trust-region radius `R₀ = 1` for the Powell Singular benchmark. -/
def powellSingularR0 : ℝ := 1

/-- Convergence threshold `10⁻⁶` for the Powell Singular benchmark. -/
noncomputable def powellSingularThreshold : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Nonzero Hessian nullspace vector `(-10, 1, -10, -10)` of `powellSingularFun` at `0`. -/
def powellSingularNullVec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-10, 1, -10, -10]

/-- `powellSingularFun` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_powellSingularFun : ContDiff ℝ ∞ powellSingularFun := by
  have c0 := contDiff_coord (d := 4) (n := ∞) 0
  have c1 := contDiff_coord (d := 4) (n := ∞) 1
  have c2 := contDiff_coord (d := 4) (n := ∞) 2
  have c3 := contDiff_coord (d := 4) (n := ∞) 3
  exact (((((c0.add (contDiff_const.mul c1)).pow 2).add
    (contDiff_const.mul ((c2.sub c3).pow 2))).add
    ((c1.sub (contDiff_const.mul c2)).pow 4)).add
    (contDiff_const.mul ((c0.sub c3).pow 2)))

/-- `powellSingularFun` is `C^2` smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_two_powellSingularFun : ContDiff ℝ 2 powellSingularFun :=
  contDiff_powellSingularFun.of_le (by simp)

/-- `powellSingularFun` is everywhere nonnegative. -/
theorem powellSingularFun_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ powellSingularFun x := by
  rw [powellSingularFun_def]; positivity

/-- The range of `powellSingularFun` is bounded from below. -/
theorem bddBelow_range_powellSingularFun : BddBelow (Set.range powellSingularFun) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact powellSingularFun_nonneg x⟩

/-- `powellSingularFun` vanishes at the origin `0`. -/
@[simp, grind =]
theorem powellSingularFun_zero : powellSingularFun 0 = 0 := by
  simp [powellSingularFun_def]

/-- `powellSingularFun x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem powellSingularFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    powellSingularFun x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ powellSingularFun_zero⟩
  rw [powellSingularFun_def] at h
  have h1 : 0 ≤ (x.ofLp 0 + 10 * x.ofLp 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x.ofLp 2 - x.ofLp 3) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (x.ofLp 1 - 2 * x.ofLp 2) ^ 4 := by positivity
  have h4 : 0 ≤ (x.ofLp 0 - x.ofLp 3) ^ 2 := sq_nonneg _
  have e1 : x.ofLp 0 + 10 * x.ofLp 1 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (x.ofLp 0 + 10 * x.ofLp 1) ^ 2 = 0)
  have e2 : x.ofLp 2 - x.ofLp 3 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (x.ofLp 2 - x.ofLp 3) ^ 2 = 0)
  have e3 : x.ofLp 1 - 2 * x.ofLp 2 = 0 :=
    pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp (by linarith : (x.ofLp 1 - 2 * x.ofLp 2) ^ 4 = 0)
  have e4 : x.ofLp 0 - x.ofLp 3 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (x.ofLp 0 - x.ofLp 3) ^ 2 = 0)
  have hx0 : x.ofLp 0 = 0 := by linarith
  have hx1 : x.ofLp 1 = 0 := by linarith
  have hx2 : x.ofLp 2 = 0 := by linarith
  have hx3 : x.ofLp 3 = 0 := by linarith
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3]

/-- `0` is a global minimizer of `powellSingularFun` on `Set.univ`. -/
theorem isMinOn_powellSingularFun_univ : IsMinOn powellSingularFun Set.univ 0 := fun x _ ↦ by
  change powellSingularFun 0 ≤ powellSingularFun x
  rw [powellSingularFun_zero]; exact powellSingularFun_nonneg x

/-- `powellSingularNullVec` is nonzero. -/
theorem powellSingularNullVec_ne_zero : powellSingularNullVec ≠ 0 := fun h ↦ by
  have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
  simp [powellSingularNullVec] at h1

private lemma gradient_powellSingularFun_coords (z : EuclideanSpace ℝ (Fin 4)) :
    (gradient powellSingularFun z).ofLp 0 =
        2 * (z.ofLp 0 + 10 * z.ofLp 1) + 20 * (z.ofLp 0 - z.ofLp 3) ∧
      (gradient powellSingularFun z).ofLp 1 =
        20 * (z.ofLp 0 + 10 * z.ofLp 1) + 4 * (z.ofLp 1 - 2 * z.ofLp 2) ^ 3 ∧
      (gradient powellSingularFun z).ofLp 2 =
        10 * (z.ofLp 2 - z.ofLp 3) - 8 * (z.ofLp 1 - 2 * z.ofLp 2) ^ 3 ∧
      (gradient powellSingularFun z).ofLp 3 =
        -10 * (z.ofLp 2 - z.ofLp 3) - 20 * (z.ofLp 0 - z.ofLp 3) := by
  have hdiff := differentiableAt_of_contDiff_two contDiff_two_powellSingularFun z
  have h01 : (1 : Fin 4) ≠ 0 := by decide
  have h02 : (2 : Fin 4) ≠ 0 := by decide
  have h03 : (3 : Fin 4) ≠ 0 := by decide
  have h12 : (2 : Fin 4) ≠ 1 := by decide
  have h13 : (3 : Fin 4) ≠ 1 := by decide
  have h23 : (3 : Fin 4) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine gradient_apply_eq_of_hasDerivAt hdiff 0 ?_
    have hf : (fun t : ℝ ↦ powellSingularFun (z + t • EuclideanSpace.single 0 1)) = fun t ↦
        (5 * (z.ofLp 2 - z.ofLp 3) ^ 2 + (z.ofLp 1 - 2 * z.ofLp 2) ^ 4) +
          ((z.ofLp 0 + 10 * z.ofLp 1) + 1 * t) ^ 2 +
          10 * ((z.ofLp 0 - z.ofLp 3) + 1 * t) ^ 2 := by
      ext t
      simp only [powellSingularFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
        Pi.single_eq_of_ne h03]; ring
    rw [hf]
    exact (((hasDerivAt_const (0 : ℝ) _).add
      (hasDerivAt_affine_pow_zero (z.ofLp 0 + 10 * z.ofLp 1) 1 2)).add
      ((hasDerivAt_affine_pow_zero (z.ofLp 0 - z.ofLp 3) 1 2).const_mul 10)).congr_deriv (by ring)
  · refine gradient_apply_eq_of_hasDerivAt hdiff 1 ?_
    have hf : (fun t : ℝ ↦ powellSingularFun (z + t • EuclideanSpace.single 1 1)) = fun t ↦
        (5 * (z.ofLp 2 - z.ofLp 3) ^ 2 + 10 * (z.ofLp 0 - z.ofLp 3) ^ 2) +
          ((z.ofLp 0 + 10 * z.ofLp 1) + 10 * t) ^ 2 +
          ((z.ofLp 1 - 2 * z.ofLp 2) + 1 * t) ^ 4 := by
      ext t
      simp only [powellSingularFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12,
        Pi.single_eq_of_ne h13]; ring
    rw [hf]
    exact (((hasDerivAt_const (0 : ℝ) _).add
      (hasDerivAt_affine_pow_zero (z.ofLp 0 + 10 * z.ofLp 1) 10 2)).add
      (hasDerivAt_affine_pow_zero (z.ofLp 1 - 2 * z.ofLp 2) 1 4)).congr_deriv (by ring)
  · refine gradient_apply_eq_of_hasDerivAt hdiff 2 ?_
    have hf : (fun t : ℝ ↦ powellSingularFun (z + t • EuclideanSpace.single 2 1)) = fun t ↦
        ((z.ofLp 0 + 10 * z.ofLp 1) ^ 2 + 10 * (z.ofLp 0 - z.ofLp 3) ^ 2) +
          5 * ((z.ofLp 2 - z.ofLp 3) + 1 * t) ^ 2 +
          ((z.ofLp 1 - 2 * z.ofLp 2) + (-2) * t) ^ 4 := by
      ext t
      simp only [powellSingularFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
        Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23]; ring
    rw [hf]
    exact (((hasDerivAt_const (0 : ℝ) _).add
      ((hasDerivAt_affine_pow_zero (z.ofLp 2 - z.ofLp 3) 1 2).const_mul 5)).add
      (hasDerivAt_affine_pow_zero (z.ofLp 1 - 2 * z.ofLp 2) (-2) 4)).congr_deriv (by ring)
  · refine gradient_apply_eq_of_hasDerivAt hdiff 3 ?_
    have hf : (fun t : ℝ ↦ powellSingularFun (z + t • EuclideanSpace.single 3 1)) = fun t ↦
        ((z.ofLp 0 + 10 * z.ofLp 1) ^ 2 + (z.ofLp 1 - 2 * z.ofLp 2) ^ 4) +
          5 * ((z.ofLp 2 - z.ofLp 3) + (-1) * t) ^ 2 +
          10 * ((z.ofLp 0 - z.ofLp 3) + (-1) * t) ^ 2 := by
      ext t
      simp only [powellSingularFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne h03.symm,
        Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm]; ring
    rw [hf]
    exact (((hasDerivAt_const (0 : ℝ) _).add
      ((hasDerivAt_affine_pow_zero (z.ofLp 2 - z.ofLp 3) (-1) 2).const_mul 5)).add
      ((hasDerivAt_affine_pow_zero (z.ofLp 0 - z.ofLp 3) (-1) 2).const_mul 10)).congr_deriv
      (by ring)

/-- Hessian singularity at the global minimizer `0`: `powellSingularNullVec` lies in the kernel of
`Optimization.gradHessian powellSingularFun 0`. -/
theorem gradHessian_powellSingularFun_zero_nullVec :
    Optimization.gradHessian powellSingularFun 0 powellSingularNullVec = 0 := by
  ext j
  fin_cases j
  · change (Optimization.gradHessian powellSingularFun 0 powellSingularNullVec).ofLp 0 = 0
    refine gradHessian_apply_eq_of_hasDerivAt contDiff_two_powellSingularFun 0
      powellSingularNullVec 0 ?_
    have hfun : (fun t : ℝ ↦ (gradient powellSingularFun (0 + t • powellSingularNullVec)).ofLp 0) =
        fun _ ↦ 0 := by
      ext t; rw [(gradient_powellSingularFun_coords (0 + t • powellSingularNullVec)).1]
      simp [powellSingularNullVec]; ring
    rw [hfun]; exact hasDerivAt_const 0 0
  · change (Optimization.gradHessian powellSingularFun 0 powellSingularNullVec).ofLp 1 = 0
    refine gradHessian_apply_eq_of_hasDerivAt contDiff_two_powellSingularFun 0
      powellSingularNullVec 1 ?_
    have hfun : (fun t : ℝ ↦ (gradient powellSingularFun (0 + t • powellSingularNullVec)).ofLp 1) =
        fun t ↦ 4 * (0 + 21 * t) ^ 3 := by
      ext t; rw [(gradient_powellSingularFun_coords (0 + t • powellSingularNullVec)).2.1]
      simp [powellSingularNullVec]; ring
    rw [hfun]
    exact ((hasDerivAt_affine_pow_zero 0 21 3).const_mul 4).congr_deriv (by norm_num)
  · change (Optimization.gradHessian powellSingularFun 0 powellSingularNullVec).ofLp 2 = 0
    refine gradHessian_apply_eq_of_hasDerivAt contDiff_two_powellSingularFun 0
      powellSingularNullVec 2 ?_
    have hfun : (fun t : ℝ ↦ (gradient powellSingularFun (0 + t • powellSingularNullVec)).ofLp 2) =
        fun t ↦ (-8 : ℝ) * (0 + 21 * t) ^ 3 := by
      ext t; rw [(gradient_powellSingularFun_coords (0 + t • powellSingularNullVec)).2.2.1]
      simp [powellSingularNullVec]; ring
    rw [hfun]
    exact ((hasDerivAt_affine_pow_zero 0 21 3).const_mul (-8)).congr_deriv (by norm_num)
  · change (Optimization.gradHessian powellSingularFun 0 powellSingularNullVec).ofLp 3 = 0
    refine gradHessian_apply_eq_of_hasDerivAt contDiff_two_powellSingularFun 0
      powellSingularNullVec 3 ?_
    have hfun : (fun t : ℝ ↦ (gradient powellSingularFun (0 + t • powellSingularNullVec)).ofLp 3) =
        fun _ ↦ 0 := by
      ext t; rw [(gradient_powellSingularFun_coords (0 + t • powellSingularNullVec)).2.2.2]
      simp [powellSingularNullVec]
    rw [hfun]; exact hasDerivAt_const 0 0

/-- The gradient Hessian of `powellSingularFun` at the global minimizer `0` is singular
(not injective). -/
theorem not_injective_gradHessian_powellSingularFun_zero :
    ¬ Function.Injective (Optimization.gradHessian powellSingularFun 0) := fun hinj ↦
  powellSingularNullVec_ne_zero <| hinj <| by
    rw [gradHessian_powellSingularFun_zero_nullVec, map_zero]

end PowellSingular

/-! ### 4. Extended Rosenbrock Function (8D) -/

section ExtendedRosenbrock

/-- The 8D Extended Rosenbrock test function
`∑_{k=0}^3 (100 (x_{2k+1} - x_{2k}²)² + (1 - x_{2k})²)` on `EuclideanSpace ℝ (Fin 8)`. -/
def extendedRosenbrockFun (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ k : Fin 4,
    (100 * (x.ofLp ⟨2 * k.val + 1, by omega⟩ - (x.ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 +
      (1 - x.ofLp ⟨2 * k.val, by omega⟩) ^ 2)

/-- Definitional unfolding of `extendedRosenbrockFun`. -/
lemma extendedRosenbrockFun_def (x : EuclideanSpace ℝ (Fin 8)) :
    extendedRosenbrockFun x =
      ∑ k : Fin 4,
        (100 * (x.ofLp ⟨2 * k.val + 1, by omega⟩ - (x.ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 +
          (1 - x.ofLp ⟨2 * k.val, by omega⟩) ^ 2) := rfl

/-- Standard starting point `(-1.2, 1, -1.2, 1, -1.2, 1, -1.2, 1)` for the 8D Extended Rosenbrock
benchmark. -/
noncomputable def rosenbrockStart : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![-(6 / 5 : ℝ), 1, -(6 / 5 : ℝ), 1, -(6 / 5 : ℝ), 1, -(6 / 5 : ℝ), 1]

/-- Initial trust-region radius `R₀ = 1/2` for the Extended Rosenbrock benchmark. -/
noncomputable def rosenbrockR0 : ℝ := 1 / 2

/-- Convergence threshold `10⁻⁷` for the Extended Rosenbrock benchmark. -/
noncomputable def rosenbrockThreshold : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Unique global minimizer `(1, 1, 1, 1, 1, 1, 1, 1)` of `extendedRosenbrockFun`. -/
def rosenbrockOpt : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun _ ↦ 1)

/-- `extendedRosenbrockFun` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 8)`. -/
theorem contDiff_extendedRosenbrockFun : ContDiff ℝ ∞ extendedRosenbrockFun :=
  ContDiff.sum fun k _ ↦
    (contDiff_const.mul
      (((contDiff_coord (d := 8) (n := ∞) ⟨2 * k.val + 1, by omega⟩).sub
        ((contDiff_coord (d := 8) (n := ∞) ⟨2 * k.val, by omega⟩).pow 2)).pow 2)).add
      ((contDiff_const.sub (contDiff_coord (d := 8) (n := ∞) ⟨2 * k.val, by omega⟩)).pow 2)

/-- `extendedRosenbrockFun` is `C^2` smooth on `EuclideanSpace ℝ (Fin 8)`. -/
theorem contDiff_two_extendedRosenbrockFun : ContDiff ℝ 2 extendedRosenbrockFun :=
  contDiff_extendedRosenbrockFun.of_le (by simp)

/-- `extendedRosenbrockFun` is everywhere nonnegative. -/
theorem extendedRosenbrockFun_nonneg (x : EuclideanSpace ℝ (Fin 8)) :
    0 ≤ extendedRosenbrockFun x := by
  rw [extendedRosenbrockFun_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The range of `extendedRosenbrockFun` is bounded from below. -/
theorem bddBelow_range_extendedRosenbrockFun : BddBelow (Set.range extendedRosenbrockFun) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact extendedRosenbrockFun_nonneg x⟩

/-- `extendedRosenbrockFun` vanishes at `rosenbrockOpt`. -/
@[simp, grind =]
theorem extendedRosenbrockFun_rosenbrockOpt : extendedRosenbrockFun rosenbrockOpt = 0 := by
  simp [extendedRosenbrockFun_def, rosenbrockOpt]

/-- `extendedRosenbrockFun x = 0` if and only if `x = rosenbrockOpt`. -/
@[simp, grind =]
theorem extendedRosenbrockFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 8)) :
    extendedRosenbrockFun x = 0 ↔ x = rosenbrockOpt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ extendedRosenbrockFun_rosenbrockOpt⟩
  rw [extendedRosenbrockFun_def] at h
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp h
  have hpair : ∀ k : Fin 4,
      x.ofLp ⟨2 * k.val, by omega⟩ = 1 ∧ x.ofLp ⟨2 * k.val + 1, by omega⟩ = 1 := by
    intro k
    have hk := hsum k (Finset.mem_univ k)
    have hs1 : 0 ≤ (x.ofLp ⟨2 * k.val + 1, by omega⟩ -
      (x.ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (1 - x.ofLp ⟨2 * k.val, by omega⟩) ^ 2 := sq_nonneg _
    have heven : x.ofLp ⟨2 * k.val, by omega⟩ = 1 := by
      linarith [sq_eq_zero_iff.mp (by linarith : (1 - x.ofLp ⟨2 * k.val, by omega⟩) ^ 2 = 0)]
    have hodd : x.ofLp ⟨2 * k.val + 1, by omega⟩ = 1 := by
      nlinarith [sq_eq_zero_iff.mp (by linarith :
        (x.ofLp ⟨2 * k.val + 1, by omega⟩ - (x.ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 = 0)]
    exact ⟨heven, hodd⟩
  ext i
  fin_cases i
  · exact (hpair 0).1
  · exact (hpair 0).2
  · exact (hpair 1).1
  · exact (hpair 1).2
  · exact (hpair 2).1
  · exact (hpair 2).2
  · exact (hpair 3).1
  · exact (hpair 3).2

/-- `rosenbrockOpt` is a global minimizer of `extendedRosenbrockFun` on `Set.univ`. -/
theorem isMinOn_extendedRosenbrockFun_univ :
    IsMinOn extendedRosenbrockFun Set.univ rosenbrockOpt := fun x _ ↦ by
  change extendedRosenbrockFun rosenbrockOpt ≤ extendedRosenbrockFun x
  rw [extendedRosenbrockFun_rosenbrockOpt]; exact extendedRosenbrockFun_nonneg x

private lemma gradient_extendedRosenbrockFun_one (z : EuclideanSpace ℝ (Fin 8)) :
    (gradient extendedRosenbrockFun z).ofLp 1 = 200 * (z.ofLp 1 - (z.ofLp 0) ^ 2) := by
  refine gradient_apply_eq_of_hasDerivAt
    (differentiableAt_of_contDiff_two contDiff_two_extendedRosenbrockFun z) 1 ?_
  let gterm : Fin 4 → ℝ := fun k ↦
    100 * (z.ofLp ⟨2 * k.val + 1, by omega⟩ - (z.ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 +
      (1 - z.ofLp ⟨2 * k.val, by omega⟩) ^ 2
  let rest : ℝ := ∑ k ∈ Finset.univ.erase (0 : Fin 4), gterm k
  have hfun : (fun t : ℝ ↦ extendedRosenbrockFun (z + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (rest + (1 - z.ofLp 0) ^ 2) + 100 * ((z.ofLp 1 - (z.ofLp 0) ^ 2) + 1 * t) ^ 2 := by
    ext t
    rw [extendedRosenbrockFun_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    have herase : (∑ k ∈ Finset.univ.erase (0 : Fin 4),
        (100 * ((z + t • EuclideanSpace.single 1 1).ofLp ⟨2 * k.val + 1, by omega⟩ -
          ((z + t • EuclideanSpace.single 1 1).ofLp ⟨2 * k.val, by omega⟩) ^ 2) ^ 2 +
          (1 - (z + t • EuclideanSpace.single 1 1).ofLp ⟨2 * k.val, by omega⟩) ^ 2)) = rest := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hkv : k.val ≠ 0 := fun hv ↦ hk0 (Fin.ext hv)
      have hne_even : (⟨2 * k.val, by omega⟩ : Fin 8) ≠ 1 := fun h ↦ by
        have hv := congr_arg Fin.val h; simp at hv
      have hne_odd : (⟨2 * k.val + 1, by omega⟩ : Fin 8) ≠ 1 := fun h ↦ by
        have hv := congr_arg Fin.val h; simp at hv; omega
      simp [gterm, hne_even, hne_odd]
    rw [herase]
    have h0_eq : (⟨2 * (0 : Fin 4).val, by omega⟩ : Fin 8) = 0 := rfl
    have h1_eq : (⟨2 * (0 : Fin 4).val + 1, by omega⟩ : Fin 8) = 1 := rfl
    have h01 : (0 : Fin 8) ≠ 1 := by decide
    simp only [h0_eq, h1_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h01]
    ring
  rw [hfun]
  exact ((hasDerivAt_const (0 : ℝ) (rest + (1 - z.ofLp 0) ^ 2)).add
    ((hasDerivAt_affine_pow_zero (z.ofLp 1 - (z.ofLp 0) ^ 2) 1 2).const_mul 100)).congr_deriv
    (by ring)

/-- Nonzero within-pair mixed second partial derivative (`-400`) of `extendedRosenbrockFun` at
`rosenbrockOpt` between coordinates `0` and `1`. -/
theorem inner_gradHessian_extendedRosenbrockFun_rosenbrockOpt_single_zero_one :
    ⟪Optimization.gradHessian extendedRosenbrockFun rosenbrockOpt (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ = -400 := by
  refine inner_gradHessian_single_eq_of_hasDerivAt contDiff_two_extendedRosenbrockFun
    rosenbrockOpt 0 1 ?_
  have hfun : (fun t : ℝ ↦
      (gradient extendedRosenbrockFun (rosenbrockOpt + t • EuclideanSpace.single 0 1)).ofLp 1) =
      fun t ↦ (0 + (-400) * t) + (-200) * (0 + 1 * t) ^ 2 := by
    ext t
    rw [gradient_extendedRosenbrockFun_one]
    have h10 : (1 : Fin 8) ≠ 0 := by decide
    simp only [rosenbrockOpt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h10]
    ring
  rw [hfun]
  exact ((hasDerivAt_affine_zero 0 (-400)).add
    ((hasDerivAt_affine_pow_zero 0 1 2).const_mul (-200))).congr_deriv (by norm_num)

/-- The `(0, 1)` mixed second derivative of `extendedRosenbrockFun` at `rosenbrockOpt` is
nonzero. -/
theorem inner_gradHessian_extendedRosenbrockFun_rosenbrockOpt_single_zero_one_ne_zero :
    ⟪Optimization.gradHessian extendedRosenbrockFun rosenbrockOpt (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ ≠ 0 := by
  rw [inner_gradHessian_extendedRosenbrockFun_rosenbrockOpt_single_zero_one]; norm_num

end ExtendedRosenbrock

/-! ### 5. Arwhead Function (20D) -/

section Arwhead

/-- The 20D Arwhead test function `∑_{k=0}^{18} ((x_k² + x₁₉²)² - 4 x_k + 3)` on
`EuclideanSpace ℝ (Fin 20)`. -/
def arwheadFun (x : EuclideanSpace ℝ (Fin 20)) : ℝ :=
  ∑ k : Fin 19,
    (((x.ofLp ⟨k.val, by omega⟩) ^ 2 + (x.ofLp ⟨19, by decide⟩) ^ 2) ^ 2 -
      4 * x.ofLp ⟨k.val, by omega⟩ + 3)

/-- Definitional unfolding of `arwheadFun`. -/
lemma arwheadFun_def (x : EuclideanSpace ℝ (Fin 20)) :
    arwheadFun x =
      ∑ k : Fin 19,
        (((x.ofLp ⟨k.val, by omega⟩) ^ 2 + (x.ofLp ⟨19, by decide⟩) ^ 2) ^ 2 -
          4 * x.ofLp ⟨k.val, by omega⟩ + 3) := rfl

/-- Standard starting point `(1, ..., 1, 0)` for the 20D Arwhead benchmark. -/
def arwheadStart : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 (fun i : Fin 20 ↦ if i.val < 19 then 1 else 0)

/-- Initial trust-region radius `R₀ = 1/2` for the Arwhead benchmark. -/
noncomputable def arwheadR0 : ℝ := 1 / 2

/-- Convergence threshold `10⁻⁷` for the Arwhead benchmark. -/
noncomputable def arwheadThreshold : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Unique global minimizer `(1, ..., 1, 0)` of `arwheadFun`. -/
def arwheadOpt : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 (fun i : Fin 20 ↦ if i.val < 19 then 1 else 0)

/-- `arwheadFun` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 20)`. -/
theorem contDiff_arwheadFun : ContDiff ℝ ∞ arwheadFun :=
  ContDiff.sum fun k _ ↦
    (((((contDiff_coord (d := 20) (n := ∞) ⟨k.val, by omega⟩).pow 2).add
      ((contDiff_coord (d := 20) (n := ∞) ⟨19, by decide⟩).pow 2)).pow 2).sub
      (contDiff_const.mul (contDiff_coord (d := 20) (n := ∞) ⟨k.val, by omega⟩))).add
      contDiff_const

/-- `arwheadFun` is `C^2` smooth on `EuclideanSpace ℝ (Fin 20)`. -/
theorem contDiff_two_arwheadFun : ContDiff ℝ 2 arwheadFun :=
  contDiff_arwheadFun.of_le (by simp)

private lemma arwhead_term_sos (u v : ℝ) :
    (u ^ 2 + v ^ 2) ^ 2 - 4 * u + 3 =
      (u - 1) ^ 2 * ((u + 1) ^ 2 + 2) + 2 * u ^ 2 * v ^ 2 + v ^ 4 := by ring

/-- `arwheadFun` is everywhere nonnegative. -/
theorem arwheadFun_nonneg (x : EuclideanSpace ℝ (Fin 20)) : 0 ≤ arwheadFun x := by
  rw [arwheadFun_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [arwhead_term_sos]; positivity

/-- The range of `arwheadFun` is bounded from below. -/
theorem bddBelow_range_arwheadFun : BddBelow (Set.range arwheadFun) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact arwheadFun_nonneg x⟩

/-- `arwheadFun` vanishes at `arwheadOpt = (1, ..., 1, 0)`. -/
@[simp, grind =]
theorem arwheadFun_arwheadOpt : arwheadFun arwheadOpt = 0 := by
  rw [arwheadFun_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : k.val < 19 := k.isLt
  simp [arwheadOpt, hk]; ring

/-- `arwheadFun x = 0` if and only if `x = arwheadOpt`. -/
@[simp, grind =]
theorem arwheadFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 20)) :
    arwheadFun x = 0 ↔ x = arwheadOpt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arwheadFun_arwheadOpt⟩
  rw [arwheadFun_def] at h
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    rw [arwhead_term_sos]; positivity).mp h
  have hkv : ∀ k : Fin 19, x.ofLp ⟨k.val, by omega⟩ = 1 ∧ x.ofLp 19 = 0 := by
    intro k
    have hk := hsum k (Finset.mem_univ k)
    rw [arwhead_term_sos] at hk
    set u := x.ofLp ⟨k.val, by omega⟩
    set v := x.ofLp ⟨19, by decide⟩
    have hp1 : 0 ≤ (u - 1) ^ 2 * (u + 1) ^ 2 := by positivity
    have hp2 : 0 ≤ (u - 1) ^ 2 := sq_nonneg _
    have hp3 : 0 ≤ 2 * u ^ 2 * v ^ 2 := by positivity
    have hp4 : 0 ≤ v ^ 4 := by positivity
    have hu : (u - 1) ^ 2 = 0 := by linarith
    have hv : v ^ 4 = 0 := by linarith
    exact ⟨by linarith [sq_eq_zero_iff.mp hu],
      pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp hv⟩
  ext i
  by_cases hi : i.val < 19
  · simpa [arwheadOpt, hi] using (hkv ⟨i.val, hi⟩).1
  · have hi19 : i = 19 := Fin.ext (by have := i.isLt; change i.val = 19; omega)
    subst hi19
    simpa [arwheadOpt] using (hkv 0).2

/-- `arwheadOpt` is a global minimizer of `arwheadFun` on `Set.univ`. -/
theorem isMinOn_arwheadFun_univ : IsMinOn arwheadFun Set.univ arwheadOpt := fun x _ ↦ by
  change arwheadFun arwheadOpt ≤ arwheadFun x
  rw [arwheadFun_arwheadOpt]; exact arwheadFun_nonneg x

private lemma gradient_arwheadFun_of_lt (z : EuclideanSpace ℝ (Fin 20)) (j : Fin 20)
    (hj : j.val < 19) :
    (gradient arwheadFun z).ofLp j =
      4 * z.ofLp j * ((z.ofLp j) ^ 2 + (z.ofLp 19) ^ 2) - 4 := by
  refine gradient_apply_eq_of_hasDerivAt
    (differentiableAt_of_contDiff_two contDiff_two_arwheadFun z) j ?_
  let j19 : Fin 19 := ⟨j.val, hj⟩
  let gterm : Fin 19 → ℝ := fun k ↦
    ((z.ofLp ⟨k.val, by omega⟩) ^ 2 + (z.ofLp 19) ^ 2) ^ 2 - 4 * z.ofLp ⟨k.val, by omega⟩ + 3
  let rest : ℝ := ∑ k ∈ Finset.univ.erase j19, gterm k
  have hj_ne19 : (19 : Fin 20) ≠ j := fun h ↦ by subst h; simp at hj
  have hmk19 : (⟨19, by decide⟩ : Fin 20) = 19 := rfl
  have hfun : (fun t : ℝ ↦ arwheadFun (z + t • EuclideanSpace.single j 1)) = fun t ↦
      (rest + 3) + (((z.ofLp j + 1 * t) ^ 2 + (z.ofLp 19) ^ 2) ^ 2 - 4 * (z.ofLp j + 1 * t)) := by
    ext t
    rw [arwheadFun_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j19)]
    have herase : (∑ k ∈ Finset.univ.erase j19,
        ((((z + t • EuclideanSpace.single j 1).ofLp ⟨k.val, by omega⟩) ^ 2 +
          ((z + t • EuclideanSpace.single j 1).ofLp ⟨19, by decide⟩) ^ 2) ^ 2 -
          4 * (z + t • EuclideanSpace.single j 1).ofLp ⟨k.val, by omega⟩ + 3)) = rest := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ j19 := (Finset.mem_erase.mp hk).1
      have hkne' : (⟨k.val, by omega⟩ : Fin 20) ≠ j := fun heq ↦
        hkne (Fin.ext (by simpa [j19] using congr_arg Fin.val heq))
      rw [hmk19]
      simp only [gterm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
        Pi.single_eq_of_ne hkne', Pi.single_eq_of_ne hj_ne19, mul_zero, add_zero]
    rw [herase, hmk19]
    have hj_eq : (⟨j19.val, by omega⟩ : Fin 20) = j := Fin.ext rfl
    simp only [hj_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne hj_ne19]
    ring
  rw [hfun]
  have hd_inner : HasDerivAt
      (fun t : ℝ ↦ (z.ofLp j + 1 * t) ^ 2 + (z.ofLp 19) ^ 2) (2 * z.ofLp j) 0 :=
    ((hasDerivAt_affine_pow_zero (z.ofLp j) 1 2).add_const ((z.ofLp 19) ^ 2)).congr_deriv (by ring)
  have hd_outer := hasDerivAt_comp_pow_zero hd_inner 2
  have hd_lin := (hasDerivAt_affine_zero (z.ofLp j) 1).const_mul 4
  exact ((hasDerivAt_const (0 : ℝ) (rest + 3)).add (hd_outer.sub hd_lin)).congr_deriv (by ring)

/-- Arrowhead Hessian sparsity of `arwheadFun`: all off-diagonal entries among the first `19`
coordinates (`i.val < 19`, `j.val < 19`, `i ≠ j`) vanish identically. -/
theorem inner_gradHessian_arwheadFun_single_eq_zero (x : EuclideanSpace ℝ (Fin 20))
    {i j : Fin 20} (hi : i.val < 19) (hj : j.val < 19) (hij : i ≠ j) :
    ⟪Optimization.gradHessian arwheadFun x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = 0 := by
  refine inner_gradHessian_single_eq_of_hasDerivAt contDiff_two_arwheadFun x i j ?_
  have hi19 : (19 : Fin 20) ≠ i := fun h ↦ by subst h; simp at hi
  have hfun : (fun t : ℝ ↦ (gradient arwheadFun (x + t • EuclideanSpace.single i 1)).ofLp j) =
      fun _ ↦ 4 * x.ofLp j * ((x.ofLp j) ^ 2 + (x.ofLp 19) ^ 2) - 4 := by
    ext t
    rw [gradient_arwheadFun_of_lt _ j hj]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hi19, mul_zero, add_zero]
  rw [hfun]
  exact hasDerivAt_const 0 _

/-- Arrowhead coupling of `arwheadFun` between coordinate `0` and the hub coordinate `19`:
the `(0, 19)` mixed second partial derivative equals `8 * x₀ * x₁₉`. -/
theorem inner_gradHessian_arwheadFun_single_zero_last (x : EuclideanSpace ℝ (Fin 20)) :
    ⟪Optimization.gradHessian arwheadFun x (EuclideanSpace.single 0 1),
      EuclideanSpace.single ⟨19, by decide⟩ 1⟫_ℝ =
        8 * x.ofLp 0 * x.ofLp ⟨19, by decide⟩ := by
  have hsym := Optimization.isSymmetric_gradHessian
    (contDiff_two_arwheadFun.contDiffAt (x := x)) (le_refl 2)
    (EuclideanSpace.single (0 : Fin 20) 1) (EuclideanSpace.single ⟨19, by decide⟩ 1)
  change ⟪Optimization.gradHessian arwheadFun x (EuclideanSpace.single 0 1),
      EuclideanSpace.single ⟨19, by decide⟩ 1⟫_ℝ =
    ⟪EuclideanSpace.single 0 1,
      Optimization.gradHessian arwheadFun x (EuclideanSpace.single ⟨19, by decide⟩ 1)⟫_ℝ at hsym
  rw [hsym, real_inner_comm]
  refine inner_gradHessian_single_eq_of_hasDerivAt contDiff_two_arwheadFun x
    ⟨19, by decide⟩ 0 ?_
  have h019 : (0 : Fin 20) ≠ 19 := by decide
  have hmk19 : (⟨19, by decide⟩ : Fin 20) = 19 := rfl
  have hfun : (fun t : ℝ ↦
      (gradient arwheadFun (x + t • EuclideanSpace.single ⟨19, by decide⟩ 1)).ofLp 0) =
      fun t ↦ (4 * (x.ofLp 0) ^ 3 - 4) + (4 * x.ofLp 0) * (x.ofLp 19 + 1 * t) ^ 2 := by
    ext t
    rw [gradient_arwheadFun_of_lt _ 0 (by decide), hmk19]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h019]
    ring
  rw [hfun, hmk19]
  exact ((hasDerivAt_const (0 : ℝ) (4 * (x.ofLp 0) ^ 3 - 4)).add
    ((hasDerivAt_affine_pow_zero (x.ofLp 19) 1 2).const_mul (4 * x.ofLp 0))).congr_deriv (by ring)

/-- When `x₀ ≠ 0` and `x₁₉ ≠ 0`, the `(0, 19)` mixed second derivative of `arwheadFun` is
nonzero. -/
theorem inner_gradHessian_arwheadFun_single_zero_last_ne_zero {x : EuclideanSpace ℝ (Fin 20)}
    (hx0 : x.ofLp 0 ≠ 0) (hx19 : x.ofLp ⟨19, by decide⟩ ≠ 0) :
    ⟪Optimization.gradHessian arwheadFun x (EuclideanSpace.single 0 1),
      EuclideanSpace.single ⟨19, by decide⟩ 1⟫_ℝ ≠ 0 := by
  rw [inner_gradHessian_arwheadFun_single_zero_last]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hx0) hx19

end Arwhead

/-! ### 6. Quartic Function (General `d` and 30D Specialization) -/

section Quartic

/-- The `d`-dimensional separable Quartic test function `∑_{k=0}^{d-1} (x_k - 1)⁴` on
`EuclideanSpace ℝ (Fin d)`. -/
def quarticFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, (x.ofLp k - 1) ^ 4

/-- Definitional unfolding of `quarticFun`. -/
lemma quarticFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quarticFun d x = ∑ k : Fin d, (x.ofLp k - 1) ^ 4 := rfl

/-- Unique global minimizer `(1, ..., 1)` of `quarticFun d`. -/
def quarticOpt (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)

/-- The 30D Quartic benchmark function `quarticFun 30`. -/
def quartic30Fun : EuclideanSpace ℝ (Fin 30) → ℝ := quarticFun 30

/-- Standard starting point `0 = (0, ..., 0)` for the 30D Quartic benchmark. -/
def quartic30Start : EuclideanSpace ℝ (Fin 30) := 0

/-- Initial trust-region radius `R₀ = 1/2` for the 30D Quartic benchmark. -/
noncomputable def quartic30R0 : ℝ := 1 / 2

/-- Convergence threshold `10⁻¹⁵` for the 30D Quartic benchmark. -/
noncomputable def quartic30Threshold : ℝ := (10 : ℝ) ^ (-15 : ℤ)

/-- `quarticFun d` is `C^∞` smooth for every dimension `d`. -/
theorem contDiff_quarticFun (d : ℕ) : ContDiff ℝ ∞ (quarticFun d) :=
  ContDiff.sum fun k _ ↦ ((contDiff_coord (d := d) (n := ∞) k).sub contDiff_const).pow 4

/-- `quarticFun d` is `C^2` smooth for every dimension `d`. -/
theorem contDiff_two_quarticFun (d : ℕ) : ContDiff ℝ 2 (quarticFun d) :=
  (contDiff_quarticFun d).of_le (by simp)

/-- `quartic30Fun` is `C^2` smooth on `EuclideanSpace ℝ (Fin 30)`. -/
theorem contDiff_two_quartic30Fun : ContDiff ℝ 2 quartic30Fun :=
  contDiff_two_quarticFun 30

/-- `quarticFun d` is everywhere nonnegative. -/
theorem quarticFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quarticFun d x := by
  rw [quarticFun_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The range of `quarticFun d` is bounded from below. -/
theorem bddBelow_range_quarticFun (d : ℕ) : BddBelow (Set.range (quarticFun d)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact quarticFun_nonneg d x⟩

/-- `quarticFun d` vanishes at `quarticOpt d`. -/
@[simp, grind =]
theorem quarticFun_quarticOpt (d : ℕ) : quarticFun d (quarticOpt d) = 0 := by
  simp [quarticFun_def, quarticOpt]

/-- `quarticFun d x = 0` if and only if `x = quarticOpt d`. -/
@[simp, grind =]
theorem quarticFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quarticFun d x = 0 ↔ x = quarticOpt d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quarticFun_quarticOpt d⟩
  rw [quarticFun_def] at h
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp h
  ext k
  have hk := pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp (hsum k (Finset.mem_univ k))
  simp only [quarticOpt, WithLp.ofLp_toLp]; linarith

/-- `quarticOpt d` is a global minimizer of `quarticFun d` on `Set.univ`. -/
theorem isMinOn_quarticFun_univ (d : ℕ) : IsMinOn (quarticFun d) Set.univ (quarticOpt d) :=
  fun x _ ↦ by
    change quarticFun d (quarticOpt d) ≤ quarticFun d x
    rw [quarticFun_quarticOpt]; exact quarticFun_nonneg d x

/-- Exact coordinate formula for the gradient of `quarticFun d`:
`(∇ (quarticFun d) x)_j = 4 (x_j - 1)³`. -/
theorem gradient_quarticFun_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (gradient (quarticFun d) x).ofLp j = 4 * (x.ofLp j - 1) ^ 3 := by
  refine gradient_apply_eq_of_hasDerivAt
    (differentiableAt_of_contDiff_two (contDiff_two_quarticFun d) x) j ?_
  let rest : ℝ := ∑ k ∈ Finset.univ.erase j, (x.ofLp k - 1) ^ 4
  have hfun : (fun t : ℝ ↦ quarticFun d (x + t • EuclideanSpace.single j 1)) =
      fun t ↦ rest + ((x.ofLp j - 1) + 1 * t) ^ 4 := by
    ext t
    rw [quarticFun_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase : (∑ k ∈ Finset.univ.erase j,
        ((x + t • EuclideanSpace.single j 1).ofLp k - 1) ^ 4) = rest :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [herase]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_eq_same]
    ring
  rw [hfun]
  exact ((hasDerivAt_const (0 : ℝ) rest).add
    (hasDerivAt_affine_pow_zero (x.ofLp j - 1) 1 4)).congr_deriv (by ring)

/-- Exact diagonal coordinate formula for the gradient Hessian of `quarticFun d`:
`(gradHessian (quarticFun d) x u)_j = 12 (x_j - 1)² u_j`. -/
theorem gradHessian_quarticFun_apply (d : ℕ) (x u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (Optimization.gradHessian (quarticFun d) x u).ofLp j =
      12 * (x.ofLp j - 1) ^ 2 * u.ofLp j := by
  refine gradHessian_apply_eq_of_hasDerivAt (contDiff_two_quarticFun d) x u j ?_
  have hfun : (fun t : ℝ ↦ (gradient (quarticFun d) (x + t • u)).ofLp j) =
      fun t ↦ 4 * ((x.ofLp j - 1) + u.ofLp j * t) ^ 3 := by
    ext t; rw [gradient_quarticFun_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  exact ((hasDerivAt_affine_pow_zero (x.ofLp j - 1) (u.ofLp j) 3).const_mul 4).congr_deriv
    (by ring)

/-- Complete coordinate uncoupling of `quarticFun d`: all off-diagonal Hessian entries vanish
for every `d`, `x`, and `i ≠ j`. -/
theorem inner_gradHessian_quarticFun_single_eq_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {i j : Fin d} (hij : i ≠ j) :
    ⟪Optimization.gradHessian (quarticFun d) x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [gradHessian_quarticFun_apply, hij.symm]

/-- Operator-norm bound `‖gradHessian (quarticFun d) x‖ ≤ 12 (‖c‖ + max R 0 + 1)²` on any closed
ball `Metric.closedBall c R`. -/
theorem norm_gradHessian_quarticFun_le_of_mem_closedBall (d : ℕ)
    {c x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hx : x ∈ Metric.closedBall c R) :
    ‖Optimization.gradHessian (quarticFun d) x‖ ≤ 12 * (‖c‖ + max R 0 + 1) ^ 2 := by
  let M : ℝ := ‖c‖ + max R 0 + 1
  have hM_nonneg : 0 ≤ M := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hcoord : ∀ j : Fin d, 12 * (x.ofLp j - 1) ^ 2 ≤ 12 * M ^ 2 := by
    intro j
    have hxj : |x.ofLp j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hx_norm : ‖x‖ ≤ ‖c‖ + max R 0 := by
      have hxc : ‖x - c‖ ≤ R := Metric.mem_closedBall.mp hx
      have htri : ‖x‖ ≤ ‖c‖ + ‖x - c‖ := norm_le_insert' x c
      linarith [le_max_left R 0]
    have habs : |x.ofLp j - 1| ≤ M := by
      have h1 : |x.ofLp j - 1| ≤ |x.ofLp j| + 1 := by simpa using abs_sub (x.ofLp j) (1 : ℝ)
      linarith
    have hsq : (x.ofLp j - 1) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nonneg])
    linarith
  have hnorm_sq : ‖Optimization.gradHessian (quarticFun d) x u‖ ^ 2 ≤
      (12 * M ^ 2 * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    change ((Optimization.gradHessian (quarticFun d) x u).ofLp j) ^ 2 ≤
      (12 * M ^ 2) ^ 2 * (u.ofLp j) ^ 2
    rw [gradHessian_quarticFun_apply, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hcoord j, sq_nonneg (x.ofLp j - 1)]
  nlinarith [norm_nonneg (Optimization.gradHessian (quarticFun d) x u),
    (by positivity : 0 ≤ 12 * M ^ 2 * ‖u‖)]

/-- Global Lipschitz continuity of `gradient (quarticFun d)` on every closed ball
`Metric.closedBall c R` with explicit constant `12 (‖c‖ + max R 0 + 1)²`. -/
theorem lipschitzOnWith_gradient_quarticFun_closedBall (d : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    LipschitzOnWith (⟨12 * (‖c‖ + max R 0 + 1) ^ 2, by positivity⟩ : NNReal)
      (gradient (quarticFun d)) (Metric.closedBall c R) := by
  refine (convex_closedBall c R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ differentiableAt_gradient_of_contDiff_two (contDiff_two_quarticFun d) x) ?_
  intro x hx
  change ‖fderiv ℝ (gradient (quarticFun d)) x‖ ≤ 12 * (‖c‖ + max R 0 + 1) ^ 2
  rw [← Optimization.gradHessian_def]
  exact norm_gradHessian_quarticFun_le_of_mem_closedBall d hx

/-- Existence of a Lipschitz constant for `gradient (quarticFun d)` on any closed ball. -/
theorem exists_lipschitzOnWith_gradient_quarticFun_closedBall (d : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (gradient (quarticFun d)) (Metric.closedBall c R) :=
  ⟨_, lipschitzOnWith_gradient_quarticFun_closedBall d c R⟩

end Quartic

/-! ### 7. Coupled Quartic Schematic Objective (2D) -/

section Fig2CoupledQuartic

/-- The `2 × 2` coupling matrix `A = [[1, 1/2], [1/2, 1]]` for the 2D schematic objective. -/
noncomputable def fig2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else (1 / 2 : ℝ)

/-- Definitional unfolding of `fig2Matrix`. -/
lemma fig2Matrix_def :
    fig2Matrix = Matrix.of fun i j ↦ if i = j then 1 else (1 / 2 : ℝ) := rfl

/-- Unique global minimizer `(1, 1)` of `fig2CoupledQuartic`. -/
def fig2Opt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Quadratic coupling residual `t(x) = xᵀ A x - 1ᵀ A 1` of the 2D schematic objective. -/
noncomputable def fig2QuadTerm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dotProduct x.ofLp (fig2Matrix.mulVec x.ofLp) -
    dotProduct fig2Opt.ofLp (fig2Matrix.mulVec fig2Opt.ofLp)

/-- Definitional unfolding of `fig2QuadTerm`. -/
lemma fig2QuadTerm_def (x : EuclideanSpace ℝ (Fin 2)) :
    fig2QuadTerm x =
      dotProduct x.ofLp (fig2Matrix.mulVec x.ofLp) -
        dotProduct fig2Opt.ofLp (fig2Matrix.mulVec fig2Opt.ofLp) := rfl

/-- Explicit polynomial expansion `t(x) = x₀² + x₀ x₁ + x₁² - 3` of `fig2QuadTerm`. -/
lemma fig2QuadTerm_eq (x : EuclideanSpace ℝ (Fin 2)) :
    fig2QuadTerm x = (x.ofLp 0) ^ 2 + x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 - 3 := by
  rw [fig2QuadTerm_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, fig2Matrix, Matrix.of_apply,
    fig2Opt, WithLp.ofLp_toLp]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h01.symm]; ring

/-- The 2D coupled quartic schematic objective `f(x) = ∑_{i=0}^1 (x_i - 1)⁴ + t(x)²` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fig2CoupledQuartic (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin 2, (x.ofLp i - 1) ^ 4) + (fig2QuadTerm x) ^ 2

/-- Definitional unfolding of `fig2CoupledQuartic`. -/
lemma fig2CoupledQuartic_def (x : EuclideanSpace ℝ (Fin 2)) :
    fig2CoupledQuartic x = (∑ i : Fin 2, (x.ofLp i - 1) ^ 4) + (fig2QuadTerm x) ^ 2 := rfl

/-- Explicit coordinate formula for `fig2CoupledQuartic`. -/
lemma fig2CoupledQuartic_eq (x : EuclideanSpace ℝ (Fin 2)) :
    fig2CoupledQuartic x =
      (x.ofLp 0 - 1) ^ 4 + (x.ofLp 1 - 1) ^ 4 +
        ((x.ofLp 0) ^ 2 + x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 - 3) ^ 2 := by
  rw [fig2CoupledQuartic_def, Fin.sum_univ_two, fig2QuadTerm_eq]

/-- `fig2CoupledQuartic` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_fig2CoupledQuartic : ContDiff ℝ ∞ fig2CoupledQuartic := by
  have heq : fig2CoupledQuartic = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x.ofLp 0 - 1) ^ 4 + (x.ofLp 1 - 1) ^ 4 +
        ((x.ofLp 0) ^ 2 + x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 - 3) ^ 2 :=
    funext fig2CoupledQuartic_eq
  rw [heq]
  have c0 := contDiff_coord (d := 2) (n := ∞) 0
  have c1 := contDiff_coord (d := 2) (n := ∞) 1
  exact ((((c0.sub contDiff_const).pow 4).add ((c1.sub contDiff_const).pow 4)).add
    (((((c0.pow 2).add (c0.mul c1)).add (c1.pow 2)).sub contDiff_const).pow 2))

/-- `fig2CoupledQuartic` is `C^2` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_two_fig2CoupledQuartic : ContDiff ℝ 2 fig2CoupledQuartic :=
  contDiff_fig2CoupledQuartic.of_le (by simp)

/-- `fig2CoupledQuartic` is everywhere nonnegative. -/
theorem fig2CoupledQuartic_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fig2CoupledQuartic x := by
  rw [fig2CoupledQuartic_eq]; positivity

/-- The range of `fig2CoupledQuartic` is bounded from below. -/
theorem bddBelow_range_fig2CoupledQuartic : BddBelow (Set.range fig2CoupledQuartic) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact fig2CoupledQuartic_nonneg x⟩

/-- `fig2CoupledQuartic` vanishes at `fig2Opt = (1, 1)`. -/
@[simp, grind =]
theorem fig2CoupledQuartic_fig2Opt : fig2CoupledQuartic fig2Opt = 0 := by
  rw [fig2CoupledQuartic_eq]; simp [fig2Opt]; norm_num

/-- `fig2CoupledQuartic x = 0` if and only if `x = fig2Opt`. -/
@[simp, grind =]
theorem fig2CoupledQuartic_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    fig2CoupledQuartic x = 0 ↔ x = fig2Opt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fig2CoupledQuartic_fig2Opt⟩
  rw [fig2CoupledQuartic_eq] at h
  have h0 : 0 ≤ (x.ofLp 0 - 1) ^ 4 := by positivity
  have h1 : 0 ≤ (x.ofLp 1 - 1) ^ 4 := by positivity
  have h2 : 0 ≤ ((x.ofLp 0) ^ 2 + x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 - 3) ^ 2 := sq_nonneg _
  have hx0 : x.ofLp 0 = 1 := by
    linarith [pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp
      (by linarith : (x.ofLp 0 - 1) ^ 4 = 0)]
  have hx1 : x.ofLp 1 = 1 := by
    linarith [pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp
      (by linarith : (x.ofLp 1 - 1) ^ 4 = 0)]
  ext i
  fin_cases i <;> simp [fig2Opt, hx0, hx1]

/-- `fig2Opt` is a global minimizer of `fig2CoupledQuartic` on `Set.univ`. -/
theorem isMinOn_fig2CoupledQuartic_univ : IsMinOn fig2CoupledQuartic Set.univ fig2Opt :=
  fun x _ ↦ by
    change fig2CoupledQuartic fig2Opt ≤ fig2CoupledQuartic x
    rw [fig2CoupledQuartic_fig2Opt]; exact fig2CoupledQuartic_nonneg x

private lemma gradient_fig2CoupledQuartic_one (z : EuclideanSpace ℝ (Fin 2)) :
    (gradient fig2CoupledQuartic z).ofLp 1 =
      4 * (z.ofLp 1 - 1) ^ 3 +
        2 * ((z.ofLp 0) ^ 2 + z.ofLp 0 * z.ofLp 1 + (z.ofLp 1) ^ 2 - 3) *
          (z.ofLp 0 + 2 * z.ofLp 1) := by
  refine gradient_apply_eq_of_hasDerivAt
    (differentiableAt_of_contDiff_two contDiff_two_fig2CoupledQuartic z) 1 ?_
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfun : (fun t : ℝ ↦ fig2CoupledQuartic (z + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (z.ofLp 0 - 1) ^ 4 + ((z.ofLp 1 - 1) + 1 * t) ^ 4 +
        (((z.ofLp 0) ^ 2 - 3 + z.ofLp 0 * (z.ofLp 1 + 1 * t)) + (z.ofLp 1 + 1 * t) ^ 2) ^ 2 := by
    ext t; rw [fig2CoupledQuartic_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h01]; ring
  rw [hfun]
  have hd_l : HasDerivAt
      (fun t : ℝ ↦ (z.ofLp 0) ^ 2 - 3 + z.ofLp 0 * (z.ofLp 1 + 1 * t)) (z.ofLp 0) 0 :=
    (((hasDerivAt_affine_zero (z.ofLp 1) 1).const_mul (z.ofLp 0)).const_add
      ((z.ofLp 0) ^ 2 - 3)).congr_deriv (by ring)
  have hd_q : HasDerivAt
      (fun t : ℝ ↦ ((z.ofLp 0) ^ 2 - 3 + z.ofLp 0 * (z.ofLp 1 + 1 * t)) +
        (z.ofLp 1 + 1 * t) ^ 2)
      (z.ofLp 0 + 2 * z.ofLp 1) 0 :=
    (hd_l.add (hasDerivAt_affine_pow_zero (z.ofLp 1) 1 2)).congr_deriv (by ring)
  exact (((hasDerivAt_const (0 : ℝ) ((z.ofLp 0 - 1) ^ 4)).add
    (hasDerivAt_affine_pow_zero (z.ofLp 1 - 1) 1 4)).add
    (hasDerivAt_comp_pow_zero hd_q 2)).congr_deriv (by ring)

/-- Nonzero mixed second partial derivative (`18`) of `fig2CoupledQuartic` at `fig2Opt = (1, 1)`
between coordinates `0` and `1`. -/
theorem inner_gradHessian_fig2CoupledQuartic_fig2Opt_single_zero_one :
    ⟪Optimization.gradHessian fig2CoupledQuartic fig2Opt (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ = 18 := by
  refine inner_gradHessian_single_eq_of_hasDerivAt contDiff_two_fig2CoupledQuartic
    fig2Opt 0 1 ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfun : (fun t : ℝ ↦
      (gradient fig2CoupledQuartic (fig2Opt + t • EuclideanSpace.single 0 1)).ofLp 1) =
      fun t ↦ (0 + 18 * t) + 12 * (0 + 1 * t) ^ 2 + 2 * (0 + 1 * t) ^ 3 := by
    ext t; rw [gradient_fig2CoupledQuartic_one]
    simp only [fig2Opt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, Pi.single_eq_of_ne h10]; ring
  rw [hfun]
  exact (((hasDerivAt_affine_zero 0 18).add
    ((hasDerivAt_affine_pow_zero 0 1 2).const_mul 12)).add
    ((hasDerivAt_affine_pow_zero 0 1 3).const_mul 2)).congr_deriv (by norm_num)

/-- The `(0, 1)` mixed second derivative of `fig2CoupledQuartic` at `fig2Opt` is nonzero. -/
theorem inner_gradHessian_fig2CoupledQuartic_fig2Opt_single_zero_one_ne_zero :
    ⟪Optimization.gradHessian fig2CoupledQuartic fig2Opt (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ ≠ 0 := by
  rw [inner_gradHessian_fig2CoupledQuartic_fig2Opt_single_zero_one]; norm_num

end Fig2CoupledQuartic

end Papers.arxiv_2606_20498
