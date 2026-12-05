module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635 (v1), https://arxiv.org/abs/2605.29635.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_29635.Algorithms

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Joint Intended-Domain Non-Vacuity Witness (`arXiv:2605.29635v1`)

This module constructs a concrete, non-degenerate two-dimensional nonconvex equality-constrained
stochastic DC optimization model (`n = 2`, `m = 1`, `Ξ = Bool`) and proves that it satisfies
**all** standing assumptions and parameter-coupling schedules of Luxuan Li, Chunfeng Cui, and
Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex
Constrained DC-Regularized Optimization"* (`arXiv:2605.29635v1`), simultaneously under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.nonvac_f`, `Papers.arxiv_2605_29635.nonvac_c`,
  `Papers.arxiv_2605_29635.nonvac_h`, `Papers.arxiv_2605_29635.nonvac_g`,
  `Papers.arxiv_2605_29635.nonvac_tf`: nonconvex smooth objective, nonconvex equality constraint,
  nonsmooth convex `ℓ₁` regularizer, nonsmooth convex DC concave component, and two-point Rademacher
  stochastic gradient oracle.
- `Papers.arxiv_2605_29635.nonvac_nu`, `Papers.arxiv_2605_29635.nonvac_OmegaP`,
  `Papers.arxiv_2605_29635.nonvac_measP`, `Papers.arxiv_2605_29635.nonvac_OmegaR`,
  `Papers.arxiv_2605_29635.nonvac_measR`: Bernoulli sample law and infinite-product sample-path
  probability spaces for **MoSSP-P** and **MoSSP-R**.
- `Papers.arxiv_2605_29635.nonvac_hasBoundedSmoothComponents`,
  `Papers.arxiv_2605_29635.nonvac_isUnbiasedBoundedVarOracle`,
  `Papers.arxiv_2605_29635.nonvac_isMeanSquaredSmoothOracle`: simultaneous satisfaction of the
  problem regularity, bounded-variance unbiased oracle, and mean-squared smoothness assumptions.
- `Papers.arxiv_2605_29635.nonvac_isIIDSampleSeq`,
  `Papers.arxiv_2605_29635.nonvac_isIIDStormSampleSeq`,
  `Papers.arxiv_2605_29635.measurable_nonvac_mosspPIter`,
  `Papers.arxiv_2605_29635.measurable_nonvac_mosspRIter`: i.i.d. sample-stream properties and
  measurability of all **MoSSP-P** and **MoSSP-R** iterates.
- `Papers.arxiv_2605_29635.nonvac_nonsingular_mosspP`,
  `Papers.arxiv_2605_29635.nonvac_nonsingular_mosspR`: uniform constraint nonsingularity along
  all **MoSSP-P** and **MoSSP-R** iterates from an infeasible initialization.
- `Papers.arxiv_2605_29635.nonvac_joint_schedules_witness`: simultaneous inhabitation of all
  assumptions together with explicit `K^{1/4}` Polyak and `K^{1/3}` STORM schedules for every
  `K ≥ 1`.

## Source correspondence

- Joint non-vacuity verification of Assumptions `\label{Ass: boundedness of c and f}`, and
  `\label{Ass: the expected smoothness of f}`, together with the parameter schedules of Theorems
  `\label{Theorem: the convergence rate of polyak with initial feasibility}` and
  `\label{Theorem: the convergence rate of storm with initial feasibility}`
  (`sections/preliminaries.tex:137-164`, `sections/algorithm.tex:154-176, 249-283`,
  `sections/appendices/complexity_analysis.tex:701-705, 888-898`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open MeasureTheory ProbabilityTheory VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Concrete 2D Nonconvex Constrained Stochastic DC Witness -/

/-- Nonconvex smooth objective `f(x) = (1 - cos x₀) / 8 + sin x₁ / 4` on `ℝ²`. -/
def nonvac_f (x : PrimalSpace 2) : ℝ :=
  (1 - Real.cos (x 0)) / 8 + Real.sin (x 1) / 4

lemma nonvac_f_def (x : PrimalSpace 2) :
    nonvac_f x = (1 - Real.cos (x 0)) / 8 + Real.sin (x 1) / 4 := by rfl

/-- Nonconvex equality constraint `c(x) = (sin x₀ / 2)` mapping `ℝ² → ℝ¹`. -/
def nonvac_c (x : PrimalSpace 2) : ConstraintSpace 1 :=
  EuclideanSpace.single 0 (Real.sin (x 0) / 2)

lemma nonvac_c_def (x : PrimalSpace 2) :
    nonvac_c x = EuclideanSpace.single 0 (Real.sin (x 0) / 2) := by rfl

/-- Nonsmooth convex `ℓ₁` regularizer `h(x) = |x₀| + |x₁|` on `ℝ²`. -/
def nonvac_h (x : PrimalSpace 2) : EReal :=
  ((|x 0| + |x 1| : ℝ) : EReal)

lemma nonvac_h_def (x : PrimalSpace 2) :
    nonvac_h x = ((|x 0| + |x 1| : ℝ) : EReal) := by rfl

/-- Nonsmooth convex DC concave component `g(x) = |x₁| / 2` on `ℝ²`. -/
def nonvac_g (x : PrimalSpace 2) : ℝ :=
  |x 1| / 2

lemma nonvac_g_def (x : PrimalSpace 2) :
    nonvac_g x = |x 1| / 2 := by rfl

/-- Rademacher-perturbed stochastic sample objective `f̃(x, b) = f(x) ± (1 / 4) sin x₁`. -/
def nonvac_tf (x : PrimalSpace 2) (b : Bool) : ℝ :=
  nonvac_f x + (if b then 1 / 4 else -1 / 4) * Real.sin (x 1)

lemma nonvac_tf_def (x : PrimalSpace 2) (b : Bool) :
    nonvac_tf x b = nonvac_f x + (if b then 1 / 4 else -1 / 4) * Real.sin (x 1) := by rfl

/-- Uniform Rademacher sample law on `Bool`. -/
def nonvac_nu : Measure Bool :=
  ProbabilityTheory.uniformOn (Set.univ : Set Bool)

lemma nonvac_nu_def :
    nonvac_nu = ProbabilityTheory.uniformOn (Set.univ : Set Bool) := by rfl

scoped instance instIsProbabilityMeasure_nonvac_nu : IsProbabilityMeasure nonvac_nu := by
  rw [nonvac_nu_def]; infer_instance

/-- Infinite-product sample space `ℕ → Bool` for **MoSSP-P**. -/
abbrev nonvac_OmegaP : Type := ℕ → Bool

/-- Product probability measure `⨂_{k ∈ ℕ} nonvac_nu` on `nonvac_OmegaP`. -/
def nonvac_measP : Measure nonvac_OmegaP :=
  Measure.infinitePi (fun _ : ℕ ↦ nonvac_nu)

lemma nonvac_measP_def :
    nonvac_measP = Measure.infinitePi (fun _ : ℕ ↦ nonvac_nu) := by rfl

scoped instance instIsProbabilityMeasure_nonvac_measP : IsProbabilityMeasure nonvac_measP := by
  rw [nonvac_measP_def]; infer_instance

/-- Coordinate sample projection `ξ^k(ω) = ω(k)` for **MoSSP-P**. -/
def nonvac_xiP (k : ℕ) (ω : nonvac_OmegaP) : Bool := ω k

lemma nonvac_xiP_def (k : ℕ) (ω : nonvac_OmegaP) : nonvac_xiP k ω = ω k := by rfl

/-- Product sample space `(Fin b₀ → Bool) × (ℕ → Bool)` for **MoSSP-R**. -/
abbrev nonvac_OmegaR (b₀ : ℕ) : Type := (Fin b₀ → Bool) × (ℕ → Bool)

/-- Product probability measure `(⨂_{j < b₀} nonvac_nu) ⊗ (⨂_{k ∈ ℕ} nonvac_nu)` on
`nonvac_OmegaR b₀`. -/
def nonvac_measR (b₀ : ℕ) : Measure (nonvac_OmegaR b₀) :=
  (Measure.pi (fun _ : Fin b₀ ↦ nonvac_nu)).prod (Measure.infinitePi (fun _ : ℕ ↦ nonvac_nu))

lemma nonvac_measR_def (b₀ : ℕ) :
    nonvac_measR b₀ =
      (Measure.pi (fun _ : Fin b₀ ↦ nonvac_nu)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ nonvac_nu)) := by rfl

scoped instance instIsProbabilityMeasure_nonvac_measR (b₀ : ℕ) :
    IsProbabilityMeasure (nonvac_measR b₀) := by
  rw [nonvac_measR_def]; infer_instance

/-- Initial-batch sample projection `ξ^0_j(ω) = ω.1(j)` for **MoSSP-R**. -/
def nonvac_xiR0 (b₀ : ℕ) (j : Fin b₀) (ω : nonvac_OmegaR b₀) : Bool := ω.1 j

lemma nonvac_xiR0_def (b₀ : ℕ) (j : Fin b₀) (ω : nonvac_OmegaR b₀) :
    nonvac_xiR0 b₀ j ω = ω.1 j := by rfl

/-- Per-step sample projection `ξ^k(ω) = ω.2(k)` for **MoSSP-R**. -/
def nonvac_xiR (b₀ : ℕ) (k : ℕ) (ω : nonvac_OmegaR b₀) : Bool := ω.2 k

lemma nonvac_xiR_def (b₀ : ℕ) (k : ℕ) (ω : nonvac_OmegaR b₀) :
    nonvac_xiR b₀ k ω = ω.2 k := by rfl

/-- Non-trivial infeasible initial point `w₀ = ((1/2, 0), (1/2, 0))` in `JointSpace 2`. -/
def nonvac_w₀ : JointSpace 2 :=
  mkJoint ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ((1 / 2 : ℝ) • EuclideanSpace.single 0 1)

lemma nonvac_w₀_def :
    nonvac_w₀ =
      mkJoint ((1 / 2 : ℝ) • EuclideanSpace.single 0 1)
        ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) := by rfl

/-! ### Private Helpers for Calculus, Regularity, and Proximal Operators -/

private noncomputable def vec2 (a b : ℝ) : PrimalSpace 2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by simp [vec2]

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by simp [vec2]

private lemma vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [vec2]

private lemma norm_vec2_le (a b : ℝ) : ‖vec2 a b‖ ≤ |a| + |b| := by
  have h0 : ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = |a| := by
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have h1 : ‖b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = |b| := by
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  exact (norm_add_le _ _).trans_eq (by rw [h0, h1])

private lemma abs_coord_le_norm (x : PrimalSpace 2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma hasGradientAt_vec2 {φ : PrimalSpace 2 → ℝ} (x : PrimalSpace 2) {g₀ g₁ : ℝ}
    (hφ : HasFDerivAt φ
      (g₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        g₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    HasGradientAt φ (vec2 g₀ g₁) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hφ using 1
  ext v
  simp [vec2, EuclideanSpace.inner_single_left]

private lemma hasDerivAt_one_sub_cos_div_eight (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - Real.cos s) / 8) (Real.sin t / 8) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div_const (8 : ℝ) using 1
  ring

private lemma hasDerivAt_sin_div_four (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s / 4) (Real.cos t / 4) t :=
  (Real.hasDerivAt_sin t).div_const (4 : ℝ)

/-- Exact Fréchet gradient of `nonvac_f`. -/
lemma hasGradientAt_nonvac_f (x : PrimalSpace 2) :
    HasGradientAt nonvac_f
      ((Real.sin (x 0) / 8) • EuclideanSpace.single 0 1 +
        (Real.cos (x 1) / 4) • EuclideanSpace.single 1 1) x := by
  have hp0 : HasFDerivAt (fun y : PrimalSpace 2 ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : PrimalSpace 2 ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h0 := (hasDerivAt_one_sub_cos_div_eight (x 0)).comp_hasFDerivAt x hp0
  have h1 := (hasDerivAt_sin_div_four (x 1)).comp_hasFDerivAt x hp1
  have hf : nonvac_f = (fun y : PrimalSpace 2 ↦ (1 - Real.cos (y 0)) / 8) +
      (fun y : PrimalSpace 2 ↦ Real.sin (y 1) / 4) := funext nonvac_f_def
  rw [hf]
  exact hasGradientAt_vec2 x (h0.add h1)

lemma gradient_nonvac_f (x : PrimalSpace 2) :
    ∇ nonvac_f x =
      (Real.sin (x 0) / 8) • EuclideanSpace.single 0 1 +
        (Real.cos (x 1) / 4) • EuclideanSpace.single 1 1 :=
  (hasGradientAt_nonvac_f x).gradient

/-- Exact Fréchet derivative of `nonvac_c`. -/
lemma hasFDerivAt_nonvac_c (x : PrimalSpace 2) :
    HasFDerivAt nonvac_c
      (((Real.cos (x 0) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ))) x := by
  have hp0 : HasFDerivAt (fun y : PrimalSpace 2 ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h0 := ((Real.hasDerivAt_sin (x 0)).div_const (2 : ℝ)).comp_hasFDerivAt x hp0
  have heq : nonvac_c = fun y : PrimalSpace 2 ↦
      (Real.sin (y 0) / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext y i
    simp [nonvac_c_def, PiLp.single_apply]
  rw [heq]
  exact h0.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Exact transpose Jacobian `∇c(x)` of `nonvac_c`. -/
lemma constraintAdjoint_nonvac_c (x : PrimalSpace 2) :
    constraintAdjoint nonvac_c x =
      ((Real.cos (x 0) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ContinuousLinearMap.ext fun lam ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [inner_constraintAdjoint_left, (hasFDerivAt_nonvac_c x).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, map_one, one_mul, conj_trivial]
  ring

/-- Exact Fréchet gradient of `y ↦ nonvac_tf y b`. -/
lemma hasGradientAt_nonvac_tf (x : PrimalSpace 2) (b : Bool) :
    HasGradientAt (fun y ↦ nonvac_tf y b)
      ((Real.sin (x 0) / 8) • EuclideanSpace.single 0 1 +
        ((if b then (1 : ℝ) / 2 else 0) * Real.cos (x 1)) • EuclideanSpace.single 1 1) x := by
  have hp0 : HasFDerivAt (fun y : PrimalSpace 2 ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : PrimalSpace 2 ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h0 := (hasDerivAt_one_sub_cos_div_eight (x 0)).comp_hasFDerivAt x hp0
  have hd : HasDerivAt
      (fun t : ℝ ↦ Real.sin t / 4 + (if b then (1 : ℝ) / 4 else -1 / 4) * Real.sin t)
      ((if b then (1 : ℝ) / 2 else 0) * Real.cos (x 1)) (x 1) := by
    convert (hasDerivAt_sin_div_four (x 1)).add
      ((Real.hasDerivAt_sin (x 1)).const_mul (if b then (1 : ℝ) / 4 else -1 / 4)) using 1
    cases b <;> simp <;> ring
  have h1 := hd.comp_hasFDerivAt x hp1
  have hfun : (fun y : PrimalSpace 2 ↦ nonvac_tf y b) =
      (fun y : PrimalSpace 2 ↦ (1 - Real.cos (y 0)) / 8) +
        (fun y : PrimalSpace 2 ↦
          Real.sin (y 1) / 4 + (if b then (1 : ℝ) / 4 else -1 / 4) * Real.sin (y 1)) := by
    ext y
    simp only [Pi.add_apply, nonvac_tf_def, nonvac_f_def]
    ring
  rw [hfun]
  exact hasGradientAt_vec2 x (h0.add h1)

lemma gradient_nonvac_tf (x : PrimalSpace 2) (b : Bool) :
    ∇ (fun y ↦ nonvac_tf y b) x =
      (Real.sin (x 0) / 8) • EuclideanSpace.single 0 1 +
        ((if b then (1 : ℝ) / 2 else 0) * Real.cos (x 1)) • EuclideanSpace.single 1 1 :=
  (hasGradientAt_nonvac_tf x b).gradient

/-! ### Non-Degeneracy and Assumption Verification -/

private lemma convexOn_h_real : ConvexOn ℝ Set.univ (fun x : PrimalSpace 2 ↦ |x 0| + |x 1|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma convexOn_nonvac_g : ConvexOn ℝ Set.univ nonvac_g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [nonvac_g_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma proper_nonvac_h : TauCeti.IsProper nonvac_h := by
  have heq : nonvac_h = fun x : PrimalSpace 2 ↦ ((|x 0| + |x 1| : ℝ) : EReal) :=
    funext nonvac_h_def
  rw [heq]
  exact TauCeti.isProper_coe _

private lemma lsc_nonvac_h : LowerSemicontinuous nonvac_h := by
  have heq : nonvac_h = fun x : PrimalSpace 2 ↦ ((|x 0| + |x 1| : ℝ) : EReal) :=
    funext nonvac_h_def
  rw [heq]
  exact continuous_coe_real_ereal.comp
    ((continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))) |>.lowerSemicontinuous

private lemma convex_epigraph_nonvac_h :
    Convex ℝ {p : PrimalSpace 2 × ℝ | nonvac_h p.1 ≤ (p.2 : EReal)} := by
  have h := convexOn_h_real.convex_epigraph
  simpa [nonvac_h_def, ← EReal.coe_add, EReal.coe_le_coe_iff] using h

private lemma proper_realToEReal_nonvac_g : TauCeti.IsProper (realToEReal nonvac_g) := by
  have hcoe : realToEReal nonvac_g = fun x ↦ (nonvac_g x : EReal) :=
    funext (realToEReal_apply nonvac_g)
  rw [hcoe]
  exact TauCeti.isProper_coe nonvac_g

private lemma lsc_realToEReal_nonvac_g : LowerSemicontinuous (realToEReal nonvac_g) := by
  have hcoe : realToEReal nonvac_g = fun x ↦ (nonvac_g x : EReal) :=
    funext (realToEReal_apply nonvac_g)
  rw [hcoe]
  exact (continuous_coe_real_ereal.comp
    ((continuous_abs.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const 2)).lowerSemicontinuous

private lemma convex_epigraph_realToEReal_nonvac_g :
    Convex ℝ {p : PrimalSpace 2 × ℝ | realToEReal nonvac_g p.1 ≤ (p.2 : EReal)} := by
  have h := convexOn_nonvac_g.convex_epigraph
  simpa [realToEReal_apply] using h

private lemma norm_le_of_mem_innerLimitingSubdiff_coe {φ : PrimalSpace 2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ y x, φ y - φ x ≤ L * ‖y - x‖)
    {x v : PrimalSpace 2}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ z : EReal)) x) :
    ‖v‖ ≤ L := by
  rw [VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hconv,
    TauCeti.mem_subdifferential_coe_iff] at hv
  have h1 := hv (x + v)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
  have h2 := hlip (x + v) x
  rw [add_sub_cancel_left] at h2
  have hsq : ‖v‖ ^ 2 ≤ L * ‖v‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]; exact hL
  · nlinarith

/-- `nonvac_f` is genuinely nonconvex on `ℝ²`. -/
theorem nonvac_f_not_convex : ¬ ConvexOn ℝ Set.univ nonvac_f := by
  intro hconv
  let e₀ : PrimalSpace 2 := EuclideanSpace.single 0 1
  have h := hconv.2 (Set.mem_univ ((Real.pi / 2) • e₀))
    (Set.mem_univ ((3 * Real.pi / 2) • e₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((Real.pi / 2) • e₀) +
      (1 / 2 : ℝ) • ((3 * Real.pi / 2) • e₀) = Real.pi • e₀ := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have hx1 : nonvac_f ((Real.pi / 2) • e₀) = 1 / 8 := by
    simp [nonvac_f_def, e₀, Real.cos_pi_div_two, Real.sin_zero]
  have hx2 : nonvac_f ((3 * Real.pi / 2) • e₀) = 1 / 8 := by
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
      ring
    simp [nonvac_f_def, e₀, hcos3, Real.sin_zero]
  have hm : nonvac_f (Real.pi • e₀) = 1 / 4 := by
    simp [nonvac_f_def, e₀, Real.cos_pi, Real.sin_zero]
    norm_num
  rw [hmid, hm, hx1, hx2] at h
  simp only [smul_eq_mul] at h
  norm_num at h

/-- `nonvac_g` is not differentiable at the origin. -/
theorem nonvac_g_not_differentiableAt_zero : ¬ DifferentiableAt ℝ nonvac_g 0 := by
  intro hdiff
  let e₁ : PrimalSpace 2 := EuclideanSpace.single 1 1
  have h0 : (0 : ℝ) • e₁ = 0 := zero_smul ℝ e₁
  have hd : HasFDerivAt nonvac_g (fderiv ℝ nonvac_g 0) ((0 : ℝ) • e₁) := by
    rw [h0]; exact hdiff.hasFDerivAt
  have hc := hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const e₁)
  simp only [one_smul, id_eq] at hc
  have hval : (nonvac_g ∘ fun y : ℝ ↦ y • e₁) = fun t : ℝ ↦ |t| / 2 := by
    ext t; simp [nonvac_g_def, e₁]
  rw [hval] at hc
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ |t| / 2) (1 / 2) (Set.Ioi 0) 0 := by
    have hd0 : HasDerivWithinAt (fun t : ℝ ↦ t / 2) (1 / 2) (Set.Ioi 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).hasDerivWithinAt
    exact hd0.congr (fun t ht ↦ by simp [abs_of_pos ht]) (by simp)
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ |t| / 2) (-1 / 2) (Set.Iio 0) 0 := by
    have hd0 : HasDerivWithinAt (fun t : ℝ ↦ (-t) / 2) (-1 / 2) (Set.Iio 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg).div_const 2).hasDerivWithinAt
    exact hd0.congr (fun t ht ↦ by simp [abs_of_neg ht]) (by simp)
  have eq1 := (hc.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have eq2 := (hc.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
    (hneg.derivWithin (uniqueDiffWithinAt_Iio 0))
  linarith

/-- The initial point `nonvac_w₀` is genuinely infeasible (`c(x₀) ≠ 0`). -/
theorem nonvac_c_w₀_ne_zero : nonvac_c nonvac_w₀.fst ≠ 0 := by
  intro h0
  have hcoord := congr_arg (fun v : ConstraintSpace 1 ↦ v 0) h0
  simp only [nonvac_c_def, nonvac_w₀_def, mkJoint_fst, PiLp.smul_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, PiLp.zero_apply, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false] at hcoord
  have hpos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  linarith

/-- **Assumption 2.1**: `(nonvac_f, nonvac_c, nonvac_h, nonvac_g)` satisfies
`HasBoundedSmoothComponents` with constants `(L_f, L_c, C, G) = (2, 1/2, 1, 2)`. -/
theorem nonvac_hasBoundedSmoothComponents :
    HasBoundedSmoothComponents nonvac_f nonvac_c nonvac_h nonvac_g 2 (1 / 2) 1 2 where
  proper_h := proper_nonvac_h
  lsc_h := lsc_nonvac_h
  convex_h := by simpa [VariationalAnalysis.epigraph_def] using convex_epigraph_nonvac_h
  convex_g := convexOn_nonvac_g
  feasible_nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_feasibleSet_iff, nonvac_c_def]
    ext i; simp [PiLp.single_apply]
  primal_bddBelow := by
    have hlb : ((-1 / 4 : ℝ) : EReal) ≤
        sInf (Set.range (primalObj nonvac_f nonvac_h nonvac_g)) := by
      refine le_sInf ?_
      rintro _ ⟨x, rfl⟩
      rw [primalObj_apply, nonvac_h_def, ← EReal.coe_add, EReal.coe_le_coe_iff,
        nonvac_f_def, nonvac_g_def]
      linarith [Real.cos_le_one (x 0), Real.neg_one_le_sin (x 1),
        abs_nonneg (x 0), abs_nonneg (x 1)]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb
  nonneg_Lf := by norm_num
  nonneg_Lc := by norm_num
  pos_C := by norm_num
  pos_G := by norm_num
  diff_f := fun x ↦ (hasGradientAt_nonvac_f x).differentiableAt
  lip_grad_f := fun x y ↦ by
    rw [gradient_nonvac_f x, gradient_nonvac_f y]
    change ‖vec2 (Real.sin (x 0) / 8) (Real.cos (x 1) / 4) -
      vec2 (Real.sin (y 0) / 8) (Real.cos (y 1) / 4)‖ ≤ 2 * ‖x - y‖
    rw [vec2_sub]
    have hsin := Real.abs_sin_sub_sin_le (x 0) (y 0)
    have hcos := Real.abs_cos_sub_cos_le (x 1) (y 1)
    have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 0
    have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 1
    have h8 : (0 : ℝ) < 8 := by norm_num
    have h4 : (0 : ℝ) < 4 := by norm_num
    calc ‖vec2 (Real.sin (x 0) / 8 - Real.sin (y 0) / 8)
            (Real.cos (x 1) / 4 - Real.cos (y 1) / 4)‖
        ≤ |Real.sin (x 0) / 8 - Real.sin (y 0) / 8| +
            |Real.cos (x 1) / 4 - Real.cos (y 1) / 4| := norm_vec2_le _ _
      _ = |Real.sin (x 0) - Real.sin (y 0)| / 8 + |Real.cos (x 1) - Real.cos (y 1)| / 4 := by
          rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos h8, abs_of_pos h4]
      _ ≤ |x 0 - y 0| / 8 + |x 1 - y 1| / 4 := by linarith
      _ ≤ ‖x - y‖ / 8 + ‖x - y‖ / 4 := by linarith
      _ ≤ 2 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  diff_c := fun x ↦ (hasFDerivAt_nonvac_c x).differentiableAt
  lip_adj_c := fun x y ↦ by
    rw [constraintAdjoint_nonvac_c x, constraintAdjoint_nonvac_c y]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun lam ↦ ?_
    have hdiff :
        (((Real.cos (x 0) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        ((Real.cos (y 0) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) lam =
        (((Real.cos (x 0) - Real.cos (y 0)) / 2 * lam 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        EuclideanSpace.coe_proj, smul_eq_mul, ← sub_smul]
      congr 1; ring
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_mul, abs_div,
      abs_of_pos h2]
    have hcos := Real.abs_cos_sub_cos_le (x 0) (y 0)
    have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 0
    have hlam : |lam 0| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le lam 0
    calc |Real.cos (x 0) - Real.cos (y 0)| / 2 * |lam 0|
        ≤ (‖x - y‖ / 2) * ‖lam‖ :=
          mul_le_mul (by linarith) hlam (abs_nonneg _) (by positivity)
      _ = 1 / 2 * ‖x - y‖ * ‖lam‖ := by ring
  bound_grad_f := fun x ↦ by
    rw [gradient_nonvac_f x]
    have h8 : (0 : ℝ) < 8 := by norm_num
    have h4 : (0 : ℝ) < 4 := by norm_num
    change ‖vec2 (Real.sin (x 0) / 8) (Real.cos (x 1) / 4)‖ ≤ 2
    calc ‖vec2 (Real.sin (x 0) / 8) (Real.cos (x 1) / 4)‖
        ≤ |Real.sin (x 0) / 8| + |Real.cos (x 1) / 4| := norm_vec2_le _ _
      _ = |Real.sin (x 0)| / 8 + |Real.cos (x 1)| / 4 := by
          rw [abs_div, abs_div, abs_of_pos h8, abs_of_pos h4]
      _ ≤ 1 / 8 + 1 / 4 := by linarith [Real.abs_sin_le_one (x 0), Real.abs_cos_le_one (x 1)]
      _ ≤ 2 := by norm_num
  bound_subdiff_h := fun x vh hvh ↦ by
    rw [mem_generalSubdiff_iff] at hvh
    have heq : nonvac_h = fun z : PrimalSpace 2 ↦ ((|z 0| + |z 1| : ℝ) : EReal) :=
      funext nonvac_h_def
    rw [heq] at hvh
    refine norm_le_of_mem_innerLimitingSubdiff_coe (by norm_num) convexOn_h_real (fun y z ↦ ?_) hvh
    have h0 : |y 0| - |z 0| ≤ |y 0 - z 0| := abs_sub_abs_le_abs_sub (y 0) (z 0)
    have h1 : |y 1| - |z 1| ≤ |y 1 - z 1| := abs_sub_abs_le_abs_sub (y 1) (z 1)
    have hn0 : |y 0 - z 0| ≤ ‖y - z‖ := by simpa using abs_coord_le_norm (y - z) 0
    have hn1 : |y 1 - z 1| ≤ ‖y - z‖ := by simpa using abs_coord_le_norm (y - z) 1
    linarith
  bound_subdiff_g := fun x vg hvg ↦ by
    rw [mem_generalSubdiff_iff] at hvg
    have heq : realToEReal nonvac_g = fun z : PrimalSpace 2 ↦ (nonvac_g z : EReal) :=
      funext (realToEReal_apply nonvac_g)
    rw [heq] at hvg
    refine norm_le_of_mem_innerLimitingSubdiff_coe (by norm_num) convexOn_nonvac_g
      (fun y z ↦ ?_) hvg
    simp only [nonvac_g_def]
    have h1 : |y 1| - |z 1| ≤ |y 1 - z 1| := abs_sub_abs_le_abs_sub (y 1) (z 1)
    have hn1 : |y 1 - z 1| ≤ ‖y - z‖ := by simpa using abs_coord_le_norm (y - z) 1
    linarith [norm_nonneg (y - z)]
  bound_adj_c := fun x ↦ by
    rw [constraintAdjoint_nonvac_c x]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun lam ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul]
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_mul, abs_div,
      abs_of_pos h2]
    have hlam : |lam 0| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le lam 0
    calc |Real.cos (x 0)| / 2 * |lam 0|
        ≤ (1 / 2) * ‖lam‖ :=
          mul_le_mul (by linarith [Real.abs_cos_le_one (x 0)]) hlam (abs_nonneg _) (by norm_num)
      _ ≤ 2 * ‖lam‖ := by linarith [norm_nonneg lam]
  bound_c := fun x ↦ by
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [nonvac_c_def, PiLp.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos h2]
    linarith [Real.abs_sin_le_one (x 0)]

private lemma nonvac_nu_real_singleton (b : Bool) : nonvac_nu.real {b} = 1 / 2 := by
  rw [Measure.real, nonvac_nu_def, ProbabilityTheory.uniformOn_univ]
  simp

private lemma integral_nonvac_nu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Bool → E) :
    ∫ b : Bool, F b ∂nonvac_nu = (1 / 2 : ℝ) • F true + (1 / 2 : ℝ) • F false := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp [nonvac_nu_real_singleton]

/-- **Assumption 2.2**: `(nonvac_nu, nonvac_tf)` is an unbiased stochastic gradient oracle for
`nonvac_f` with variance bound `σ² = (1/4)²`. -/
theorem nonvac_isUnbiasedBoundedVarOracle :
    IsUnbiasedBoundedVarOracle nonvac_nu nonvac_tf nonvac_f (1 / 4) where
  pos_sigma := by norm_num
  measurable_grad := by
    have heq : (Function.uncurry fun x (ξ : Bool) ↦ ∇ (fun y ↦ nonvac_tf y ξ) x) =
        fun p : PrimalSpace 2 × Bool ↦
          if p.2 = true then
            vec2 (Real.sin (p.1 0) / 8) ((1 / 2) * Real.cos (p.1 1))
          else
            vec2 (Real.sin (p.1 0) / 8) 0 := by
      ext ⟨x, b⟩
      cases b <;> simp [gradient_nonvac_tf, vec2]
    rw [heq]
    have htrue : Continuous (fun p : PrimalSpace 2 × Bool ↦
        vec2 (Real.sin (p.1 0) / 8) ((1 / 2) * Real.cos (p.1 1))) := by
      dsimp only [vec2]
      exact (((Real.continuous_sin.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).div_const 8).smul continuous_const).comp
        continuous_fst |>.add
        (((continuous_const.mul (Real.continuous_cos.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).smul continuous_const).comp
          continuous_fst)
    have hfalse : Continuous (fun p : PrimalSpace 2 × Bool ↦
        vec2 (Real.sin (p.1 0) / 8) 0) := by
      dsimp only [vec2]
      exact ((((Real.continuous_sin.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).div_const 8).smul continuous_const).add
        continuous_const).comp continuous_fst
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
      htrue.measurable hfalse.measurable
  memLp_grad := fun _ ↦ MemLp.of_discrete
  unbiased := fun x ↦ by
    rw [integral_nonvac_nu]
    simp only [gradient_nonvac_tf, gradient_nonvac_f, ↓reduceIte, Bool.false_eq_true, zero_mul,
      zero_smul, add_zero]
    ext i
    fin_cases i <;> simp <;> ring
  var_le := fun x ↦ by
    rw [integral_nonvac_nu]
    have htrue : ∇ (fun y ↦ nonvac_tf y true) x - ∇ nonvac_f x =
        ((1 / 4 : ℝ) * Real.cos (x 1)) • EuclideanSpace.single 1 1 := by
      rw [gradient_nonvac_tf, gradient_nonvac_f]
      ext i; fin_cases i
      · simp
      · simp; ring
    have hfalse : ∇ (fun y ↦ nonvac_tf y false) x - ∇ nonvac_f x =
        ((-1 / 4 : ℝ) * Real.cos (x 1)) • EuclideanSpace.single 1 1 := by
      rw [gradient_nonvac_tf, gradient_nonvac_f]
      ext i; fin_cases i
      · simp
      · simp; ring
    rw [htrue, hfalse]
    simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      sq_abs]
    have hcos : Real.cos (x 1) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 1)
    nlinarith

/-- **Assumption 3.1**: `(nonvac_nu, nonvac_tf)` is mean-squared smooth with constant `L_f = 2`. -/
theorem nonvac_isMeanSquaredSmoothOracle :
    IsMeanSquaredSmoothOracle nonvac_nu nonvac_tf 2 where
  nonneg_Lf := by norm_num
  ae_diff := Filter.Eventually.of_forall fun b x ↦ (hasGradientAt_nonvac_tf x b).differentiableAt
  integrable_diff_sq := fun _ _ ↦ Integrable.of_finite
  mean_sq_lip := fun x y ↦ by
    rw [integral_nonvac_nu]
    have hpt (b : Bool) : ‖∇ (fun z ↦ nonvac_tf z b) x - ∇ (fun z ↦ nonvac_tf z b) y‖ ≤
        2 * ‖x - y‖ := by
      rw [gradient_nonvac_tf x b, gradient_nonvac_tf y b]
      change ‖vec2 (Real.sin (x 0) / 8) ((if b then (1 : ℝ) / 2 else 0) * Real.cos (x 1)) -
        vec2 (Real.sin (y 0) / 8) ((if b then (1 : ℝ) / 2 else 0) * Real.cos (y 1))‖ ≤
        2 * ‖x - y‖
      rw [vec2_sub]
      have hw : |(if b then (1 : ℝ) / 2 else 0)| ≤ 1 / 2 := by cases b <;> norm_num
      have hsin := Real.abs_sin_sub_sin_le (x 0) (y 0)
      have hcos := Real.abs_cos_sub_cos_le (x 1) (y 1)
      have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 0
      have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa using abs_coord_le_norm (x - y) 1
      have h8 : (0 : ℝ) < 8 := by norm_num
      calc ‖vec2 (Real.sin (x 0) / 8 - Real.sin (y 0) / 8)
              ((if b then (1 : ℝ) / 2 else 0) * Real.cos (x 1) -
                (if b then (1 : ℝ) / 2 else 0) * Real.cos (y 1))‖
          ≤ |Real.sin (x 0) / 8 - Real.sin (y 0) / 8| +
              |(if b then (1 : ℝ) / 2 else 0) * (Real.cos (x 1) - Real.cos (y 1))| := by
            rw [← mul_sub]; exact norm_vec2_le _ _
        _ = |Real.sin (x 0) - Real.sin (y 0)| / 8 +
              |(if b then (1 : ℝ) / 2 else 0)| * |Real.cos (x 1) - Real.cos (y 1)| := by
            rw [← sub_div, abs_div, abs_of_pos h8, abs_mul]
        _ ≤ |x 0 - y 0| / 8 + (1 / 2) * |x 1 - y 1| := by gcongr
        _ ≤ ‖x - y‖ / 8 + (1 / 2) * ‖x - y‖ := by linarith
        _ ≤ 2 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    have hsq (b : Bool) : ‖∇ (fun z ↦ nonvac_tf z b) x - ∇ (fun z ↦ nonvac_tf z b) y‖ ^ 2 ≤
        2 ^ 2 * ‖x - y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt b) 2
      linarith [show (2 * ‖x - y‖) ^ 2 = 2 ^ 2 * ‖x - y‖ ^ 2 by ring]
    simp only [smul_eq_mul]
    linarith [hsq true, hsq false]

/-! ### I.i.d. Sample Sequences and Iterate Measurability -/

/-- The coordinate stream `nonvac_xiP` on `(nonvac_OmegaP, nonvac_measP)` is i.i.d. with law
`nonvac_nu`. -/
theorem nonvac_isIIDSampleSeq :
    IsIIDSampleSeq nonvac_measP nonvac_nu nonvac_xiP where
  indep := by
    have heq : nonvac_xiP = fun k (ω : nonvac_OmegaP) ↦ (fun _ : ℕ ↦ (id : Bool → Bool)) k (ω k) :=
      rfl
    rw [heq, nonvac_measP_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  measurable := fun k ↦ measurable_pi_apply k
  map_eq := fun k ↦ by
    rw [nonvac_measP_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ nonvac_nu) k

/-- The initial-batch and per-step coordinate streams `(nonvac_xiR0 b₀, nonvac_xiR b₀)` on
`(nonvac_OmegaR b₀, nonvac_measR b₀)` are mutually i.i.d. with law `nonvac_nu`. -/
theorem nonvac_isIIDStormSampleSeq (b₀ : ℕ) :
    IsIIDStormSampleSeq (nonvac_measR b₀) nonvac_nu (nonvac_xiR0 b₀) (nonvac_xiR b₀) := by
  let μ_sum : Measure ((Fin b₀ ⊕ ℕ) → Bool) := Measure.infinitePi (fun _ ↦ nonvac_nu)
  let X₁ : ((Fin b₀ ⊕ ℕ) → Bool) → (Fin b₀ → Bool) := fun ω j ↦ ω (Sum.inl j)
  let X₂ : ((Fin b₀ ⊕ ℕ) → Bool) → (ℕ → Bool) := fun ω k ↦ ω (Sum.inr k)
  let φ : ((Fin b₀ ⊕ ℕ) → Bool) → nonvac_OmegaR b₀ := fun ω ↦ (X₁ ω, X₂ ω)
  have hX₁ : Measurable X₁ := measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Sum.inl j)
  have hX₂ : Measurable X₂ := measurable_pi_iff.2 fun k ↦ measurable_pi_apply (Sum.inr k)
  have hφ : Measurable φ := hX₁.prodMk hX₂
  have hind_sum :
      iIndepFun (Sum.elim (fun j ω ↦ ω (Sum.inl j)) (fun k ω ↦ ω (Sum.inr k))) μ_sum := by
    have heq : Sum.elim (fun j (ω : (Fin b₀ ⊕ ℕ) → Bool) ↦ ω (Sum.inl j))
        (fun k ω ↦ ω (Sum.inr k)) = fun i ω ↦ ω i := by
      ext (j | k) ω <;> rfl
    rw [heq]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hind_pair : IndepFun X₁ X₂ μ_sum :=
    hind_sum.indepFun_fun_sumElim (fun j ↦ measurable_pi_apply _) (fun k ↦ measurable_pi_apply _)
  have hmap_φ : μ_sum.map φ = nonvac_measR b₀ := by
    rw [ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable
      hind_pair, nonvac_measR_def]
    congr 1
    · rw [Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective, Measure.infinitePi_eq_pi]
    · exact Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective
  have hm0 : ∀ j : Fin b₀, Measurable (nonvac_xiR0 b₀ j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hm : ∀ k : ℕ, Measurable (nonvac_xiR b₀ (k + 1)) :=
    fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  have hmap0 : ∀ j : Fin b₀, (nonvac_measR b₀).map (nonvac_xiR0 b₀ j) = nonvac_nu := fun j ↦ by
    rw [← hmap_φ, Measure.map_map (hm0 j) hφ]
    exact Measure.infinitePi_map_eval (fun _ ↦ nonvac_nu) (Sum.inl j)
  have hmap : ∀ k : ℕ, (nonvac_measR b₀).map (nonvac_xiR b₀ (k + 1)) = nonvac_nu := fun k ↦ by
    rw [← hmap_φ, Measure.map_map (hm k) hφ]
    exact Measure.infinitePi_map_eval (fun _ ↦ nonvac_nu) (Sum.inr (k + 1))
  refine ⟨?_, hm0, hm, hmap0, hmap⟩
  let Y : Fin b₀ ⊕ ℕ → nonvac_OmegaR b₀ → Bool :=
    Sum.elim (nonvac_xiR0 b₀) (fun k ↦ nonvac_xiR b₀ (k + 1))
  have hmY : ∀ i, Measurable (Y i) := Sum.rec hm0 hm
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hmY]
  have hmarg : (fun i ↦ (nonvac_measR b₀).map (Y i)) = fun _ ↦ nonvac_nu := by
    funext i
    rcases i with j | k
    · exact hmap0 j
    · exact hmap k
  rw [hmarg, ← hmap_φ, Measure.map_map (measurable_pi_iff.2 hmY) hφ]
  have hcomp : ((fun ω (i : Fin b₀ ⊕ ℕ) ↦ Y i ω) ∘ φ) =
      fun ω (i : Fin b₀ ⊕ ℕ) ↦ ω (Sum.map id (· + 1) i) := by
    ext ω (j | k) <;> rfl
  rw [hcomp]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (Sum.map_injective.2 ⟨Function.injective_id, add_left_injective 1⟩)

private lemma proximalMap_zero_eq_self {φ : PrimalSpace 2 → EReal}
    (hφ : TauCeti.IsProper φ) (hfin : ∀ x, φ x ≠ ⊤) (x : PrimalSpace 2) :
    TauCeti.proximalMap φ 0 x = x := by
  have hbot : ∀ z, φ z ≠ ⊥ := (TauCeti.isProper_iff.1 hφ).1
  have hmem : x ∈ TauCeti.moreauYosidaResolvent φ 0 x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top x x, fun z _ ↦ ?_⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact le_rfl
    · have hed : edist x z ≠ 0 := mt edist_eq_zero.1 hzx.symm
      have hdiv : edist x z ^ 2 / (2 * (0 : ℝ≥0)) = ⊤ := by
        simp [ENNReal.div_zero (pow_ne_zero 2 hed)]
      rw [hdiv, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot z)]
      exact le_top
  have huniq : ∀ y ∈ TauCeti.moreauYosidaResolvent φ 0 x, y = x := by
    intro y hy
    by_contra hyx
    rw [TauCeti.mem_moreauYosidaResolvent_iff] at hy
    have hle := hy.2 x (edist_ne_top x x)
    have hed : edist x y ≠ 0 := mt edist_eq_zero.1 (Ne.symm hyx)
    have hdiv : edist x y ^ 2 / (2 * (0 : ℝ≥0)) = ⊤ := by
      simp [ENNReal.div_zero (pow_ne_zero 2 hed)]
    rw [hdiv, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot y)] at hle
    simp only [edist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero] at hle
    exact hfin x (top_le_iff.1 hle)
  rw [TauCeti.proximalMap_def]
  have hne : (TauCeti.moreauYosidaResolvent φ 0 x).Nonempty := ⟨x, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact huniq _ hne.some_mem

private lemma continuous_proxOp_nonvac_h (μ : ℝ) : Continuous (proxOp μ nonvac_h) := by
  have heq : proxOp μ nonvac_h = TauCeti.proximalMap nonvac_h μ.toNNReal :=
    funext (proxOp_def μ nonvac_h)
  rw [heq]
  by_cases hμ : 0 < μ
  · exact (TauCeti.lipschitzWith_proximalMap proper_nonvac_h convex_epigraph_nonvac_h
      lsc_nonvac_h (Real.toNNReal_pos.2 hμ)).continuous
  · push Not at hμ
    rw [Real.toNNReal_of_nonpos hμ,
      funext (proximalMap_zero_eq_self proper_nonvac_h
        (fun x ↦ by rw [nonvac_h_def]; exact EReal.coe_ne_top _))]
    exact continuous_id

private lemma continuous_proxOp_nonvac_g (μ : ℝ) :
    Continuous (proxOp μ (realToEReal nonvac_g)) := by
  have heq : proxOp μ (realToEReal nonvac_g) =
      TauCeti.proximalMap (realToEReal nonvac_g) μ.toNNReal :=
    funext (proxOp_def μ (realToEReal nonvac_g))
  rw [heq]
  by_cases hμ : 0 < μ
  · exact (TauCeti.lipschitzWith_proximalMap proper_realToEReal_nonvac_g
      convex_epigraph_realToEReal_nonvac_g lsc_realToEReal_nonvac_g
      (Real.toNNReal_pos.2 hμ)).continuous
  · push Not at hμ
    rw [Real.toNNReal_of_nonpos hμ,
      funext (proximalMap_zero_eq_self proper_realToEReal_nonvac_g
        (fun x ↦ by rw [realToEReal_apply]; exact EReal.coe_ne_top _))]
    exact continuous_id

private lemma continuous_mosspJointStep_nonvac (μ β : ℝ) :
    Continuous (Function.uncurry (mosspJointStep nonvac_h nonvac_g μ β)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalSpace 2) (PrimalSpace 2)
  have heq : Function.uncurry (mosspJointStep nonvac_h nonvac_g μ β) =
      fun p : JointSpace 2 × PrimalSpace 2 ↦
        let xNext := proxOp μ nonvac_h (p.1.snd - μ • p.2)
        e.symm (xNext, p.1.snd - β • (proxOp μ (realToEReal nonvac_g) p.1.snd - xNext)) := by
    ext ⟨w, G⟩
    rw [Function.uncurry_apply_pair, mosspJointStep_def, mosspStepX_apply,
      mosspStepZ_apply, mkJoint_def]
    rfl
  rw [heq]
  have hsnd : Continuous (fun p : JointSpace 2 × PrimalSpace 2 ↦ p.1.snd) :=
    continuous_snd.comp (e.continuous.comp continuous_fst)
  have hx : Continuous (fun p : JointSpace 2 × PrimalSpace 2 ↦
      proxOp μ nonvac_h (p.1.snd - μ • p.2)) :=
    (continuous_proxOp_nonvac_h μ).comp (hsnd.sub (continuous_snd.const_smul μ))
  have hz : Continuous (fun p : JointSpace 2 × PrimalSpace 2 ↦
      p.1.snd - β • (proxOp μ (realToEReal nonvac_g) p.1.snd -
        proxOp μ nonvac_h (p.1.snd - μ • p.2))) :=
    hsnd.sub ((((continuous_proxOp_nonvac_g μ).comp hsnd).sub hx).const_smul β)
  exact e.symm.continuous.comp (hx.prodMk hz)

private lemma continuous_adj_c_apply :
    Continuous (fun x : PrimalSpace 2 ↦ constraintAdjoint nonvac_c x (nonvac_c x)) := by
  have heq : (fun x : PrimalSpace 2 ↦ constraintAdjoint nonvac_c x (nonvac_c x)) =
      fun x : PrimalSpace 2 ↦
        ((Real.cos (x 0) / 2) * (Real.sin (x 0) / 2)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext x
    rw [constraintAdjoint_nonvac_c, nonvac_c_def]
    simp
  rw [heq]
  exact (((Real.continuous_cos.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).div_const 2).mul
    ((Real.continuous_sin.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).div_const 2)).smul
    continuous_const

private lemma measurable_joint_fst : Measurable (fun w : JointSpace 2 ↦ w.fst) :=
  (continuous_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalSpace 2)
      (PrimalSpace 2)).continuous).measurable

/-- All **MoSSP-P** iterates `mosspPIter ... k` are measurable on `nonvac_OmegaP`. -/
theorem measurable_nonvac_mosspPIter (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace 2) (k : ℕ) :
    Measurable (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k) := by
  let P_it := mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP
  let P_mom := polyakMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP
  suffices hpair : ∀ m, Measurable (fun ω : nonvac_OmegaP ↦ (P_it m ω, P_mom m ω)) from
    (hpair k).fst
  have hgrad := nonvac_isUnbiasedBoundedVarOracle.measurable_grad
  intro m
  induction m with
  | zero =>
    have heq : (fun ω : nonvac_OmegaP ↦ (P_it 0 ω, P_mom 0 ω)) =
        fun ω ↦ (w₀, ∇ (fun y ↦ nonvac_tf y (nonvac_xiP 0 ω)) w₀.fst) := by
      ext ω <;> simp [P_it, P_mom, mosspPIter_zero, polyakMomentum_zero]
    rw [heq]
    exact measurable_const.prodMk
      (hgrad.comp (measurable_const.prodMk (nonvac_isIIDSampleSeq.measurable 0)))
  | succ m ih =>
    have hw : Measurable (P_it m) := ih.fst
    have hs : Measurable (P_mom m) := ih.snd
    have hx : Measurable (fun ω ↦ (P_it m ω).fst) := measurable_joint_fst.comp hw
    have hS : Measurable (polyakPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g
        ρ μ α β w₀ nonvac_xiP m) := by
      have heq : polyakPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP m =
          fun ω ↦ P_mom m ω +
            ρ m • constraintAdjoint nonvac_c (P_it m ω).fst (nonvac_c (P_it m ω).fst) :=
        funext (polyakPenaltyEst_def _ _ _ _ _ _ _ _ _ _ m)
      rw [heq]
      exact hs.add ((continuous_adj_c_apply.measurable.comp hx).const_smul (ρ m))
    have hwNext : Measurable (P_it (m + 1)) := by
      have heq : P_it (m + 1) = fun ω ↦ Function.uncurry (mosspJointStep nonvac_h nonvac_g (μ m) β)
          (P_it m ω, polyakPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g
            ρ μ α β w₀ nonvac_xiP m ω) := by
        ext ω; dsimp only [P_it]; rw [mosspPIter_succ, Function.uncurry_apply_pair]
      rw [heq]
      exact (continuous_mosspJointStep_nonvac (μ m) β).measurable.comp (hw.prodMk hS)
    have hxNext : Measurable (fun ω ↦ (P_it (m + 1) ω).fst) := measurable_joint_fst.comp hwNext
    have hsNext : Measurable (P_mom (m + 1)) := by
      have heq : P_mom (m + 1) = fun ω ↦ (1 - α m) • P_mom m ω +
          α m • ∇ (fun y ↦ nonvac_tf y (nonvac_xiP (m + 1) ω)) (P_it (m + 1) ω).fst :=
        funext (polyakMomentum_succ _ _ _ _ _ _ _ _ _ _ m)
      rw [heq]
      exact (hs.const_smul (1 - α m)).add
        ((hgrad.comp (hxNext.prodMk (nonvac_isIIDSampleSeq.measurable (m + 1)))).const_smul (α m))
    exact hwNext.prodMk hsNext

/-- All **MoSSP-R** iterates `mosspRIter ... k` are measurable on `nonvac_OmegaR b₀`. -/
theorem measurable_nonvac_mosspRIter (b₀ : ℕ) (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace 2)
    (k : ℕ) :
    Measurable
      (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ (nonvac_xiR0 b₀)
        (nonvac_xiR b₀) k) := by
  let R_it := mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
    (nonvac_xiR0 b₀) (nonvac_xiR b₀)
  let R_mom := stormMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
    (nonvac_xiR0 b₀) (nonvac_xiR b₀)
  suffices hpair : ∀ m, Measurable (fun ω : nonvac_OmegaR b₀ ↦ (R_it m ω, R_mom m ω)) from
    (hpair k).fst
  have hgrad := nonvac_isUnbiasedBoundedVarOracle.measurable_grad
  have hiid := nonvac_isIIDStormSampleSeq b₀
  intro m
  induction m with
  | zero =>
    have heq : (fun ω : nonvac_OmegaR b₀ ↦ (R_it 0 ω, R_mom 0 ω)) =
        fun ω ↦ (w₀, (b₀ : ℝ)⁻¹ • ∑ j : Fin b₀,
          ∇ (fun y ↦ nonvac_tf y (nonvac_xiR0 b₀ j ω)) w₀.fst) := by
      ext ω <;> simp [R_it, R_mom, mosspRIter_zero, stormMomentum_zero]
    rw [heq]
    have hsum : Measurable (fun ω : nonvac_OmegaR b₀ ↦
        ∑ j : Fin b₀, ∇ (fun y ↦ nonvac_tf y (nonvac_xiR0 b₀ j ω)) w₀.fst) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hgrad.comp (measurable_const.prodMk (hiid.measurable_init j))
    exact measurable_const.prodMk (hsum.const_smul (b₀ : ℝ)⁻¹)
  | succ m ih =>
    have hw := ih.fst
    have hd := ih.snd
    have hx : Measurable (fun ω ↦ (R_it m ω).fst) := measurable_joint_fst.comp hw
    have hD : Measurable (stormPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
        (nonvac_xiR0 b₀) (nonvac_xiR b₀) m) := by
      have heq : stormPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
            (nonvac_xiR0 b₀) (nonvac_xiR b₀) m =
          fun ω ↦ R_mom m ω +
            ρ m • constraintAdjoint nonvac_c (R_it m ω).fst (nonvac_c (R_it m ω).fst) :=
        funext (stormPenaltyEst_def _ _ _ _ _ _ _ _ _ _ _ m)
      rw [heq]
      exact hd.add ((continuous_adj_c_apply.measurable.comp hx).const_smul (ρ m))
    have hwNext : Measurable (R_it (m + 1)) := by
      have heq : R_it (m + 1) = fun ω ↦ Function.uncurry (mosspJointStep nonvac_h nonvac_g (μ m) β)
          (R_it m ω, stormPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
            (nonvac_xiR0 b₀) (nonvac_xiR b₀) m ω) := by
        ext ω; dsimp only [R_it]; rw [mosspRIter_succ, Function.uncurry_apply_pair]
      rw [heq]
      exact (continuous_mosspJointStep_nonvac (μ m) β).measurable.comp (hw.prodMk hD)
    have hxNext : Measurable (fun ω ↦ (R_it (m + 1) ω).fst) := measurable_joint_fst.comp hwNext
    have hdNext : Measurable (R_mom (m + 1)) := by
      have heq : R_mom (m + 1) = fun ω ↦
          ∇ (fun y ↦ nonvac_tf y (nonvac_xiR b₀ (m + 1) ω)) (R_it (m + 1) ω).fst +
          (1 - α m) • (R_mom m ω -
            ∇ (fun y ↦ nonvac_tf y (nonvac_xiR b₀ (m + 1) ω)) (R_it m ω).fst) :=
        funext (stormMomentum_succ _ _ _ _ _ _ _ _ _ _ _ m)
      rw [heq]
      exact (hgrad.comp (hxNext.prodMk (hiid.measurable_step m))).add
        ((hd.sub (hgrad.comp (hx.prodMk (hiid.measurable_step m)))).const_smul (1 - α m))
    exact hwNext.prodMk hdNext

/-! ### Explicit Proximal Coordinates and Uniform Constraint Nonsingularity -/

private def softThresh (μ t : ℝ) : ℝ :=
  if μ < t then t - μ else if t < -μ then t + μ else 0

private lemma abs_softThresh_add_le {μ : ℝ} (hμ : 0 < μ) (t y : ℝ) :
    |softThresh μ t| + μ⁻¹ * (t - softThresh μ t) * (y - softThresh μ t) ≤ |y| := by
  dsimp only [softThresh]
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.2 h1), sub_sub_cancel, inv_mul_cancel₀ hμ.ne', one_mul]
    linarith [le_abs_self y]
  · rw [abs_of_neg (by linarith), show t - (t + μ) = -μ by ring, mul_neg, inv_mul_cancel₀ hμ.ne']
    linarith [neg_le_abs y]
  · push Not at h1 h2
    rw [abs_zero, zero_add, sub_zero, sub_zero]
    have habs : |μ⁻¹ * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_le_iff₀ hμ, mul_one]
      exact abs_le.2 ⟨h2, h1⟩
    calc μ⁻¹ * t * y ≤ |μ⁻¹ * t * y| := le_abs_self _
      _ = |μ⁻¹ * t| * |y| := abs_mul _ _
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right habs (abs_nonneg y)
      _ = |y| := one_mul _

/-- Explicit coordinate-0 formula `(prox_{μ h}(u))₀ = max 0 (u₀ - μ)` when `μ > 0` and `u₀ ≥ -μ`. -/
lemma proxOp_nonvac_h_coord0 {μ : ℝ} (hμ : 0 < μ) {u : PrimalSpace 2} (hu : -μ ≤ u 0) :
    (proxOp μ nonvac_h u) 0 = max 0 (u 0 - μ) := by
  let p : PrimalSpace 2 := vec2 (softThresh μ (u 0)) (softThresh μ (u 1))
  have hsub : μ⁻¹ • (u - p) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace 2)) nonvac_h p := by
    have heq : nonvac_h = fun y : PrimalSpace 2 ↦ ((|y 0| + |y 1| : ℝ) : EReal) :=
      funext nonvac_h_def
    rw [heq, TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      p, vec2_zero, vec2_one]
    linarith [abs_softThresh_add_le hμ (u 0) (y 0), abs_softThresh_add_le hμ (u 1) (y 1)]
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hsub' : ((μ.toNNReal : ℝ)⁻¹ • (u - p)) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace 2)) nonvac_h p := by
    rwa [Real.coe_toNNReal μ hμ.le]
  have hp_eq : p = proxOp μ nonvac_h u := by
    rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent proper_nonvac_h
      convex_epigraph_nonvac_h lsc_nonvac_h hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential proper_nonvac_h
      convex_epigraph_nonvac_h hτ]
    exact hsub'
  rw [← hp_eq]
  simp only [p, vec2_zero, softThresh]
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith)]
  · exfalso; linarith
  · push Not at h1
    rw [max_eq_left (by linarith)]

/-- Explicit coordinate-0 identity `(prox_{μ g}(z))₀ = z₀` when `μ > 0` (since `g` does not
depend on `x₀`). -/
lemma proxOp_nonvac_g_coord0 {μ : ℝ} (hμ : 0 < μ) (z : PrimalSpace 2) :
    (proxOp μ (realToEReal nonvac_g) z) 0 = z 0 := by
  let p : PrimalSpace 2 := vec2 (z 0) (softThresh (μ / 2) (z 1))
  have hcoe : realToEReal nonvac_g = fun y : PrimalSpace 2 ↦ (nonvac_g y : EReal) :=
    funext (realToEReal_apply nonvac_g)
  have hsub : μ⁻¹ • (z - p) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace 2)) (realToEReal nonvac_g) p := by
    rw [hcoe, TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [nonvac_g_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, p, vec2_zero, vec2_one, sub_self, mul_zero, zero_mul, zero_add]
    have h1 := abs_softThresh_add_le (half_pos hμ) (z 1) (y 1)
    have hdiv : (μ / 2)⁻¹ * (z 1 - softThresh (μ / 2) (z 1)) * (y 1 - softThresh (μ / 2) (z 1)) =
        2 * (μ⁻¹ * (z 1 - softThresh (μ / 2) (z 1)) * (y 1 - softThresh (μ / 2) (z 1))) := by
      field_simp [hμ.ne']
    linarith
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  have hsub' : ((μ.toNNReal : ℝ)⁻¹ • (z - p)) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace 2)) (realToEReal nonvac_g) p := by
    rwa [Real.coe_toNNReal μ hμ.le]
  have hp_eq : p = proxOp μ (realToEReal nonvac_g) z := by
    rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      proper_realToEReal_nonvac_g convex_epigraph_realToEReal_nonvac_g lsc_realToEReal_nonvac_g hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      proper_realToEReal_nonvac_g convex_epigraph_realToEReal_nonvac_g hτ]
    exact hsub'
  rw [← hp_eq]
  exact vec2_zero _ _

private lemma mu_mul_rho_le_of_stepBounds {ρ μ : ℕ → ℝ} {ρ₀ β : ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ 2 2 1 (1 / 2) β) (k : ℕ) :
    μ k * ρ k ≤ 1 / 18 := by
  have hrho0 := hb.pos_rho0
  have hrhok := hb.rho0_le k
  have hmuk := hb.pos_mu k
  have hle := hb.mu_mul_smooth_le k
  rw [penaltySmoothConst_def, tildeL_def] at hle
  have hrho_pos : 0 < ρ k := lt_of_lt_of_le hrho0 hrhok
  have hprod : (μ k * ρ k) * (9 / 2) ≤ μ k * (ρ k * (ρ₀⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2))) := by
    have : μ k * (ρ k * (ρ₀⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2))) =
        (μ k * ρ k) * (9 / 2) + μ k * ρ k * (ρ₀⁻¹ * 2) := by ring
    linarith [show 0 ≤ μ k * ρ k * (ρ₀⁻¹ * 2) by positivity]
  linarith

private lemma mosspJointStep_coord0_step {μ β : ℝ} {w : JointSpace 2} {G_est : PrimalSpace 2}
    (hμ : 0 < μ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hw : 0 ≤ w.fst 0 ∧ w.fst 0 ≤ w.snd 0 ∧ w.snd 0 ≤ 1 / 2)
    (hG_nn : 0 ≤ G_est 0) (hG_ub : μ * G_est 0 ≤ μ + w.snd 0) :
    let w' := mosspJointStep nonvac_h nonvac_g μ β w G_est
    0 ≤ w'.fst 0 ∧ w'.fst 0 ≤ w'.snd 0 ∧ w'.snd 0 ≤ 1 / 2 := by
  intro w'
  have hx' : w'.fst 0 = max 0 (w.snd 0 - μ * G_est 0 - μ) := by
    have heq : w'.fst = proxOp μ nonvac_h (w.snd - μ • G_est) := by
      dsimp only [w']; rw [mosspJointStep_fst, mosspStepX_apply]
    rw [heq, proxOp_nonvac_h_coord0 hμ]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hz' : w'.snd 0 = (1 - β) * w.snd 0 + β * w'.fst 0 := by
    have heq : w'.snd = w.snd - β • (proxOp μ (realToEReal nonvac_g) w.snd - w'.fst) := by
      dsimp only [w']; rw [mosspJointStep_snd, mosspStepZ_apply, mosspJointStep_fst]
    rw [heq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, proxOp_nonvac_g_coord0 hμ]
    ring
  have hx_nn : 0 ≤ w'.fst 0 := by rw [hx']; exact le_max_left _ _
  have hx_le_z : w'.fst 0 ≤ w.snd 0 := by
    rw [hx']; exact max_le (hw.1.trans hw.2.1) (by linarith [mul_nonneg hμ.le hG_nn])
  refine ⟨hx_nn, ?_, ?_⟩
  · rw [hz']; nlinarith
  · rw [hz']; nlinarith

private lemma nonsingular_nonvac_c_of_coord0 {x : PrimalSpace 2}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1 / 2) :
    (1 / 4 : ℝ) * ‖nonvac_c x‖ ≤ ‖constraintAdjoint nonvac_c x (nonvac_c x)‖ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hnorm_c : ‖nonvac_c x‖ = |Real.sin (x 0)| / 2 := by
    rw [nonvac_c_def, PiLp.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos h2]
  have hadj : constraintAdjoint nonvac_c x (nonvac_c x) =
      ((Real.cos (x 0) / 2) * (Real.sin (x 0) / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [constraintAdjoint_nonvac_c, nonvac_c_def]; simp
  have hnorm_adj : ‖constraintAdjoint nonvac_c x (nonvac_c x)‖ =
      (|Real.sin (x 0)| / 2) * (|Real.cos (x 0)| / 2) := by
    rw [hadj, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_mul, abs_div,
      abs_div, abs_of_pos h2]
    ring
  have hcos_lb : (1 / 2 : ℝ) ≤ |Real.cos (x 0)| := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x 0)
    have h2' : (1 / 2 : ℝ) ≤ 1 - x 0 ^ 2 / 2 := by nlinarith
    exact (h2'.trans h1).trans (le_abs_self _)
  rw [hnorm_c, hnorm_adj]
  have hsin_nn : 0 ≤ |Real.sin (x 0)| / 2 := by positivity
  nlinarith

private lemma grad0_nonvac_tf (x : PrimalSpace 2) (b : Bool) :
    (∇ (fun y ↦ nonvac_tf y b) x) 0 = Real.sin (x 0) / 8 := by
  rw [gradient_nonvac_tf]; cases b <;> simp

private lemma sin_bounds_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ Real.sin t ∧ Real.sin t ≤ t :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.two_le_pi]), Real.sin_le ht0⟩

private lemma penalty_coord0_ub {μ ρ x z m : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hμρ : μ * ρ ≤ 1 / 18)
    (hx : 0 ≤ x ∧ x ≤ z ∧ z ≤ 1 / 2) (hm : 0 ≤ m ∧ m ≤ 1 / 16) :
    0 ≤ m + ρ * (Real.cos x / 2 * (Real.sin x / 2)) ∧
      μ * (m + ρ * (Real.cos x / 2 * (Real.sin x / 2))) ≤ μ + z := by
  obtain ⟨hsin0, hsin_le⟩ := sin_bounds_half hx.1 (hx.2.1.trans hx.2.2)
  have hcos0 : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hcos1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hprod_nn : 0 ≤ Real.cos x / 2 * (Real.sin x / 2) :=
    mul_nonneg (div_nonneg hcos0 zero_le_two) (div_nonneg hsin0 zero_le_two)
  refine ⟨by nlinarith [hm.1, hρ.le], ?_⟩
  rw [mul_add]
  have hterm1 : μ * m ≤ μ := by nlinarith
  have hprod_trig : Real.cos x / 2 * (Real.sin x / 2) ≤ z / 4 := by nlinarith [hx.2.1]
  have hterm2 : μ * (ρ * (Real.cos x / 2 * (Real.sin x / 2))) ≤ z := by
    rw [← mul_assoc]
    nlinarith [mul_nonneg hμ.le hρ.le, hx.1, hx.2.1]
  linarith

/-- Coordinate-0 invariant `0 ≤ x^k₀ ≤ z^k₀ ≤ 1/2` along **MoSSP-P** trajectories. -/
theorem nonvac_mosspP_coord0_invariant {ρ μ α : ℕ → ℝ} {ρ₀ β : ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ 2 2 1 (1 / 2) β)
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    {w₀ : JointSpace 2} (hw₀ : 0 ≤ w₀.fst 0 ∧ w₀.fst 0 ≤ w₀.snd 0 ∧ w₀.snd 0 ≤ 1 / 2)
    (k : ℕ) (ω : nonvac_OmegaP) :
    let w := mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω
    let s := polyakMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω
    (0 ≤ w.fst 0 ∧ w.fst 0 ≤ w.snd 0 ∧ w.snd 0 ≤ 1 / 2) ∧ (0 ≤ s 0 ∧ s 0 ≤ 1 / 16) := by
  induction k with
  | zero =>
    dsimp only
    rw [mosspPIter_zero, polyakMomentum_zero, grad0_nonvac_tf]
    obtain ⟨hs0, hs1⟩ := sin_bounds_half hw₀.1 (hw₀.2.1.trans hw₀.2.2)
    exact ⟨hw₀, by linarith, by linarith⟩
  | succ k ih =>
    dsimp only
    rcases ih with ⟨hwk, hsk0, hsk1⟩
    set wk := mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω
    set sk := polyakMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω
    set Sk := polyakPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω
    have hSk0 : Sk 0 = sk 0 + ρ k * (Real.cos (wk.fst 0) / 2 * (Real.sin (wk.fst 0) / 2)) := by
      dsimp only [Sk, wk, sk]
      rw [polyakPenaltyEst_def, constraintAdjoint_nonvac_c, nonvac_c_def]
      simp
    obtain ⟨hG_nn, hG_ub⟩ := penalty_coord0_ub (hb.pos_mu k)
      (lt_of_lt_of_le hb.pos_rho0 (hb.rho0_le k)) (mu_mul_rho_le_of_stepBounds hb k)
      hwk ⟨hsk0, hsk1⟩
    rw [← hSk0] at hG_nn hG_ub
    have hstep := mosspJointStep_coord0_step (hb.pos_mu k) hb.pos_beta hb.beta_le_one hwk
      hG_nn hG_ub
    have hwNext :
        0 ≤ (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP
          (k + 1) ω).fst 0 ∧
        (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP (k + 1) ω).fst 0 ≤
          (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP
            (k + 1) ω).snd 0 ∧
        (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP
          (k + 1) ω).snd 0 ≤ 1 / 2 := by
      rw [mosspPIter_succ]; exact hstep
    refine ⟨hwNext, ?_, ?_⟩
    · rw [polyakMomentum_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad0_nonvac_tf]
      obtain ⟨hs0', _⟩ := sin_bounds_half hwNext.1 (hwNext.2.1.trans hwNext.2.2)
      obtain ⟨hα0, hα1⟩ := hα k
      nlinarith
    · rw [polyakMomentum_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, grad0_nonvac_tf]
      obtain ⟨_, hs1'⟩ := sin_bounds_half hwNext.1 (hwNext.2.1.trans hwNext.2.2)
      obtain ⟨hα0, hα1⟩ := hα k
      have hs1_bd : Real.sin ((mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
          nonvac_xiP (k + 1) ω).fst 0) / 8 ≤ 1 / 16 := by linarith [hwNext.2.1, hwNext.2.2]
      nlinarith

/-- **Assumption 2.3 (MoSSP-P)**: `nonvac_c` satisfies uniform constraint nonsingularity with
`δ = 1/4` along all **MoSSP-P** iterates. -/
theorem nonvac_nonsingular_mosspP {ρ μ α : ℕ → ℝ} {ρ₀ β : ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ 2 2 1 (1 / 2) β)
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    {w₀ : JointSpace 2} (hw₀ : 0 ≤ w₀.fst 0 ∧ w₀.fst 0 ≤ w₀.snd 0 ∧ w₀.snd 0 ≤ 1 / 2) :
    IsNonsingularAlongIterates nonvac_measP nonvac_c
      (fun k ω ↦ (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀ nonvac_xiP k ω).fst)
      (1 / 4) := by
  rw [isNonsingularAlongIterates_def]
  refine ⟨by norm_num, fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  have hinv := (nonvac_mosspP_coord0_invariant hb hα hw₀ k ω).1
  exact nonsingular_nonvac_c_of_coord0 hinv.1 (hinv.2.1.trans hinv.2.2)

/-- Coordinate-0 invariant `0 ≤ x^k₀ ≤ z^k₀ ≤ 1/2` along **MoSSP-R** trajectories (`b₀ ≥ 1`). -/
theorem nonvac_mosspR_coord0_invariant {b₀ : ℕ} (hb₀ : 0 < b₀) {ρ μ α : ℕ → ℝ} {ρ₀ β : ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ 2 2 1 (1 / 2) β)
    {w₀ : JointSpace 2} (hw₀ : 0 ≤ w₀.fst 0 ∧ w₀.fst 0 ≤ w₀.snd 0 ∧ w₀.snd 0 ≤ 1 / 2)
    (k : ℕ) (ω : nonvac_OmegaR b₀) :
    let w := mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
      (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω
    let d := stormMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
      (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω
    (0 ≤ w.fst 0 ∧ w.fst 0 ≤ w.snd 0 ∧ w.snd 0 ≤ 1 / 2) ∧ d 0 = Real.sin (w.fst 0) / 8 := by
  induction k with
  | zero =>
    dsimp only
    rw [mosspRIter_zero, stormMomentum_zero]
    refine ⟨hw₀, ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin b₀, ∇ (fun y ↦ nonvac_tf y (nonvac_xiR0 b₀ j ω)) w₀.fst) 0 =
        (b₀ : ℝ) * (Real.sin (w₀.fst 0) / 8) := by
      have hcoord : ∀ s : Finset (Fin b₀),
          (∑ j ∈ s, ∇ (fun y ↦ nonvac_tf y (nonvac_xiR0 b₀ j ω)) w₀.fst) 0 =
            ∑ j ∈ s, (∇ (fun y ↦ nonvac_tf y (nonvac_xiR0 b₀ j ω)) w₀.fst) 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hcoord]
      simp [grad0_nonvac_tf]
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hb₀.ne')]
  | succ k ih =>
    dsimp only
    rcases ih with ⟨hwk, hdk⟩
    set wk := mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
      (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω
    set dk := stormMomentum nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
      (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω
    set Dk := stormPenaltyEst nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
      (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω
    obtain ⟨hsin0, hsin_le⟩ := sin_bounds_half hwk.1 (hwk.2.1.trans hwk.2.2)
    have hdk_bd : 0 ≤ dk 0 ∧ dk 0 ≤ 1 / 16 := by
      rw [hdk]; exact ⟨by linarith, by linarith [hwk.2.1, hwk.2.2]⟩
    have hDk0 : Dk 0 = dk 0 + ρ k * (Real.cos (wk.fst 0) / 2 * (Real.sin (wk.fst 0) / 2)) := by
      dsimp only [Dk, wk, dk]
      rw [stormPenaltyEst_def, constraintAdjoint_nonvac_c, nonvac_c_def]
      simp
    obtain ⟨hG_nn, hG_ub⟩ := penalty_coord0_ub (hb.pos_mu k)
      (lt_of_lt_of_le hb.pos_rho0 (hb.rho0_le k)) (mu_mul_rho_le_of_stepBounds hb k)
      hwk hdk_bd
    rw [← hDk0] at hG_nn hG_ub
    have hstep := mosspJointStep_coord0_step (hb.pos_mu k) hb.pos_beta hb.beta_le_one hwk
      hG_nn hG_ub
    have hwNext : 0 ≤ (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
          (nonvac_xiR0 b₀) (nonvac_xiR b₀) (k + 1) ω).fst 0 ∧
        (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
          (nonvac_xiR0 b₀) (nonvac_xiR b₀) (k + 1) ω).fst 0 ≤
          (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
            (nonvac_xiR0 b₀) (nonvac_xiR b₀) (k + 1) ω).snd 0 ∧
        (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
          (nonvac_xiR0 b₀) (nonvac_xiR b₀) (k + 1) ω).snd 0 ≤ 1 / 2 := by
      rw [mosspRIter_succ]; exact hstep
    refine ⟨hwNext, ?_⟩
    rw [stormMomentum_succ]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, grad0_nonvac_tf]
    change Real.sin ((mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
        (nonvac_xiR0 b₀) (nonvac_xiR b₀) (k + 1) ω).fst 0) / 8 +
      (1 - α k) * (dk 0 - Real.sin (wk.fst 0) / 8) = _
    rw [hdk]
    ring

/-- **Assumption 2.3 (MoSSP-R)**: `nonvac_c` satisfies uniform constraint nonsingularity with
`δ = 1/4` along all **MoSSP-R** iterates (`b₀ ≥ 1`). -/
theorem nonvac_nonsingular_mosspR {b₀ : ℕ} (hb₀ : 0 < b₀) {ρ μ α : ℕ → ℝ} {ρ₀ β : ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ 2 2 1 (1 / 2) β)
    {w₀ : JointSpace 2} (hw₀ : 0 ≤ w₀.fst 0 ∧ w₀.fst 0 ≤ w₀.snd 0 ∧ w₀.snd 0 ≤ 1 / 2) :
    IsNonsingularAlongIterates (nonvac_measR b₀) nonvac_c
      (fun k ω ↦ (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β w₀
        (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω).fst)
      (1 / 4) := by
  rw [isNonsingularAlongIterates_def]
  refine ⟨by norm_num, fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  have hinv := (nonvac_mosspR_coord0_invariant hb₀ (α := α) hb hw₀ k ω).1
  exact nonsingular_nonvac_c_of_coord0 hinv.1 (hinv.2.1.trans hinv.2.2)

/-! ### Explicit `K^{1/4}` Polyak and `K^{1/3}` STORM Parameter Schedules -/

private lemma nonvac_w₀_in_invariant_box :
    0 ≤ nonvac_w₀.fst 0 ∧ nonvac_w₀.fst 0 ≤ nonvac_w₀.snd 0 ∧ nonvac_w₀.snd 0 ≤ 1 / 2 := by
  simp only [nonvac_w₀_def, mkJoint_fst, mkJoint_snd, PiLp.smul_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte]
  norm_num

/-- Explicit `K^{1/4}` Polyak schedule satisfying `HasMonotoneStepBounds`, `HasPolyakCoupling`,
and `IsNonsingularAlongIterates` for every `K ≥ 1`. -/
theorem nonvac_polyak_schedule_witness {K : ℕ} (hK : 1 ≤ K) :
    ∃ (ρ μ α : ℕ → ℝ) (β : ℝ),
      HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) β ∧
      HasPolyakCoupling ρ μ α 2 2 2 1 (1 / 2) ∧
      IsNonsingularAlongIterates nonvac_measP nonvac_c
        (fun k ω ↦ (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β nonvac_w₀
          nonvac_xiP k ω).fst)
        (1 / 4) := by
  let r : ℝ := (K : ℝ) ^ (1 / 4 : ℝ)
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hr : 1 ≤ r := Real.one_le_rpow hK_real (by norm_num)
  have hr_pos : 0 < r := by linarith
  have hr_inv_pos : 0 < r⁻¹ := inv_pos.2 hr_pos
  have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hr_inv_sq_le : r⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hr_inv_pos.le hr_inv_le
  let ρ : ℕ → ℝ := fun _ ↦ 2 * r
  let μ : ℕ → ℝ := fun _ ↦ (1 / 80 : ℝ) * r⁻¹ ^ 2
  let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ) * r⁻¹ ^ 2
  have hb : HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) 1 := by
    refine ⟨by norm_num, fun _ ↦ by dsimp [ρ]; linarith, fun _ ↦ le_rfl,
      fun _ ↦ by dsimp [μ]; positivity, fun _ ↦ le_rfl, fun _ ↦ ?_, by norm_num, le_rfl⟩
    dsimp [μ, ρ]
    rw [penaltySmoothConst_def, tildeL_def]
    have hprod : ((1 / 80 : ℝ) * r⁻¹ ^ 2) * (2 * r * (2⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2))) =
        (11 / 80 : ℝ) * r⁻¹ := by
      have : r⁻¹ ^ 2 * r = r⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]
      calc ((1 / 80 : ℝ) * r⁻¹ ^ 2) * (2 * r * (2⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2)))
          = (11 / 80 : ℝ) * (r⁻¹ ^ 2 * r) := by ring
        _ = (11 / 80 : ℝ) * r⁻¹ := by rw [this]
    rw [hprod]
    linarith
  have hc : HasPolyakCoupling ρ μ α 2 2 2 1 (1 / 2) := by
    have hμ_inv : (2 * ((1 / 80 : ℝ) * r⁻¹ ^ 2))⁻¹ = 40 * r ^ 2 := by
      rw [show 2 * ((1 / 80 : ℝ) * r⁻¹ ^ 2) = (1 / 40 : ℝ) * r⁻¹ ^ 2 by ring,
        mul_inv, inv_pow, inv_inv]
      norm_num
    refine ⟨fun _ ↦ by dsimp [α]; positivity, fun _ ↦ by dsimp [α]; linarith, fun _ ↦ ?_,
      fun _ ↦ ?_⟩
    · dsimp [α, μ]
      have hα_inv : ((1 / 2 : ℝ) * r⁻¹ ^ 2)⁻¹ = 2 * r ^ 2 := by
        rw [mul_inv, inv_pow, inv_inv]; norm_num
      rw [hα_inv, hμ_inv]
      nlinarith
    · dsimp [ρ, μ, α]
      rw [penaltySmoothConst_def, tildeL_def, hμ_inv]
      have hdiv : 2 / ((1 / 2 : ℝ) * r⁻¹ ^ 2) * 2 ^ 2 = 16 * r ^ 2 := by
        rw [div_eq_mul_inv, mul_inv, inv_pow, inv_inv]; ring
      rw [hdiv]
      have hr_le_sq : r ≤ r ^ 2 := by nlinarith
      nlinarith
  refine ⟨ρ, μ, α, 1, hb, hc,
    nonvac_nonsingular_mosspP hb (fun k ↦ ⟨(hc.pos_alpha k).le, (hc.alpha_lt_one k).le⟩)
      nonvac_w₀_in_invariant_box⟩

/-- Explicit `K^{1/3}` STORM schedule satisfying `HasMonotoneStepBounds`, `HasStormCoupling`,
and `IsNonsingularAlongIterates` for every `K ≥ 1` and `b₀ ≥ 1`. -/
theorem nonvac_storm_schedule_witness {K : ℕ} (hK : 1 ≤ K) {b₀ : ℕ} (hb₀ : 0 < b₀) :
    ∃ (ρ μ α : ℕ → ℝ) (β : ℝ),
      HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) β ∧
      HasStormCoupling μ α 2 ∧
      IsNonsingularAlongIterates (nonvac_measR b₀) nonvac_c
        (fun k ω ↦ (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β nonvac_w₀
          (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω).fst)
        (1 / 4) := by
  let s : ℝ := (K : ℝ) ^ (1 / 3 : ℝ)
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hs : 1 ≤ s := Real.one_le_rpow hK_real (by norm_num)
  have hs_pos : 0 < s := by linarith
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.2 hs_pos
  have hs_inv_sq_le : s⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hs_inv_pos.le (inv_le_one_of_one_le₀ hs)
  let ρ : ℕ → ℝ := fun _ ↦ 2 * s
  let μ : ℕ → ℝ := fun _ ↦ (1 / 64 : ℝ) * s⁻¹
  let α : ℕ → ℝ := fun _ ↦ (1 / 32 : ℝ) * s⁻¹ ^ 2
  have hb : HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) 1 := by
    refine ⟨by norm_num, fun _ ↦ by dsimp [ρ]; linarith, fun _ ↦ le_rfl,
      fun _ ↦ by dsimp [μ]; positivity, fun _ ↦ le_rfl, fun _ ↦ ?_, by norm_num, le_rfl⟩
    dsimp [μ, ρ]
    rw [penaltySmoothConst_def, tildeL_def]
    have hprod : ((1 / 64 : ℝ) * s⁻¹) * (2 * s * (2⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2))) =
        (11 / 64 : ℝ) := by
      calc ((1 / 64 : ℝ) * s⁻¹) * (2 * s * (2⁻¹ * 2 + 2 ^ 2 + 1 * (1 / 2)))
          = (11 / 64 : ℝ) * (s⁻¹ * s) := by ring
        _ = 11 / 64 := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
    rw [hprod]
    norm_num
  have hc : HasStormCoupling μ α 2 := by
    refine ⟨fun _ ↦ by dsimp [α]; positivity, fun _ ↦ by dsimp [α]; linarith, fun _ ↦ ?_⟩
    dsimp [μ, α]
    ring_nf
    exact le_rfl
  refine ⟨ρ, μ, α, 1, hb, hc,
    nonvac_nonsingular_mosspR hb₀ hb nonvac_w₀_in_invariant_box⟩

/-- **Joint Non-Vacuity Theorem**: for every `K ≥ 1` and initial batch size `b₀ ≥ 1`, the 2D
nonconvex constrained stochastic DC instance `(nonvac_f, nonvac_c, nonvac_h, nonvac_g, nonvac_tf)`
jointly satisfies Assumptions 2.1, 2.2, 2.3, and 3.1, i.i.d. sample laws, and both `K^{1/4}` Polyak
and `K^{1/3}` STORM schedules with uniform constraint nonsingularity along all iterates. -/
theorem nonvac_joint_schedules_witness {K : ℕ} (hK : 1 ≤ K) {b₀ : ℕ} (hb₀ : 0 < b₀) :
    HasBoundedSmoothComponents nonvac_f nonvac_c nonvac_h nonvac_g 2 (1 / 2) 1 2 ∧
    IsUnbiasedBoundedVarOracle nonvac_nu nonvac_tf nonvac_f (1 / 4) ∧
    IsMeanSquaredSmoothOracle nonvac_nu nonvac_tf 2 ∧
    IsIIDSampleSeq nonvac_measP nonvac_nu nonvac_xiP ∧
    IsIIDStormSampleSeq (nonvac_measR b₀) nonvac_nu (nonvac_xiR0 b₀) (nonvac_xiR b₀) ∧
    (∃ (ρ μ α : ℕ → ℝ) (β : ℝ),
      HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) β ∧
      HasPolyakCoupling ρ μ α 2 2 2 1 (1 / 2) ∧
      IsNonsingularAlongIterates nonvac_measP nonvac_c
        (fun k ω ↦ (mosspPIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β nonvac_w₀
          nonvac_xiP k ω).fst)
        (1 / 4)) ∧
    (∃ (ρ μ α : ℕ → ℝ) (β : ℝ),
      HasMonotoneStepBounds ρ μ 2 2 2 1 (1 / 2) β ∧
      HasStormCoupling μ α 2 ∧
      IsNonsingularAlongIterates (nonvac_measR b₀) nonvac_c
        (fun k ω ↦ (mosspRIter nonvac_tf nonvac_c nonvac_h nonvac_g ρ μ α β nonvac_w₀
          (nonvac_xiR0 b₀) (nonvac_xiR b₀) k ω).fst)
        (1 / 4)) :=
  ⟨nonvac_hasBoundedSmoothComponents,
   nonvac_isUnbiasedBoundedVarOracle,
   nonvac_isMeanSquaredSmoothOracle,
   nonvac_isIIDSampleSeq,
   nonvac_isIIDStormSampleSeq b₀,
   nonvac_polyak_schedule_witness hK,
   nonvac_storm_schedule_witness hK hb₀⟩

end Papers.arxiv_2605_29635

end
