module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Minimax Problem Classes, Danskin Differentiability, and Moreau Envelope

Formalizes the Section 2 minimax problem classes, auxiliary subclasses, Danskin differentiability,
weak convexity, and Moreau-envelope stationarity from Qihao Zhou, "Tight Stochastic Condition-Number
Dependence in Nonconvex-Strongly-Concave Minimax Optimization" (`arXiv:2609.30877v1`):

1. **Euclidean minimax carriers, gradients, and coordinate support**: `MinimaxProblem`,
   `jointUncurry`, `gradX`, `gradY`, `jointGrad`, `crossSecondDeriv`, and `vecSupp` on
   `EuclideanSpace ℝ (Fin dx)` and `EuclideanSpace ℝ (Fin dy)` with `WithLp 2` joint Euclidean
   geometry.
2. **Smooth strongly concave minimax problem classes**: `IsAdmissibleDomain`,
   `IsJointlySmoothOn`, `IsStronglyConcaveInY`,
   `primalFun`, `dualMaximizer`, `HasPrimalGapBound`, `InClassF`,
   `IsBoundedBox`, `IsJointlyC2On`, `pdGap`, `InClassM`, and `InClassC`.
3. **Danskin differentiability, weak convexity, and Moreau envelope**: unique dual maximizer
   existence and continuity, Danskin gradient identity `∇Φ(x) = ∇_x f(x, y^*(x))`, global
   `L`-weak convexity of `primalFun`, Moreau envelope `moreauEnvPhi` with
   proximal point `proxPhi` and proximal gradient formula `∇Φ_{1/(2L)}(x) = 2L(x - z) = ∇Φ(z)`, and
   cross-derivative Lipschitz bounds.

## Main declarations

* `Papers.arxiv_2609_30877.MinimaxProblem`, `Papers.arxiv_2609_30877.gradX`,
  `Papers.arxiv_2609_30877.gradY`,
  `Papers.arxiv_2609_30877.jointGrad`, `Papers.arxiv_2609_30877.crossSecondDeriv`,
  `Papers.arxiv_2609_30877.vecSupp`
* `Papers.arxiv_2609_30877.IsAdmissibleDomain`, `Papers.arxiv_2609_30877.IsJointlySmoothOn`,
  `Papers.arxiv_2609_30877.IsStronglyConcaveInY`, `Papers.arxiv_2609_30877.primalFun`,
  `Papers.arxiv_2609_30877.dualMaximizer`, `Papers.arxiv_2609_30877.HasPrimalGapBound`,
  `Papers.arxiv_2609_30877.InClassF`
* `Papers.arxiv_2609_30877.IsBoundedBox`, `Papers.arxiv_2609_30877.IsJointlyC2On`,
  `Papers.arxiv_2609_30877.pdGap`,
  `Papers.arxiv_2609_30877.InClassM`, `Papers.arxiv_2609_30877.InClassC`,
  `Papers.arxiv_2609_30877.InClassM.inClassF`,
  `Papers.arxiv_2609_30877.InClassC.inClassM`
* `Papers.arxiv_2609_30877.hasGradientAt_primalFun`,
  `Papers.arxiv_2609_30877.gradient_primalFun`,
  `Papers.arxiv_2609_30877.isWeaklyConvex_primalFun`, `Papers.arxiv_2609_30877.moreauEnvPhi`,
  `Papers.arxiv_2609_30877.proxPhi`, `Papers.arxiv_2609_30877.gradient_moreauEnvPhi`,
  `Papers.arxiv_2609_30877.gradient_primalFun_proxPhi`

## Source correspondence

* `\label{sec:prelim}`, `\label{eq:problem}`: `MinimaxProblem`, `vecSupp`, `gradX`, `gradY`,
  `jointGrad`.
* `\label{asm:domain}`: `IsAdmissibleDomain`.
* `\label{asm:smooth}`: `IsJointlySmoothOn`, `continuousOn_gradX_of_isJointlySmoothOn`,
  `continuousOn_gradY_of_isJointlySmoothOn`.
* `\label{asm:concave}`: `IsStronglyConcaveInY`, `le_add_inner_gradY_sub_half_norm_sq`,
  `isStronglyConcaveInY_iff_grad_ineq`.
* `\label{asm:gap}`: `primalFun`, `dualMaximizer`, `HasPrimalGapBound`, `InClassF`,
  `existsUnique_isMaxOn_dual`, `hasGradientAt_primalFun`, `gradient_primalFun`.
* `\label{eq:pdgap}`, `\label{eq:envelope}`: `IsBoundedBox`, `IsJointlyC2On`, `pdGap`, `InClassM`,
  `InClassM.inClassF`, `isWeaklyConvex_primalFun`, `moreauEnvPhi`, `proxPhi`,
  `gradient_moreauEnvPhi`, `gradient_primalFun_proxPhi`.
* `\label{app:gradient-tight}`: `crossSecondDeriv`, `InClassC`, `InClassC.inClassM`,
  `norm_gradX_sub_le_of_norm_crossSecondDeriv_le`,
  `norm_gradY_sub_le_of_norm_crossSecondDeriv_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Carriers, Coordinate Support, and Partial/Joint Gradients -/

section Carriers

/-- A finite-dimensional minimax optimization problem `min_{x ∈ ℝ^{dx}} max_{y ∈ Y} f(x, y)` on
canonical Euclidean spaces `EuclideanSpace ℝ (Fin dx)` and `EuclideanSpace ℝ (Fin dy)`. -/
@[ext]
structure MinimaxProblem (dx dy : ℕ) where
  /-- The feasible dual set `Y ⊆ ℝ^{dy}`. -/
  Y : Set (EuclideanSpace ℝ (Fin dy))
  /-- The minimax objective `f : ℝ^{dx} → ℝ^{dy} → ℝ`. -/
  f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ

/-- Coordinate support `{i : Fin d | v i ≠ 0}` of a Euclidean vector `v ∈ ℝ^d`. -/
def vecSupp {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Set (Fin d) :=
  {i : Fin d | v i ≠ 0}

/-- Definitional unfolding of `vecSupp`. -/
theorem vecSupp_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecSupp v = {i : Fin d | v i ≠ 0} := rfl

@[simp, grind =]
theorem mem_vecSupp_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {i : Fin d} :
    i ∈ vecSupp v ↔ v i ≠ 0 := Iff.rfl

@[simp]
theorem vecSupp_zero {d : ℕ} : vecSupp (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by
  ext i; simp

@[simp]
theorem vecSupp_eq_empty_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    vecSupp v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ vecSupp v := hi
    rw [h] at hmem
    exact hmem
  · rintro rfl
    exact vecSupp_zero

/-- Vanishing of coordinate `i` outside `vecSupp v`. -/
theorem apply_eq_zero_of_notMem_vecSupp {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : i ∉ vecSupp v) : v i = 0 :=
  not_not.mp hi

/-- Negation preserves coordinate support. -/
@[simp]
theorem vecSupp_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecSupp (-v) = vecSupp v := by
  ext i; simp

/-- Scalar multiplication shrinks coordinate support. -/
theorem vecSupp_smul_subset {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    vecSupp (c • v) ⊆ vecSupp v := by
  intro i hi
  simp only [mem_vecSupp_iff, PiLp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hi ⊢
  exact hi.2

/-- Support of a sum is contained in the union of supports. -/
theorem vecSupp_add_subset {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    vecSupp (u + v) ⊆ vecSupp u ∪ vecSupp v := by
  intro i hi
  simp only [mem_vecSupp_iff, PiLp.add_apply, mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- Projection onto an extended-real box containing the origin preserves zero coordinates, hence
shrinks `vecSupp`. -/
theorem vecSupp_extendedEuclideanBoxProj_subset {d : ℕ} {l u : Fin d → EReal}
    (h0 : ∀ i, l i ≤ (0 : EReal) ∧ (0 : EReal) ≤ u i) (y : EuclideanSpace ℝ (Fin d)) :
    vecSupp (BoxProjection.extendedEuclideanBoxProj l u y) ⊆ vecSupp y := by
  intro i hi
  rw [mem_vecSupp_iff] at hi ⊢
  intro hy0
  apply hi
  rw [BoxProjection.extendedEuclideanBoxProj_apply, hy0]
  exact BoxProjection.extendedScalarBoxProj_eq_self (h0 i)

/-- Joint objective `z ↦ f z.1 z.2` on the `L²` product space
`WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))`. -/
def jointUncurry {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) : ℝ :=
  f (WithLp.ofLp z).1 (WithLp.ofLp z).2

/-- Definitional unfolding of `jointUncurry`. -/
theorem jointUncurry_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) :
    jointUncurry f z = f (WithLp.ofLp z).1 (WithLp.ofLp z).2 := rfl

@[simp, grind =]
theorem jointUncurry_toLp {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    jointUncurry f (WithLp.toLp 2 (x, y)) = f x y := rfl

/-- Partial primal gradient `∇_x f(x, y)` in `EuclideanSpace ℝ (Fin dx)`. -/
def gradX {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin dx) :=
  ∇ (fun w ↦ f w y) x

/-- Definitional unfolding of `gradX`. -/
theorem gradX_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    gradX f x y = ∇ (fun w ↦ f w y) x := rfl

/-- Partial dual gradient `∇_y f(x, y)` in `EuclideanSpace ℝ (Fin dy)`. -/
def gradY {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin dy) :=
  ∇ (f x) y

/-- Definitional unfolding of `gradY`. -/
theorem gradY_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    gradY f x y = ∇ (f x) y := rfl

/-- Joint gradient `∇ f(x, y)` in
`WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))`. -/
def jointGrad {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
  ∇ (jointUncurry f) (WithLp.toLp 2 (x, y))

/-- Definitional unfolding of `jointGrad`. -/
theorem jointGrad_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    jointGrad f x y = ∇ (jointUncurry f) (WithLp.toLp 2 (x, y)) := rfl

/-- Cross second derivative `∇²_{xy} f(x, y) : ℝ^{dy} →L[ℝ] ℝ^{dx}`, defined as the Fréchet
derivative of `y' ↦ gradX f x y'` at `y`. -/
def crossSecondDeriv {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin dy) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
  fderiv ℝ (fun y' ↦ gradX f x y') y

/-- Definitional unfolding of `crossSecondDeriv`. -/
theorem crossSecondDeriv_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    crossSecondDeriv f x y = fderiv ℝ (fun y' ↦ gradX f x y') y := rfl

/-- Identification of `gradX f x y` from an explicit `HasGradientAt` witness. -/
theorem HasGradientAt.gradX_eq {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {x gx : EuclideanSpace ℝ (Fin dx)} {y : EuclideanSpace ℝ (Fin dy)}
    (h : HasGradientAt (fun w ↦ f w y) gx x) : gradX f x y = gx :=
  h.gradient

/-- Identification of `gradY f x y` from an explicit `HasGradientAt` witness. -/
theorem HasGradientAt.gradY_eq {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} {y gy : EuclideanSpace ℝ (Fin dy)}
    (h : HasGradientAt (f x) gy y) : gradY f x y = gy :=
  h.gradient

/-- Squared Euclidean norm of a `WithLp 2` pair equals the sum of squared component norms. -/
@[simp]
theorem norm_toLp_prod_sq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : X) (y : Y) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y))

private lemma differentiableAt_jointUncurry_iff {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} {y : EuclideanSpace ℝ (Fin dy)} :
    DifferentiableAt ℝ (jointUncurry f) (WithLp.toLp 2 (x, y)) ↔
      DifferentiableAt ℝ (Function.uncurry f) (x, y) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))
  constructor
  · intro hd
    have heq : Function.uncurry f = jointUncurry f ∘ e.symm := rfl
    rw [heq]
    exact hd.comp (x, y) e.symm.differentiableAt
  · intro hd
    have heq : jointUncurry f = Function.uncurry f ∘ e := rfl
    rw [heq]
    exact hd.comp (WithLp.toLp 2 (x, y)) e.differentiableAt

/-- At any point `(x, y)` where `Function.uncurry f` is Fréchet differentiable, `x' ↦ f x' y` has
gradient `gradX f x y`, `y' ↦ f x y'` has gradient `gradY f x y`, and
`jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y)`. -/
theorem hasGradientAt_slices_and_jointGrad_eq {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} {y : EuclideanSpace ℝ (Fin dy)}
    (hd : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasGradientAt (fun w ↦ f w y) (gradX f x y) x ∧
      HasGradientAt (f x) (gradY f x y) y ∧
      HasGradientAt (jointUncurry f)
        (WithLp.toLp 2 (gradX f x y, gradY f x y)) (WithLp.toLp 2 (x, y)) ∧
      jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y) := by
  have hdj : DifferentiableAt ℝ (jointUncurry f) (WithLp.toLp 2 (x, y)) :=
    differentiableAt_jointUncurry_iff.mpr hd
  have hgj : HasGradientAt (jointUncurry f) (jointGrad f x y) (WithLp.toLp 2 (x, y)) :=
    hdj.hasGradientAt
  have hfj : HasFDerivAt (jointUncurry f) (innerSL ℝ (jointGrad f x y)) (WithLp.toLp 2 (x, y)) :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgj
  set gx₀ : EuclideanSpace ℝ (Fin dx) := (WithLp.ofLp (jointGrad f x y)).1
  set gy₀ : EuclideanSpace ℝ (Fin dy) := (WithLp.ofLp (jointGrad f x y)).2
  let ιx : EuclideanSpace ℝ (Fin dx) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ _ _)
  let ιy : EuclideanSpace ℝ (Fin dy) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ _ _)
  have hpathx : HasFDerivAt (fun w ↦ WithLp.toLp 2 (w, y)) ιx x := by
    have hadd : (fun w ↦ WithLp.toLp 2 (w, y)) = fun w ↦ ιx w + WithLp.toLp 2 (0, y) := by
      funext w; apply (WithLp.equiv 2 _).injective; simp [ιx]
    exact hadd ▸ ιx.hasFDerivAt.add_const _
  have hpathy : HasFDerivAt (fun w ↦ WithLp.toLp 2 (x, w)) ιy y := by
    have hadd : (fun w ↦ WithLp.toLp 2 (x, w)) = fun w ↦ ιy w + WithLp.toLp 2 (x, 0) := by
      funext w; apply (WithLp.equiv 2 _).injective; simp [ιy]
    exact hadd ▸ ιy.hasFDerivAt.add_const _
  have hfx : HasFDerivAt (fun w ↦ f w y) (innerSL ℝ gx₀) x := by
    refine (hfj.comp x hpathx).congr_fderiv ?_
    ext u; simp [ιx, gx₀, WithLp.prod_inner_apply]
  have hfy : HasFDerivAt (f x) (innerSL ℝ gy₀) y := by
    refine (hfj.comp y hpathy).congr_fderiv ?_
    ext v; simp [ιy, gy₀, WithLp.prod_inner_apply]
  have hgx : HasGradientAt (fun w ↦ f w y) gx₀ x :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfx
  have hgy : HasGradientAt (f x) gy₀ y :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfy
  have hgx_eq : gradX f x y = gx₀ := hgx.gradient
  have hgy_eq : gradY f x y = gy₀ := hgy.gradient
  have hj_eq : jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y) := by
    rw [hgx_eq, hgy_eq]
  exact ⟨hgx_eq ▸ hgx, hgy_eq ▸ hgy, hj_eq ▸ hgj, hj_eq⟩

end Carriers

/-! ### 2. Standing Assumptions and Problem Classes `F(L, μ, Δ)`, `M(L, μ, G)`, `C(L, μ, G)` -/

section ProblemClasses

/-- Standing dual-domain admissibility condition: `Y` is nonempty, closed, convex, and contains `0`.
-/
def IsAdmissibleDomain {dy : ℕ} (Y : Set (EuclideanSpace ℝ (Fin dy))) : Prop :=
  Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y

/-- Definitional unfolding of `IsAdmissibleDomain`. -/
theorem isAdmissibleDomain_def {dy : ℕ} (Y : Set (EuclideanSpace ℝ (Fin dy))) :
    IsAdmissibleDomain Y =
      (Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y) := rfl

@[simp, grind =]
theorem isAdmissibleDomain_iff {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))} :
    IsAdmissibleDomain Y ↔
      Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y := Iff.rfl

/-- `Y` is nonempty under `IsAdmissibleDomain Y`. -/
theorem IsAdmissibleDomain.nonempty {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h : IsAdmissibleDomain Y) : Y.Nonempty := h.1

/-- `Y` is closed under `IsAdmissibleDomain Y`. -/
theorem IsAdmissibleDomain.isClosed {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h : IsAdmissibleDomain Y) : IsClosed Y := h.2.1

/-- `Y` is convex under `IsAdmissibleDomain Y`. -/
theorem IsAdmissibleDomain.convex {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h : IsAdmissibleDomain Y) : Convex ℝ Y := h.2.2.1

/-- The origin belongs to `Y` under `IsAdmissibleDomain Y`. -/
theorem IsAdmissibleDomain.zero_mem {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h : IsAdmissibleDomain Y) : (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y := h.2.2.2

/-- Convenient constructor for `IsAdmissibleDomain` from closedness, convexity, and `0 ∈ Y`. -/
theorem IsAdmissibleDomain.of_closed_convex_zero_mem {dy : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hcl : IsClosed Y) (hcv : Convex ℝ Y) (h0 : (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y) :
    IsAdmissibleDomain Y :=
  ⟨⟨0, h0⟩, hcl, hcv, h0⟩

/-- Joint `L`-smoothness of `f` on `ℝ^{dx} × Y`: `0 ≤ L`, `f` is `C¹` on an open neighborhood `U`
of `Set.univ ×ˢ Y`, and the joint gradient `(gradX f, gradY f)` is `L`-Lipschitz in `WithLp 2`
across `ℝ^{dx} × Y`. -/
def IsJointlySmoothOn {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
      IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 1 (Function.uncurry f) U) ∧
    ∀ (x x' : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ∀ y' ∈ Y,
      ‖WithLp.toLp 2 (gradX f x y - gradX f x' y', gradY f x y - gradY f x' y')‖ ≤
        L * ‖WithLp.toLp 2 (x - x', y - y')‖

/-- Definitional unfolding of `IsJointlySmoothOn`. -/
theorem isJointlySmoothOn_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (L : ℝ) :
    IsJointlySmoothOn f Y L =
      (0 ≤ L ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
          IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 1 (Function.uncurry f) U) ∧
        ∀ (x x' : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ∀ y' ∈ Y,
          ‖WithLp.toLp 2 (gradX f x y - gradX f x' y', gradY f x y - gradY f x' y')‖ ≤
            L * ‖WithLp.toLp 2 (x - x', y - y')‖) := rfl

@[simp, grind =]
theorem isJointlySmoothOn_iff {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {L : ℝ} :
    IsJointlySmoothOn f Y L ↔
      0 ≤ L ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
          IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 1 (Function.uncurry f) U) ∧
        ∀ (x x' : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ∀ y' ∈ Y,
          ‖WithLp.toLp 2 (gradX f x y - gradX f x' y', gradY f x y - gradY f x' y')‖ ≤
            L * ‖WithLp.toLp 2 (x - x', y - y')‖ := Iff.rfl

/-- Nonnegativity of `L` under `IsJointlySmoothOn f Y L`. -/
theorem IsJointlySmoothOn.nonneg {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {L : ℝ} (h : IsJointlySmoothOn f Y L) : 0 ≤ L := h.1

/-- Monotonicity of `IsJointlySmoothOn` in the smoothness constant. -/
theorem IsJointlySmoothOn.mono {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {L L' : ℝ}
    (h : IsJointlySmoothOn f Y L) (hLL' : L ≤ L') : IsJointlySmoothOn f Y L' :=
  ⟨h.1.trans hLL', h.2.1, fun x x' y hy y' hy' ↦
    (h.2.2 x x' y hy y' hy').trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Uniform `μ`-strong concavity of `y ↦ f x y` on `Y` across all `x ∈ ℝ^{dx}`, with `0 < μ`. -/
def IsStronglyConcaveInY {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin dx), StrongConcaveOn Y μ (f x)

/-- Definitional unfolding of `IsStronglyConcaveInY`. -/
theorem isStronglyConcaveInY_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (μ : ℝ) :
    IsStronglyConcaveInY f Y μ =
      (0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin dx), StrongConcaveOn Y μ (f x)) := rfl

@[simp, grind =]
theorem isStronglyConcaveInY_iff {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {μ : ℝ} :
    IsStronglyConcaveInY f Y μ ↔
      0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin dx), StrongConcaveOn Y μ (f x) := Iff.rfl

/-- Positivity of `μ` under `IsStronglyConcaveInY f Y μ`. -/
theorem IsStronglyConcaveInY.pos {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {μ : ℝ} (h : IsStronglyConcaveInY f Y μ) : 0 < μ := h.1

/-- Slice `StrongConcaveOn` projection under `IsStronglyConcaveInY f Y μ`. -/
theorem IsStronglyConcaveInY.strongConcaveOn {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {μ : ℝ}
    (h : IsStronglyConcaveInY f Y μ) (x : EuclideanSpace ℝ (Fin dx)) :
    StrongConcaveOn Y μ (f x) := h.2 x

/-- The primal value function `Φ(x) = sup_{y ∈ Y} f(x, y)`. -/
def primalFun {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  sSup ((f x) '' Y)

/-- Definitional unfolding of `primalFun`. -/
theorem primalFun_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (x : EuclideanSpace ℝ (Fin dx)) :
    primalFun f Y x = sSup ((f x) '' Y) := rfl

/-- Canonical dual maximizer selection `y^*(x) ∈ Y` when a unique maximizer of `f x` over `Y`
exists, defaulting to `0` otherwise. -/
def dualMaximizer {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dy) :=
  @dite _ (∃! y, y ∈ Y ∧ IsMaxOn (f x) Y y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- Definitional unfolding of `dualMaximizer`. -/
theorem dualMaximizer_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (x : EuclideanSpace ℝ (Fin dx)) :
    dualMaximizer f Y x =
      @dite _ (∃! y, y ∈ Y ∧ IsMaxOn (f x) Y y) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := rfl

/-- Initial primal-gap assumption: `Φ` is bounded below on `ℝ^{dx}` and
`Φ(0) - inf_{x ∈ ℝ^{dx}} Φ(x) ≤ Δ`. -/
def HasPrimalGapBound {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (Δ : ℝ) : Prop :=
  BddBelow (Set.range (primalFun f Y)) ∧
    primalFun f Y 0 - sInf (Set.range (primalFun f Y)) ≤ Δ

/-- Definitional unfolding of `HasPrimalGapBound`. -/
theorem hasPrimalGapBound_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) (Δ : ℝ) :
    HasPrimalGapBound f Y Δ =
      (BddBelow (Set.range (primalFun f Y)) ∧
        primalFun f Y 0 - sInf (Set.range (primalFun f Y)) ≤ Δ) := rfl

@[simp, grind =]
theorem hasPrimalGapBound_iff {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {Δ : ℝ} :
    HasPrimalGapBound f Y Δ ↔
      BddBelow (Set.range (primalFun f Y)) ∧
        primalFun f Y 0 - sInf (Set.range (primalFun f Y)) ≤ Δ := Iff.rfl

/-- Monotonicity of `HasPrimalGapBound` in the gap budget `Δ ≤ Δ'`. -/
theorem HasPrimalGapBound.mono {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {Δ Δ' : ℝ}
    (h : HasPrimalGapBound f Y Δ) (hΔ : Δ ≤ Δ') : HasPrimalGapBound f Y Δ' :=
  ⟨h.1, h.2.trans hΔ⟩

/-- Nonnegativity of any admissible primal gap budget `Δ` under `HasPrimalGapBound f Y Δ`. -/
theorem HasPrimalGapBound.nonneg {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} {Δ : ℝ} (h : HasPrimalGapBound f Y Δ) : 0 ≤ Δ := by
  have hle : sInf (Set.range (primalFun f Y)) ≤ primalFun f Y 0 :=
    csInf_le h.1 ⟨0, rfl⟩
  linarith [h.2]

/-- The smoothness and primal-gap problem class `ℱ(L, μ, Δ)`. -/
def InClassF (L μ Δ : ℝ) ⦃dx dy : ℕ⦄ (P : MinimaxProblem dx dy) : Prop :=
  0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
    IsStronglyConcaveInY P.f P.Y μ ∧ HasPrimalGapBound P.f P.Y Δ

/-- Definitional unfolding of `InClassF`. -/
theorem inClassF_def (L μ Δ : ℝ) {dx dy : ℕ} (P : MinimaxProblem dx dy) :
    InClassF L μ Δ P =
      (0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
        IsStronglyConcaveInY P.f P.Y μ ∧ HasPrimalGapBound P.f P.Y Δ) := rfl

@[simp, grind =]
theorem inClassF_iff {L μ Δ : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy} :
    InClassF L μ Δ P ↔
      0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
        IsStronglyConcaveInY P.f P.Y μ ∧ HasPrimalGapBound P.f P.Y Δ := Iff.rfl

/-- Condition-number positivity `0 < L` for any problem in `InClassF L μ Δ`. -/
theorem InClassF.L_pos {L μ Δ : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy}
    (h : InClassF L μ Δ P) : 0 < L := h.1.trans_le h.2.1

/-- Bounded coordinate box containing the origin in `EuclideanSpace ℝ (Fin dy)`, represented via
`BoxProjection.extendedBox` with finite bounds `l i ≤ 0 ≤ u i`. -/
def IsBoundedBox {dy : ℕ} (Y : Set (EuclideanSpace ℝ (Fin dy))) : Prop :=
  ∃ l u : Fin dy → ℝ, (∀ i, l i ≤ 0 ∧ 0 ≤ u i) ∧
    Y = BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))

/-- Definitional unfolding of `IsBoundedBox`. -/
theorem isBoundedBox_def {dy : ℕ} (Y : Set (EuclideanSpace ℝ (Fin dy))) :
    IsBoundedBox Y =
      (∃ l u : Fin dy → ℝ, (∀ i, l i ≤ 0 ∧ 0 ≤ u i) ∧
        Y = BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))) := rfl

@[simp, grind =]
theorem isBoundedBox_iff {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))} :
    IsBoundedBox Y ↔
      ∃ l u : Fin dy → ℝ, (∀ i, l i ≤ 0 ∧ 0 ≤ u i) ∧
        Y = BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) := Iff.rfl

/-- Characterization of `IsBoundedBox` via coordinatewise compact intervals `Icc (l i) (u i)`. -/
theorem isBoundedBox_iff_exists_Icc {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))} :
    IsBoundedBox Y ↔
      ∃ l u : Fin dy → ℝ, (∀ i, l i ≤ 0 ∧ 0 ≤ u i) ∧
        Y = {y : EuclideanSpace ℝ (Fin dy) | ∀ i, l i ≤ y i ∧ y i ≤ u i} := by
  rw [isBoundedBox_iff]
  refine exists_congr fun l ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have heq : BoxProjection.extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) =
      {y : EuclideanSpace ℝ (Fin dy) | ∀ i, l i ≤ y i ∧ y i ≤ u i} := by
    ext y
    simp [BoxProjection.mem_extendedBox_iff]
  rw [heq]

/-- Every bounded box containing the origin is an admissible dual domain. -/
theorem IsBoundedBox.isAdmissibleDomain {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) : IsAdmissibleDomain Y := by
  rcases hY with ⟨l, u, hlu, rfl⟩
  refine IsAdmissibleDomain.of_closed_convex_zero_mem
    (BoxProjection.isClosed_extendedBox _ _) (BoxProjection.convex_extendedBox _ _) ?_
  intro i
  simp [(hlu i).1, (hlu i).2]

/-- Every `IsBoundedBox` subset of `EuclideanSpace ℝ (Fin dy)` is metrically bounded. -/
theorem IsBoundedBox.isBounded {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) : Bornology.IsBounded Y := by
  rcases isBoundedBox_iff_exists_Icc.mp hY with ⟨l, u, _, rfl⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ i : Fin dy, (max |l i| |u i|) ^ 2), fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ ∑ i : Fin dy, (max |l i| |u i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |y i| ≤ max |l i| |u i| := by
      rcases abs_cases (y i) with ⟨hy_eq, _⟩ | ⟨hy_eq, _⟩
      · rw [hy_eq]
        exact ((hy i).2.trans (le_abs_self (u i))).trans (le_max_right _ _)
      · rw [hy_eq]
        have hneg : -y i ≤ |l i| := by linarith [(hy i).1, neg_le_abs (l i)]
        exact hneg.trans (le_max_left _ _)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact Real.le_sqrt_of_sq_le hsq

/-- Symmetric coordinate cube `[-R, R]^{dy}` satisfies `IsBoundedBox` whenever `0 ≤ R`. -/
theorem isBoundedBox_symmetricCube {dy : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBox (BoxProjection.extendedBox
      (fun _ : Fin dy ↦ (-R : EReal)) (fun _ : Fin dy ↦ (R : EReal))) :=
  ⟨fun _ ↦ -R, fun _ ↦ R, fun _ ↦ ⟨by linarith, hR⟩, rfl⟩

/-- Twice continuous differentiability of `f` on an open neighborhood of `ℝ^{dx} × Y`. -/
def IsJointlyC2On {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
    IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 2 (Function.uncurry f) U

/-- Definitional unfolding of `IsJointlyC2On`. -/
theorem isJointlyC2On_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) :
    IsJointlyC2On f Y =
      (∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
        IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 2 (Function.uncurry f) U) := rfl

@[simp, grind =]
theorem isJointlyC2On_iff {dx dy : ℕ}
    {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin dy))} :
    IsJointlyC2On f Y ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
        IsOpen U ∧ Set.univ ×ˢ Y ⊆ U ∧ ContDiffOn ℝ 2 (Function.uncurry f) U := Iff.rfl

/-- Initial primal-dual gap `G₀ = sup_{y ∈ Y} f(0, y) - inf_{x ∈ ℝ^{dx}} f(x, 0)`. -/
def pdGap {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) : ℝ :=
  sSup ((f 0) '' Y) - sInf (Set.range fun x ↦ f x 0)

/-- Definitional unfolding of `pdGap`. -/
theorem pdGap_def {dx dy : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin dy))) :
    pdGap f Y = sSup ((f 0) '' Y) - sInf (Set.range fun x ↦ f x 0) := rfl

/-- The SAPD+ comparison problem class `ℳ(L, μ, G)`. -/
def InClassM (L μ G : ℝ) ⦃dx dy : ℕ⦄ (P : MinimaxProblem dx dy) : Prop :=
  0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
    IsStronglyConcaveInY P.f P.Y μ ∧ IsBoundedBox P.Y ∧ IsJointlyC2On P.f P.Y ∧
    (∀ y ∈ P.Y, BddBelow (Set.range fun x ↦ P.f x y)) ∧ pdGap P.f P.Y ≤ G

/-- Definitional unfolding of `InClassM`. -/
theorem inClassM_def (L μ G : ℝ) {dx dy : ℕ} (P : MinimaxProblem dx dy) :
    InClassM L μ G P =
      (0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
        IsStronglyConcaveInY P.f P.Y μ ∧ IsBoundedBox P.Y ∧ IsJointlyC2On P.f P.Y ∧
        (∀ y ∈ P.Y, BddBelow (Set.range fun x ↦ P.f x y)) ∧ pdGap P.f P.Y ≤ G) := rfl

@[simp, grind =]
theorem inClassM_iff {L μ G : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy} :
    InClassM L μ G P ↔
      0 < μ ∧ μ ≤ L ∧ IsAdmissibleDomain P.Y ∧ IsJointlySmoothOn P.f P.Y L ∧
        IsStronglyConcaveInY P.f P.Y μ ∧ IsBoundedBox P.Y ∧ IsJointlyC2On P.f P.Y ∧
        (∀ y ∈ P.Y, BddBelow (Set.range fun x ↦ P.f x y)) ∧ pdGap P.f P.Y ≤ G := Iff.rfl

/-- Monotonicity of `InClassM` in the primal-dual gap budget `G ≤ G'`. -/
theorem InClassM.mono_gap {L μ G G' : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy}
    (h : InClassM L μ G P) (hG : G ≤ G') : InClassM L μ G' P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.trans hG⟩

/-- The controlled-cross-derivative subclass `𝒞(L, μ, G) ⊆ ℳ(L, μ, G)` satisfying
`‖∇²_{xy} f(x, y)‖ ≤ √(μ L)` throughout `ℝ^{dx} × Y`. -/
def InClassC (L μ G : ℝ) ⦃dx dy : ℕ⦄ (P : MinimaxProblem dx dy) : Prop :=
  InClassM L μ G P ∧
    ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
      ‖crossSecondDeriv P.f x y‖ ≤ Real.sqrt (μ * L)

/-- Definitional unfolding of `InClassC`. -/
theorem inClassC_def (L μ G : ℝ) {dx dy : ℕ} (P : MinimaxProblem dx dy) :
    InClassC L μ G P =
      (InClassM L μ G P ∧
        ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
          ‖crossSecondDeriv P.f x y‖ ≤ Real.sqrt (μ * L)) := rfl

@[simp, grind =]
theorem inClassC_iff {L μ G : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy} :
    InClassC L μ G P ↔
      InClassM L μ G P ∧
        ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
          ‖crossSecondDeriv P.f x y‖ ≤ Real.sqrt (μ * L) := Iff.rfl

/-- Every problem in `𝒞(L, μ, G)` belongs to `ℳ(L, μ, G)`. -/
theorem InClassC.inClassM {L μ G : ℝ} {dx dy : ℕ} {P : MinimaxProblem dx dy}
    (h : InClassC L μ G P) : InClassM L μ G P := h.1

end ProblemClasses

/-! ### 3. Regularity, Danskin Envelope, Moreau Envelope `Φ_{1/(2L)}`, and Class Inclusions -/

section RegularityAndMoreau

variable {dx dy : ℕ} {f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ}
variable {Y : Set (EuclideanSpace ℝ (Fin dy))} {L μ : ℝ}

private def fstSliceGradCLM (dx dy : ℕ) :
    ((EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin dx) :=
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dx))).symm
  e.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dx))
      (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ℝ).flip
      (ContinuousLinearMap.inl ℝ _ _))

private def sndSliceGradCLM (dx dy : ℕ) :
    ((EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin dy) :=
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dy))).symm
  e.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin dy))
      (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ℝ).flip
      (ContinuousLinearMap.inr ℝ _ _))

private lemma inner_fstSliceGradCLM
    (φ : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin dx)) :
    ⟪fstSliceGradCLM dx dy φ, u⟫_ℝ = φ (u, 0) :=
  InnerProductSpace.toDual_symm_apply

private lemma inner_sndSliceGradCLM
    (φ : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin dy)) :
    ⟪sndSliceGradCLM dx dy φ, v⟫_ℝ = φ (0, v) :=
  InnerProductSpace.toDual_symm_apply

private lemma gradX_eq_fstSliceGradCLM
    {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)}
    (hd : DifferentiableAt ℝ (Function.uncurry f) p) :
    gradX f p.1 p.2 = fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p) := by
  let ιx := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))
  have hpath : HasFDerivAt (fun w ↦ (w, p.2)) ιx p.1 := by
    have hadd : (fun w ↦ (w, p.2)) = fun w ↦ ιx w + (0, p.2) := by
      funext w; simp [ιx]
    exact hadd ▸ ιx.hasFDerivAt.add_const (0, p.2)
  have hcomp := HasFDerivAt.comp p.1 hd.hasFDerivAt hpath
  have hslice : HasFDerivAt (fun w ↦ f w p.2) ((fderiv ℝ (Function.uncurry f) p).comp ιx) p.1 :=
    hcomp
  have hgrad : HasGradientAt (fun w ↦ f w p.2)
      (fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p)) p.1 := by
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    refine hslice.congr_fderiv ?_
    ext u
    exact (inner_fstSliceGradCLM _ u).symm
  exact hgrad.gradient

private lemma gradY_eq_sndSliceGradCLM
    {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)}
    (hd : DifferentiableAt ℝ (Function.uncurry f) p) :
    gradY f p.1 p.2 = sndSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p) := by
  let ιy := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))
  have hpath : HasFDerivAt (fun v ↦ (p.1, v)) ιy p.2 := by
    have hadd : (fun v ↦ (p.1, v)) = fun v ↦ ιy v + (p.1, 0) := by
      funext v; simp [ιy]
    exact hadd ▸ ιy.hasFDerivAt.add_const (p.1, 0)
  have hcomp := HasFDerivAt.comp p.2 hd.hasFDerivAt hpath
  have hslice : HasFDerivAt (f p.1) ((fderiv ℝ (Function.uncurry f) p).comp ιy) p.2 :=
    hcomp
  have hgrad : HasGradientAt (f p.1)
      (sndSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p)) p.2 := by
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    refine hslice.congr_fderiv ?_
    ext v
    exact (inner_sndSliceGradCLM _ v).symm
  exact hgrad.gradient

private lemma contDiffAt_uncurry_of_mem_open
    {U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hU : IsOpen U) (hc1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)} (hp : p ∈ U) :
    ContDiffAt ℝ 1 (Function.uncurry f) p :=
  hc1.contDiffAt (hU.mem_nhds hp)

/-- Under `IsJointlySmoothOn f Y L`, `Function.uncurry f` is Fréchet differentiable at every
`(x, y)` with `y ∈ Y`. -/
theorem differentiableAt_uncurry_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    DifferentiableAt ℝ (Function.uncurry f) (x, y) := by
  rcases hsmooth.2.1 with ⟨U, hU, hsub, hc1⟩
  exact (contDiffAt_uncurry_of_mem_open hU hc1 (hsub ⟨trivial, hy⟩)).differentiableAt one_ne_zero

/-- Under `IsJointlySmoothOn f Y L`, `x' ↦ f x' y` has gradient `gradX f x y` for every `x` and
`y ∈ Y`. -/
theorem hasGradientAt_gradX_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    HasGradientAt (fun w ↦ f w y) (gradX f x y) x :=
  (hasGradientAt_slices_and_jointGrad_eq (differentiableAt_uncurry_of_isJointlySmoothOn
    hsmooth x hy)).1

/-- Under `IsJointlySmoothOn f Y L`, `y' ↦ f x y'` has gradient `gradY f x y` for every `x` and
`y ∈ Y`. -/
theorem hasGradientAt_gradY_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    HasGradientAt (f x) (gradY f x y) y :=
  (hasGradientAt_slices_and_jointGrad_eq (differentiableAt_uncurry_of_isJointlySmoothOn
    hsmooth x hy)).2.1

/-- Under `IsJointlySmoothOn f Y L`, `jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y)`
for every `x` and `y ∈ Y`. -/
theorem jointGrad_eq_toLp_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y) :=
  (hasGradientAt_slices_and_jointGrad_eq (differentiableAt_uncurry_of_isJointlySmoothOn
    hsmooth x hy)).2.2.2

/-- Primal-slice `L`-Lipschitz gradient bound under `IsJointlySmoothOn f Y L`. -/
theorem norm_gradX_sub_le_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x x' : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    ‖gradX f x y - gradX f x' y‖ ≤ L * ‖x - x'‖ := by
  have hjoint := hsmooth.2.2 x x' y hy y hy
  have h1 : ‖gradX f x y - gradX f x' y‖ ^ 2 ≤
      ‖WithLp.toLp 2 (gradX f x y - gradX f x' y, gradY f x y - gradY f x' y)‖ ^ 2 := by
    rw [norm_toLp_prod_sq]
    linarith [sq_nonneg ‖gradY f x y - gradY f x' y‖]
  have hle : ‖gradX f x y - gradX f x' y‖ ≤
      ‖WithLp.toLp 2 (gradX f x y - gradX f x' y, gradY f x y - gradY f x' y)‖ :=
    le_of_sq_le_sq h1 (norm_nonneg _)
  have hnorm : ‖WithLp.toLp 2 (x - x', y - y)‖ = ‖x - x'‖ := by
    have hsq : ‖WithLp.toLp 2 (x - x', y - y)‖ ^ 2 = ‖x - x'‖ ^ 2 := by simp
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  exact hle.trans (hnorm ▸ hjoint)

/-- Dual-gradient Lipschitz bound in `x` from `IsJointlySmoothOn f Y L`. -/
theorem norm_gradY_sub_fst_le_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L)
    (x x' : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    ‖gradY f x y - gradY f x' y‖ ≤ L * ‖x - x'‖ := by
  have hjoint := hsmooth.2.2 x x' y hy y hy
  have h1 : ‖gradY f x y - gradY f x' y‖ ^ 2 ≤
      ‖WithLp.toLp 2 (gradX f x y - gradX f x' y, gradY f x y - gradY f x' y)‖ ^ 2 := by
    rw [norm_toLp_prod_sq]
    linarith [sq_nonneg ‖gradX f x y - gradX f x' y‖]
  have hle : ‖gradY f x y - gradY f x' y‖ ≤
      ‖WithLp.toLp 2 (gradX f x y - gradX f x' y, gradY f x y - gradY f x' y)‖ :=
    le_of_sq_le_sq h1 (norm_nonneg _)
  have hnorm : ‖WithLp.toLp 2 (x - x', y - y)‖ = ‖x - x'‖ := by
    have hsq : ‖WithLp.toLp 2 (x - x', y - y)‖ ^ 2 = ‖x - x'‖ ^ 2 := by simp
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  exact hle.trans (hnorm ▸ hjoint)

/-- First-order quadratic upper bound for `IsStronglyConcaveInY` under `IsJointlySmoothOn`:
`f x y ≤ f x y' + ⟪gradY f x y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2` for all `y, y' ∈ Y`. -/
theorem le_add_inner_gradY_sub_half_norm_sq
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) {y y' : EuclideanSpace ℝ (Fin dy)}
    (hy : y ∈ Y) (hy' : y' ∈ Y) :
    f x y ≤ f x y' + ⟪gradY f x y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2 :=
  Optimization.le_add_inner_sub_half_of_strongConcaveOn (hconc.2 x) hy' hy
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x hy'))

/-- Equivalence between `IsStronglyConcaveInY f Y μ` (`StrongConcaveOn`) and the first-order
quadratic upper-bound inequality on convex `Y` under `IsJointlySmoothOn f Y L`. -/
theorem isStronglyConcaveInY_iff_grad_ineq (hY : Convex ℝ Y) (hsmooth : IsJointlySmoothOn f Y L) :
    IsStronglyConcaveInY f Y μ ↔
      0 < μ ∧ ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ∀ y' ∈ Y,
        f x y ≤ f x y' + ⟪gradY f x y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.1, fun x y hy y' hy' ↦
    le_add_inner_gradY_sub_half_norm_sq hsmooth h x hy hy'⟩, fun ⟨hμ, hineq⟩ ↦ ⟨hμ, fun x ↦ ?_⟩⟩
  refine ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin dy) := a • y₁ + b • y₂
  have hz : z ∈ Y := hY hy₁ hy₂ ha hb hab
  have h1 := hineq x y₁ hy₁ z hz
  have h2 := hineq x y₂ hy₂ z hz
  obtain rfl : b = 1 - a := by linarith
  have hy₁z : y₁ - z = (1 - a) • (y₁ - y₂) := by
    simp only [z, sub_smul, one_smul, smul_sub]; abel
  have hy₂z : y₂ - z = (-a) • (y₁ - y₂) := by
    simp only [z, sub_smul, one_smul, neg_smul, smul_sub]; abel
  have hlin : a * ⟪gradY f x z, y₁ - z⟫_ℝ + (1 - a) * ⟪gradY f x z, y₂ - z⟫_ℝ = 0 := by
    rw [hy₁z, hy₂z, real_inner_smul_right, real_inner_smul_right]; ring
  have hsq : a * ‖y₁ - z‖ ^ 2 + (1 - a) * ‖y₂ - z‖ ^ 2 = a * (1 - a) * ‖y₁ - y₂‖ ^ 2 := by
    rw [hy₁z, hy₂z, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]; ring
  have hquad : a * ((μ / 2) * ‖y₁ - z‖ ^ 2) + (1 - a) * ((μ / 2) * ‖y₂ - z‖ ^ 2) =
      a * (1 - a) * (μ / 2 * ‖y₁ - y₂‖ ^ 2) := by
    linear_combination (μ / 2) * hsq
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Upper boundedness of `(f x) '' Y` under `IsJointlySmoothOn` and `IsStronglyConcaveInY`. -/
theorem bddAbove_image_dual (hsmooth : IsJointlySmoothOn f Y L)
    (hconc : IsStronglyConcaveInY f Y μ) (x : EuclideanSpace ℝ (Fin dx)) :
    BddAbove ((f x) '' Y) := by
  have hcont : ContinuousOn (f x) Y := fun y hy ↦
    (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x hy).continuousAt.continuousWithinAt
  exact Optimization.bddAbove_image_of_strongConcaveOn hcont (hconc.2 x) hconc.1

/-- Pointwise lower bound `f x y ≤ primalFun f Y x` for any `y ∈ Y` under `IsJointlySmoothOn`
and `IsStronglyConcaveInY`. -/
theorem le_primalFun_of_mem (hsmooth : IsJointlySmoothOn f Y L)
    (hconc : IsStronglyConcaveInY f Y μ) (x : EuclideanSpace ℝ (Fin dx))
    {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    f x y ≤ primalFun f Y x :=
  le_csSup (bddAbove_image_dual hsmooth hconc x) ⟨y, hy, rfl⟩

/-- **Existence and uniqueness of the dual maximizer** `y^*(x) ∈ Y` under `IsAdmissibleDomain`,
`IsJointlySmoothOn`, and `IsStronglyConcaveInY`. -/
theorem existsUnique_isMaxOn_dual (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ∃! y, y ∈ Y ∧ IsMaxOn (f x) Y y := by
  have hcont : ContinuousOn (f x) Y := fun y hy ↦
    (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x hy).continuousAt.continuousWithinAt
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn hdom.nonempty hdom.isClosed
    hcont (hconc.2 x) hconc.1

/-- `dualMaximizer f Y x` belongs to `Y` under the standing minimax assumptions. -/
theorem dualMaximizer_mem (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    dualMaximizer f Y x ∈ Y := by
  have hex := existsUnique_isMaxOn_dual hdom hsmooth hconc x
  rw [dualMaximizer_def]
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex.exists).1

/-- `dualMaximizer f Y x` maximizes `f x` over `Y` under the standing minimax assumptions. -/
theorem isMaxOn_dualMaximizer (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    IsMaxOn (f x) Y (dualMaximizer f Y x) := by
  have hex := existsUnique_isMaxOn_dual hdom hsmooth hconc x
  rw [dualMaximizer_def]
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex.exists).2

/-- Uniqueness characterization of `dualMaximizer f Y x`. -/
theorem dualMaximizer_eq_iff (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    {x : EuclideanSpace ℝ (Fin dx)} {y : EuclideanSpace ℝ (Fin dy)} :
    dualMaximizer f Y x = y ↔ y ∈ Y ∧ IsMaxOn (f x) Y y := by
  constructor
  · rintro rfl
    exact ⟨dualMaximizer_mem hdom hsmooth hconc x, isMaxOn_dualMaximizer hdom hsmooth hconc x⟩
  · intro hy
    exact (existsUnique_isMaxOn_dual hdom hsmooth hconc x).unique
      ⟨dualMaximizer_mem hdom hsmooth hconc x, isMaxOn_dualMaximizer hdom hsmooth hconc x⟩ hy

/-- Attainment identity `primalFun f Y x = f x (dualMaximizer f Y x)`. -/
theorem primalFun_eq_eval_dualMaximizer (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    primalFun f Y x = f x (dualMaximizer f Y x) :=
  Optimization.sSup_image_eq_of_isMaxOn (dualMaximizer_mem hdom hsmooth hconc x)
    (isMaxOn_dualMaximizer hdom hsmooth hconc x)

/-- Continuity of `dualMaximizer f Y` on `ℝ^{dx}` under the standing minimax assumptions. -/
theorem continuous_dualMaximizer (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ) :
    Continuous (dualMaximizer f Y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hy₀ : dualMaximizer f Y x₀ ∈ Y := dualMaximizer_mem hdom hsmooth hconc x₀
  have hgy_lip : LipschitzWith (Real.toNNReal L) (fun x ↦ gradY f x (dualMaximizer f Y x₀)) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal L hsmooth.nonneg, dist_eq_norm, dist_eq_norm]
    exact norm_gradY_sub_fst_le_of_isJointlySmoothOn hsmooth x₁ x₂ hy₀
  exact Optimization.continuousAt_argmax_of_strongConcaveOn hconc.1
    (Eventually.of_forall fun x ↦ ⟨dualMaximizer_mem hdom hsmooth hconc x,
      isMaxOn_dualMaximizer hdom hsmooth hconc x⟩)
    (Eventually.of_forall hconc.2)
    (Eventually.of_forall fun x ↦
      ⟨Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x
          (dualMaximizer_mem hdom hsmooth hconc x)),
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth x hy₀)⟩)
    hgy_lip.continuous.continuousAt

private lemma continuousAt_gradX_on_open
    {U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hU : IsOpen U) (hc1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    {p₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)} (hp₀ : p₀ ∈ U) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      gradX f p.1 p.2) p₀ := by
  have heq : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦ gradX f p.1 p.2) =ᶠ[
      𝓝 p₀] fun p ↦ fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p) := by
    filter_upwards [hU.mem_nhds hp₀] with p hp
    exact gradX_eq_fstSliceGradCLM
      ((contDiffAt_uncurry_of_mem_open hU hc1 hp).differentiableAt one_ne_zero)
  have hfderiv_cont : ContinuousAt (fderiv ℝ (Function.uncurry f)) p₀ :=
    (contDiffAt_uncurry_of_mem_open hU hc1 hp₀).continuousAt_fderiv one_ne_zero
  exact ContinuousAt.congr_of_eventuallyEq
    ((fstSliceGradCLM dx dy).continuous.continuousAt.comp hfderiv_cont) heq

private lemma continuousAt_gradY_on_open
    {U : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))}
    (hU : IsOpen U) (hc1 : ContDiffOn ℝ 1 (Function.uncurry f) U)
    {p₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)} (hp₀ : p₀ ∈ U) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      gradY f p.1 p.2) p₀ := by
  have heq : (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦ gradY f p.1 p.2) =ᶠ[
      𝓝 p₀] fun p ↦ sndSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) p) := by
    filter_upwards [hU.mem_nhds hp₀] with p hp
    exact gradY_eq_sndSliceGradCLM
      ((contDiffAt_uncurry_of_mem_open hU hc1 hp).differentiableAt one_ne_zero)
  have hfderiv_cont : ContinuousAt (fderiv ℝ (Function.uncurry f)) p₀ :=
    (contDiffAt_uncurry_of_mem_open hU hc1 hp₀).continuousAt_fderiv one_ne_zero
  exact ContinuousAt.congr_of_eventuallyEq
    ((sndSliceGradCLM dx dy).continuous.continuousAt.comp hfderiv_cont) heq

/-- Joint continuity of `(x, y) ↦ gradX f x y` on `Set.univ ×ˢ Y` under `IsJointlySmoothOn f Y L`.
-/
theorem continuousOn_gradX_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      gradX f p.1 p.2) (Set.univ ×ˢ Y) := by
  rcases hsmooth.2.1 with ⟨U, hU, hsub, hc1⟩
  intro p hp
  exact (continuousAt_gradX_on_open hU hc1 (hsub hp)).continuousWithinAt

/-- Joint continuity of `(x, y) ↦ gradY f x y` on `Set.univ ×ˢ Y` under `IsJointlySmoothOn f Y L`.
-/
theorem continuousOn_gradY_of_isJointlySmoothOn (hsmooth : IsJointlySmoothOn f Y L) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      gradY f p.1 p.2) (Set.univ ×ˢ Y) := by
  rcases hsmooth.2.1 with ⟨U, hU, hsub, hc1⟩
  intro p hp
  exact (continuousAt_gradY_on_open hU hc1 (hsub hp)).continuousWithinAt

/-- **Danskin's theorem for `primalFun`** (including unbounded admissible dual domains `Y`):
under `IsAdmissibleDomain Y`, `IsJointlySmoothOn f Y L`, and `IsStronglyConcaveInY f Y μ`,
`HasGradientAt (primalFun f Y) (gradX f x (dualMaximizer f Y x)) x`. -/
theorem hasGradientAt_primalFun (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    HasGradientAt (primalFun f Y) (gradX f x (dualMaximizer f Y x)) x := by
  rcases hsmooth.2.1 with ⟨U, hU, hsub, hc1⟩
  have hy : dualMaximizer f Y x ∈ Y := dualMaximizer_mem hdom hsmooth hconc x
  have hp₀ : (x, dualMaximizer f Y x) ∈ U := hsub ⟨trivial, hy⟩
  have hφ : ∀ᶠ p in 𝓝 (x, dualMaximizer f Y x),
      HasGradientAt (fun w ↦ f w p.2) (gradX f p.1 p.2) p.1 := by
    filter_upwards [hU.mem_nhds hp₀] with p hp
    exact (hasGradientAt_slices_and_jointGrad_eq
      ((contDiffAt_uncurry_of_mem_open hU hc1 hp).differentiableAt one_ne_zero)).1
  exact Optimization.hasGradientAt_sSup_of_isMaxOn
    (Eventually.of_forall fun z ↦ ⟨dualMaximizer_mem hdom hsmooth hconc z,
      isMaxOn_dualMaximizer hdom hsmooth hconc z⟩)
    (continuous_dualMaximizer hdom hsmooth hconc).continuousAt
    hφ (continuousAt_gradX_on_open hU hc1 hp₀)

/-- Gradient formula `∇ (primalFun f Y) x = gradX f x (dualMaximizer f Y x)`. -/
theorem gradient_primalFun (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ∇ (primalFun f Y) x = gradX f x (dualMaximizer f Y x) :=
  (hasGradientAt_primalFun hdom hsmooth hconc x).gradient

/-- Continuity of `primalFun f Y` under the standing minimax assumptions. -/
theorem continuous_primalFun (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ) :
    Continuous (primalFun f Y) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_primalFun hdom hsmooth hconc x).continuousAt

/-- Continuity of `∇ (primalFun f Y)` under the standing minimax assumptions. -/
theorem continuous_gradient_primalFun (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ) :
    Continuous (∇ (primalFun f Y)) := by
  rcases hsmooth.2.1 with ⟨U, hU, hsub, hc1⟩
  rw [continuous_iff_continuousAt]
  intro x
  have heq : ∇ (primalFun f Y) = (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      gradX f p.1 p.2) ∘ fun z ↦ (z, dualMaximizer f Y z) :=
    funext (gradient_primalFun hdom hsmooth hconc)
  rw [heq]
  have hp : (x, dualMaximizer f Y x) ∈ U :=
    hsub ⟨trivial, dualMaximizer_mem hdom hsmooth hconc x⟩
  exact ContinuousAt.comp (continuousAt_gradX_on_open hU hc1 hp)
    (continuousAt_id.prodMk (continuous_dualMaximizer hdom hsmooth hconc).continuousAt)

/-- **Global `L`-weak convexity of `primalFun`**: `Φ(x) + (L / 2) * ‖x‖ ^ 2` is convex on `ℝ^{dx}`
as a pointwise supremum of `L`-smooth (hence `L`-weakly convex) slices `x ↦ f x y`. -/
theorem isWeaklyConvex_primalFun (hdom : IsAdmissibleDomain Y)
    (hsmooth : IsJointlySmoothOn f Y L) (hconc : IsStronglyConcaveInY f Y μ) :
    NonsmoothOptimization.IsWeaklyConvex L (primalFun f Y) := by
  let : Nonempty Y := hdom.nonempty.to_subtype
  have hslice : ∀ y : Y, NonsmoothOptimization.IsWeaklyConvexOn L Set.univ (fun x ↦ f x y.1) :=
    fun y ↦ NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
      (fun x ↦ hasGradientAt_gradX_of_isJointlySmoothOn hsmooth x y.2)
      (fun x x' ↦ norm_gradX_sub_le_of_isJointlySmoothOn hsmooth x x' y.2)
  have hbd : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin dx))),
      BddAbove (Set.range fun y : Y ↦ f x y.1) := by
    intro x _
    have himg : (Set.range fun y : Y ↦ f x y.1) = (f x) '' Y := by
      ext r; simp
    rw [himg]
    exact bddAbove_image_dual hsmooth hconc x
  have hsup := NonsmoothOptimization.IsWeaklyConvexOn.iSup convex_univ hslice hbd
  have hfun : (fun x ↦ ⨆ y : Y, f x y.1) = primalFun f Y := by
    funext x
    rw [primalFun_def, iSup, ← Set.image_eq_range]
  rwa [hfun] at hsup

/-- **Class inclusion `ℳ(L, μ, G) ⊆ ℱ(L, μ, G)`**: since `Φ(x) ≥ f(x, 0)` for `0 ∈ Y`, every
problem in `InClassM L μ G` satisfies `HasPrimalGapBound` with budget `Δ = G`, hence belongs to
`InClassF L μ G`. -/
theorem InClassM.inClassF {G : ℝ} {P : MinimaxProblem dx dy}
    (h : InClassM L μ G P) : InClassF L μ G P := by
  rcases h with ⟨hμ, hμL, hdom, hsmooth, hconc, _, _, hbdd_slice, hpd⟩
  refine ⟨hμ, hμL, hdom, hsmooth, hconc, ?_⟩
  have hbdd0 : BddBelow (Set.range fun x ↦ P.f x 0) := hbdd_slice 0 hdom.zero_mem
  have hle_pt : ∀ x : EuclideanSpace ℝ (Fin dx), P.f x 0 ≤ primalFun P.f P.Y x :=
    fun x ↦ le_primalFun_of_mem hsmooth hconc x hdom.zero_mem
  have hbdd_phi : BddBelow (Set.range (primalFun P.f P.Y)) := by
    rcases hbdd0 with ⟨m, hm⟩
    exact ⟨m, by rintro _ ⟨x, rfl⟩; exact (hm ⟨x, rfl⟩).trans (hle_pt x)⟩
  have hinf_le : sInf (Set.range fun x ↦ P.f x 0) ≤ sInf (Set.range (primalFun P.f P.Y)) := by
    refine le_csInf ⟨primalFun P.f P.Y 0, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact (csInf_le hbdd0 ⟨x, rfl⟩).trans (hle_pt x)
  refine ⟨hbdd_phi, ?_⟩
  rw [pdGap_def] at hpd
  rw [primalFun_def]
  linarith

/-- Moreau envelope `Φ_{1/(2L)}(x) = min_z { Φ(z) + L ‖z - x‖^2 }` of the primal function of `P`,
defined via `TauCeti.moreauEnvelope` at step parameter `η = 1 / (2 * L)`. -/
def moreauEnvPhi (P : MinimaxProblem dx dy) (L : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    ℝ :=
  TauCeti.moreauEnvelope (fun z ↦ (primalFun P.f P.Y z : EReal))
    (Real.toNNReal (1 / (2 * L))) x

/-- Definitional unfolding of `moreauEnvPhi`. -/
theorem moreauEnvPhi_def (P : MinimaxProblem dx dy) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    moreauEnvPhi P L x =
      TauCeti.moreauEnvelope (fun z ↦ (primalFun P.f P.Y z : EReal))
        (Real.toNNReal (1 / (2 * L))) x := rfl

/-- Proximal mapping `prox_{(1/(2L)) Φ}(x)` associated with `moreauEnvPhi P L`. -/
def proxPhi (P : MinimaxProblem dx dy) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  TauCeti.proximalMap (fun z ↦ (primalFun P.f P.Y z : EReal))
    (Real.toNNReal (1 / (2 * L))) x

/-- Definitional unfolding of `proxPhi`. -/
theorem proxPhi_def (P : MinimaxProblem dx dy) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    proxPhi P L x =
      TauCeti.proximalMap (fun z ↦ (primalFun P.f P.Y z : EReal))
        (Real.toNNReal (1 / (2 * L))) x := rfl

private lemma step_param_facts {L : ℝ} (hL : 0 < L) :
    let γ : ℝ≥0 := Real.toNNReal (1 / (2 * L))
    0 < γ ∧ (γ : ℝ) = 1 / (2 * L) ∧ 0 < 1 - L * (γ : ℝ) ∧ ((γ : ℝ))⁻¹ = 2 * L ∧
      2 * (γ : ℝ) = L⁻¹ := by
  intro γ
  have hpos : 0 < 1 / (2 * L) := by positivity
  have hγ : 0 < γ := Real.toNNReal_pos.mpr hpos
  have hcoe : (γ : ℝ) = 1 / (2 * L) := Real.coe_toNNReal _ hpos.le
  have h1 : 1 - L * (γ : ℝ) = 1 / 2 := by rw [hcoe]; field_simp; ring
  refine ⟨hγ, hcoe, by linarith, ?_, ?_⟩
  · rw [hcoe]; field_simp
  · rw [hcoe]; field_simp

/-- Attainment formula `moreauEnvPhi P L x = Φ(proxPhi P L x) + L * ‖x - proxPhi P L x‖ ^ 2`. -/
theorem moreauEnvPhi_eq {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    moreauEnvPhi P L x =
      primalFun P.f P.Y (proxPhi P L x) + L * ‖x - proxPhi P L x‖ ^ 2 := by
  obtain ⟨hγ, _, hLγ, _, h2γ⟩ := step_param_facts hL
  have heq := NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex
    (isWeaklyConvex_primalFun hdom hsmooth hconc)
    (continuous_primalFun hdom hsmooth hconc) hγ hLγ x
  rw [moreauEnvPhi_def, proxPhi_def, heq, h2γ, div_inv_eq_mul]
  ring

/-- Variational upper bound `moreauEnvPhi P L x ≤ Φ(z) + L * ‖z - x‖ ^ 2` for every `z`. -/
theorem moreauEnvPhi_le {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x z : EuclideanSpace ℝ (Fin dx)) :
    moreauEnvPhi P L x ≤ primalFun P.f P.Y z + L * ‖z - x‖ ^ 2 := by
  obtain ⟨hγ, _, hLγ, _, h2γ⟩ := step_param_facts hL
  have hle := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex
    (isWeaklyConvex_primalFun hdom hsmooth hconc)
    (continuous_primalFun hdom hsmooth hconc) hγ hLγ x z
  rw [moreauEnvPhi_def]
  refine hle.trans_eq ?_
  rw [h2γ, div_inv_eq_mul, norm_sub_rev x z]
  ring

/-- Gradient of `moreauEnvPhi P L` at `x` is `(2 * L) • (x - proxPhi P L x)`. -/
theorem hasGradientAt_moreauEnvPhi {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    HasGradientAt (moreauEnvPhi P L) ((2 * L) • (x - proxPhi P L x)) x := by
  obtain ⟨hγ, _, hLγ, hinv, _⟩ := step_param_facts hL
  have hg := NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex
    (isWeaklyConvex_primalFun hdom hsmooth hconc)
    (continuous_primalFun hdom hsmooth hconc) hγ hLγ x
  rw [hinv] at hg
  exact hg

/-- Gradient identity `∇ (moreauEnvPhi P L) x = (2 * L) • (x - proxPhi P L x)`. -/
theorem gradient_moreauEnvPhi {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ∇ (moreauEnvPhi P L) x = (2 * L) • (x - proxPhi P L x) :=
  (hasGradientAt_moreauEnvPhi hL hdom hsmooth hconc x).gradient

/-- Continuity of `∇ (moreauEnvPhi P L)` under the standing minimax assumptions with `0 < L`. -/
theorem continuous_gradient_moreauEnvPhi {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ) :
    Continuous (∇ (moreauEnvPhi P L)) := by
  obtain ⟨hγ, _, hLγ, _, _⟩ := step_param_facts hL
  have hlip := NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isWeaklyConvex
    (isWeaklyConvex_primalFun hdom hsmooth hconc)
    (continuous_primalFun hdom hsmooth hconc) hγ hLγ
  exact hlip.continuous

/-- **Proximal stationarity identity** `∇Φ(proxPhi P L x) = ∇Φ_{1/(2L)}(x)`: at
`z = proxPhi P L x`, the gradient of `primalFun P.f P.Y` equals `(2 * L) • (x - z)` and hence
equals `∇ (moreauEnvPhi P L) x`. -/
theorem gradient_primalFun_proxPhi {P : MinimaxProblem dx dy}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    ∇ (primalFun P.f P.Y) (proxPhi P L x) = ∇ (moreauEnvPhi P L) x := by
  set z : EuclideanSpace ℝ (Fin dx) := proxPhi P L x
  let ψ : EuclideanSpace ℝ (Fin dx) → ℝ :=
    fun w ↦ primalFun P.f P.Y w + L * ‖w - x‖ ^ 2
  have hmin : IsLocalMin ψ z := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    change primalFun P.f P.Y z + L * ‖z - x‖ ^ 2 ≤ primalFun P.f P.Y w + L * ‖w - x‖ ^ 2
    have h1 := moreauEnvPhi_eq hL hdom hsmooth hconc x
    have h2 := moreauEnvPhi_le hL hdom hsmooth hconc x w
    rw [norm_sub_rev x z] at h1
    linarith
  have hd_phi : HasFDerivAt (primalFun P.f P.Y)
      (innerSL ℝ (∇ (primalFun P.f P.Y) z)) z :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (gradient_primalFun hdom hsmooth hconc z ▸ hasGradientAt_primalFun hdom hsmooth hconc z)
  have hd_quad : HasFDerivAt (fun w ↦ L * ‖w - x‖ ^ 2)
      (innerSL ℝ ((2 * L) • (z - x))) z := by
    have hsq := ((hasStrictFDerivAt_norm_sq (z - x)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x)).const_mul L
    refine hsq.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have hd_psi : HasFDerivAt ψ
      (innerSL ℝ (∇ (primalFun P.f P.Y) z + (2 * L) • (z - x))) z := by
    simpa only [ψ, map_add] using hd_phi.fun_add hd_quad
  have hzero : innerSL ℝ (∇ (primalFun P.f P.Y) z + (2 * L) • (z - x)) = 0 :=
    hmin.hasFDerivAt_eq_zero hd_psi
  set v : EuclideanSpace ℝ (Fin dx) := ∇ (primalFun P.f P.Y) z + (2 * L) • (z - x)
  have hv0 : ⟪v, v⟫_ℝ = 0 := by
    simpa using DFunLike.congr_fun hzero v
  have hv_eq : v = 0 := inner_self_eq_zero.mp hv0
  rw [gradient_moreauEnvPhi hL hdom hsmooth hconc x]
  have hsub : ∇ (primalFun P.f P.Y) z = -((2 * L) • (z - x)) := eq_neg_of_add_eq_zero_left hv_eq
  rw [hsub, ← smul_neg, neg_sub]

/-- Under `IsJointlyC2On f Y` on convex `Y`, a uniform cross-derivative operator-norm bound
`‖crossSecondDeriv f x y‖ ≤ b` implies `b`-Lipschitz continuity of `y ↦ gradX f x y` on `Y`. -/
theorem norm_gradX_sub_le_of_norm_crossSecondDeriv_le (hY : Convex ℝ Y)
    (hc2 : IsJointlyC2On f Y) {b : ℝ}
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ‖crossSecondDeriv f x y‖ ≤ b)
    (x : EuclideanSpace ℝ (Fin dx)) {y y' : EuclideanSpace ℝ (Fin dy)}
    (hy : y ∈ Y) (hy' : y' ∈ Y) :
    ‖gradX f x y - gradX f x y'‖ ≤ b * ‖y - y'‖ := by
  rcases hc2 with ⟨U, hU, hsub, hc2U⟩
  have hdiff : ∀ z ∈ Y, HasFDerivWithinAt (fun w ↦ gradX f x w) (crossSecondDeriv f x z) Y z := by
    intro z hz
    have hpz : (x, z) ∈ U := hsub ⟨trivial, hz⟩
    have hc2_at : ContDiffAt ℝ 2 (Function.uncurry f) (x, z) :=
      hc2U.contDiffAt (hU.mem_nhds hpz)
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, z) :=
      (hc2_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have heq : (fun w ↦ gradX f x w) =ᶠ[𝓝 z]
        fun w ↦ fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (x, w)) := by
      have hopen_slice : IsOpen {w | (x, w) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_slice.mem_nhds hpz] with w hw
      exact gradX_eq_fstSliceGradCLM ((hc2U.contDiffAt (hU.mem_nhds hw)).differentiableAt
        two_ne_zero)
    have hcomp_diff : DifferentiableAt ℝ (fun w ↦ gradX f x w) z := by
      have h1 : DifferentiableAt ℝ
          (fun w ↦ fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (x, w))) z :=
        (fstSliceGradCLM dx dy).differentiableAt.comp z
          (hfderiv_diff.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
      exact h1.congr_of_eventuallyEq heq
    rw [crossSecondDeriv_def]
    exact hcomp_diff.hasFDerivAt.hasFDerivWithinAt
  exact hY.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff (hb x) hy' hy

/-- By Schwarz symmetry of the second Fréchet derivative under `IsJointlyC2On f Y`, a bound
`‖crossSecondDeriv f x y‖ ≤ b` also implies `b`-Lipschitz continuity of `x ↦ gradY f x y` for
every `y ∈ Y`. -/
theorem norm_gradY_sub_le_of_norm_crossSecondDeriv_le
    (hc2 : IsJointlyC2On f Y) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ Y, ‖crossSecondDeriv f x y‖ ≤ b)
    (x x' : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ Y) :
    ‖gradY f x y - gradY f x' y‖ ≤ b * ‖x - x'‖ := by
  rcases hc2 with ⟨U, hU, hsub, hc2U⟩
  let ιx := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))
  let ιy := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dx)) (EuclideanSpace ℝ (Fin dy))
  have hpoint : ∀ z : EuclideanSpace ℝ (Fin dx),
      DifferentiableAt ℝ (fun w ↦ gradY f w y) z ∧
        ‖fderiv ℝ (fun w ↦ gradY f w y) z‖ ≤ b := by
    intro z
    have hpz : (z, y) ∈ U := hsub ⟨trivial, hy⟩
    have hc2_at : ContDiffAt ℝ 2 (Function.uncurry f) (z, y) :=
      hc2U.contDiffAt (hU.mem_nhds hpz)
    have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (z, y) :=
      hc2_at.isSymmSndFDerivAt (by simp)
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (z, y) :=
      (hc2_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have heqY : (fun w ↦ gradY f w y) =ᶠ[𝓝 z]
        fun w ↦ sndSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (w, y)) := by
      have hopen_x : IsOpen {w | (w, y) ∈ U} :=
        hU.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen_x.mem_nhds hpz] with w hw
      exact gradY_eq_sndSliceGradCLM ((hc2U.contDiffAt (hU.mem_nhds hw)).differentiableAt
        two_ne_zero)
    have heqX : (fun v ↦ gradX f z v) =ᶠ[𝓝 y]
        fun v ↦ fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (z, v)) := by
      have hopen_y : IsOpen {v | (z, v) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_y.mem_nhds hpz] with v hv
      exact gradX_eq_fstSliceGradCLM ((hc2U.contDiffAt (hU.mem_nhds hv)).differentiableAt
        two_ne_zero)
    have hpath_x : HasFDerivAt (fun w ↦ (w, y)) ιx z := by
      have hadd : (fun w ↦ (w, y)) = fun w ↦ ιx w + (0, y) := by funext w; simp [ιx]
      exact hadd ▸ ιx.hasFDerivAt.add_const (0, y)
    have hpath_y : HasFDerivAt (fun v ↦ (z, v)) ιy y := by
      have hadd : (fun v ↦ (z, v)) = fun v ↦ ιy v + (z, 0) := by funext v; simp [ιy]
      exact hadd ▸ ιy.hasFDerivAt.add_const (z, 0)
    have hdY_comp : HasFDerivAt
        (fun w ↦ sndSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (w, y)))
        ((sndSliceGradCLM dx dy).comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y)).comp ιx)) z :=
      (sndSliceGradCLM dx dy).hasFDerivAt.comp z (hfderiv_diff.hasFDerivAt.comp z hpath_x)
    have hdX_comp : HasFDerivAt
        (fun v ↦ fstSliceGradCLM dx dy (fderiv ℝ (Function.uncurry f) (z, v)))
        ((fstSliceGradCLM dx dy).comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y)).comp ιy)) y :=
      (fstSliceGradCLM dx dy).hasFDerivAt.comp y (hfderiv_diff.hasFDerivAt.comp y hpath_y)
    have hdY := hdY_comp.congr_of_eventuallyEq heqY
    have hdX := hdX_comp.congr_of_eventuallyEq heqX
    refine ⟨hdY.differentiableAt, ?_⟩
    rw [hdY.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hb0 fun u ↦ ?_
    set Dy := ((sndSliceGradCLM dx dy).comp
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y)).comp ιx)) u
    by_cases hDy : ‖Dy‖ = 0
    · rw [hDy]; positivity
    have hpos : 0 < ‖Dy‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDy)
    have hadj : ⟪Dy, Dy⟫_ℝ = ⟪crossSecondDeriv f z y Dy, u⟫_ℝ := by
      have hlhs : ⟪Dy, Dy⟫_ℝ =
          fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y) (u, 0) (0, Dy) :=
        inner_sndSliceGradCLM (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y) (u, 0)) Dy
      have hrhs : ⟪crossSecondDeriv f z y Dy, u⟫_ℝ =
          fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y) (0, Dy) (u, 0) := by
        rw [crossSecondDeriv_def, hdX.fderiv]
        exact inner_fstSliceGradCLM (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z, y) (0, Dy)) u
      rw [hlhs, hrhs]
      exact hsymm (u, 0) (0, Dy)
    have hsq : ‖Dy‖ * ‖Dy‖ ≤ (b * ‖u‖) * ‖Dy‖ := by
      calc ‖Dy‖ * ‖Dy‖
          = ⟪Dy, Dy⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
        _ = ⟪crossSecondDeriv f z y Dy, u⟫_ℝ := hadj
        _ ≤ ‖crossSecondDeriv f z y Dy‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ (‖crossSecondDeriv f z y‖ * ‖Dy‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_opNorm (crossSecondDeriv f z y) Dy) (norm_nonneg u)
        _ ≤ (b * ‖Dy‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hb z y hy) (norm_nonneg Dy)) (norm_nonneg u)
        _ = (b * ‖u‖) * ‖Dy‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hpoint z).1.hasFDerivAt.hasFDerivWithinAt)
    (fun z _ ↦ (hpoint z).2) (mem_univ x') (mem_univ x)

end RegularityAndMoreau

end Papers.arxiv_2609_30877

end

end
