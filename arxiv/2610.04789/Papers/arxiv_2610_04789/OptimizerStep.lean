

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solmaz Kia, "From Inverse Problems to
   Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
   Optimization", arXiv:2610.04789v1, https://arxiv.org/abs/2610.04789v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.Optimization.FirstOrder.LBFGS
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Adjoint-Driven L-BFGS Optimization Step and Wolfe Line Search

Formalization of the gradient-based optimization step built on top of discrete adjoint gradients
in Solmaz Kia, *From Inverse Problems to Adjoint Gradients: A Discrete, Implementation-Oriented
Tutorial on PDE-Constrained Optimization* (`arXiv:2610.04789v1`, `Tutorial.tex`, Sections 5
(`sec:solver`) and 6 (`sec:discrete-wave`)).

## Main declarations

* `DiscreteAdjoint.lineSearchSlice`, `DiscreteAdjoint.hasDerivAt_lineSearchSlice_at`,
  `DiscreteAdjoint.hasDerivAt_lineSearchSlice`,
  `DiscreteAdjoint.exists_descent_interval_of_dotProduct_lt_zero`: directional line-search objective
  $\phi(\alpha) = J(p + \alpha d)$, exact directional derivative via the coordinate gradient, and
  existence of a strict descent interval $(0, \bar{\alpha}]$ whenever $g^\top d < 0$.
* `DiscreteAdjoint.IsAdjointWolfeStep`, `DiscreteAdjoint.isAdjointWolfeStep_iff_grad`,
  `DiscreteAdjoint.exists_isAdjointWolfeStep`,
  `DiscreteAdjoint.curvature_pos_of_isAdjointWolfeStep`: weak Wolfe line-search conditions for
  adjoint-driven optimization, existence of a Wolfe step with strict objective decrease, and
  automatic preservation of the strict secant curvature condition $y^\top s > 0$ when $c_2 < 1$.
* `DiscreteAdjoint.adjointLbfgsDir`, `DiscreteAdjoint.adjointLbfgsDir_eq_neg_inv_mulVec`,
  `DiscreteAdjoint.adjointLbfgsDir_eq_twoLoop`, `DiscreteAdjoint.adjointLbfgsDir_eq_forwardSweep`,
  `DiscreteAdjoint.dotProduct_adjointLbfgsDir_lt_zero`: L-BFGS search direction via the two-loop
  recursion, equivalence with the dense inverse-BFGS approximation and explicit forward/backward
  sweeps, and strict descent for nonzero gradients.
* `DiscreteAdjoint.safeLbfgsPushPair`, `DiscreteAdjoint.forall_curv_safeLbfgsPushPair`,
  `DiscreteAdjoint.length_safeLbfgsPushPair_le`: bounded-memory L-BFGS update guarded by
  $y^\top s > 0$, resetting the history when nonpositive curvature occurs (e.g., under bound
  projection).
* `DiscreteAdjoint.adjointLbfgsStep_descent_and_wolfe`: combined one-iteration theorem linking
  `AdjointSensitivity.IsFirstOrderAdjoint`, `adjointLbfgsDir`, `IsAdjointWolfeStep`, strict
  objective reduction, strict positive curvature, and memory-invariant preservation.
* `DiscreteAdjoint.exists_finTwo_adjointLbfgs_wolfe_witness`,
  `DiscreteAdjoint.exists_finTwo_adjointLbfgsStep_descent_and_wolfe`,
  `DiscreteAdjoint.not_isAdjointWolfeStep_finTwo_unit_step`: concrete `Fin 2` quadratic
  constrained-optimization witnesses covering L-BFGS directions, Wolfe step acceptance/rejection,
  positive curvature, and both accepted and reset branches of `safeLbfgsPushPair`.

## Source correspondence

Anchored to `Tutorial.tex`:
* Section 5 (`sec:solver`): directional line-search objective, local
  descent interval `(0, αBar]`, Wolfe line-search conditions, L-BFGS search direction and two-loop
  recursion, and bounded-memory pair updates.
* Section 6.3 (`sec:numerical-demonstration`): curvature-guarded memory update
  `safeLbfgsPushPair` resetting L-BFGS memory when $s^\top y \le 0$.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open Filter Set Topology
open scoped Matrix

/-! ### 1. Directional Line-Search Objective and Descent Interval -/

section LineSearchSlice

/-- Directional line-search slice `α ↦ Jred (p + α • d)` along search direction `d` from `p`. -/
def lineSearchSlice {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ)
    (p d : UIdx → ℝ) (α : ℝ) : ℝ :=
  Jred (p + α • d)

/-- Definitional unfolding of `DiscreteAdjoint.lineSearchSlice`. -/
theorem lineSearchSlice_def {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ) (p d : UIdx → ℝ) :
    lineSearchSlice Jred p d = fun α ↦ Jred (p + α • d) := rfl

@[simp, grind =]
theorem lineSearchSlice_apply {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ)
    (p d : UIdx → ℝ) (α : ℝ) :
    lineSearchSlice Jred p d α = Jred (p + α • d) := rfl

/-- Directional derivative of `lineSearchSlice Jred p d` at step length `α`: when `Jred` is
differentiable at `p + α • d`, `(lineSearchSlice Jred p d)' α = coordGrad Jred (p + α • d) ⬝ᵥ d`. -/
theorem hasDerivAt_lineSearchSlice_at {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ} {α : ℝ}
    (hJ : DifferentiableAt ℝ Jred (p + α • d)) :
    HasDerivAt (lineSearchSlice Jred p d)
      (AdjointSensitivity.coordGrad Jred (p + α • d) ⬝ᵥ d) α := by
  have hcomp := hJ.hasFDerivAt.comp_hasDerivAt α
    (((hasDerivAt_id' α).smul_const d).const_add p)
  have hcomp' : HasDerivAt (lineSearchSlice Jred p d) (fderiv ℝ Jred (p + α • d) d) α := by
    convert hcomp using 1
    · ext t
      simp [lineSearchSlice_apply]
    · rw [one_smul]
  rwa [AdjointSensitivity.fderiv_eq_dotProduct_coordGrad] at hcomp'

/-- Directional derivative of `lineSearchSlice Jred p d` at `α = 0`:
`(lineSearchSlice Jred p d)' 0 = coordGrad Jred p ⬝ᵥ d`. -/
theorem hasDerivAt_lineSearchSlice {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ} (hJ : DifferentiableAt ℝ Jred p) :
    HasDerivAt (lineSearchSlice Jred p d) (AdjointSensitivity.coordGrad Jred p ⬝ᵥ d) 0 := by
  have hJ0 : DifferentiableAt ℝ Jred (p + (0 : ℝ) • d) := by simpa using hJ
  simpa using hasDerivAt_lineSearchSlice_at hJ0

/-- Existence of a strict descent interval `(0, αBar]` whenever `Jred` is differentiable at `p`
and `coordGrad Jred p ⬝ᵥ d < 0`. -/
theorem exists_descent_interval_of_dotProduct_lt_zero {UIdx : Type*} [Fintype UIdx]
    [DecidableEq UIdx] {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ}
    (hJ : DifferentiableAt ℝ Jred p)
    (hdesc : AdjointSensitivity.coordGrad Jred p ⬝ᵥ d < 0) :
    ∃ αBar > (0 : ℝ), ∀ α ∈ Set.Ioc 0 αBar, Jred (p + α • d) < Jred p := by
  have hderiv : HasDerivAt (lineSearchSlice Jred p d)
      (AdjointSensitivity.coordGrad Jred p ⬝ᵥ d) 0 := hasDerivAt_lineSearchSlice hJ
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (Jred (p + t • d) - Jred p) < 0 := by
    simpa [lineSearchSlice_apply, zero_add, smul_eq_mul] using
      hderiv.tendsto_slope_zero_right.eventually (gt_mem_nhds hdesc)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  rcases hev with ⟨δ, hδ_pos, hsub⟩
  refine ⟨δ / 2, half_pos hδ_pos, fun α hα ↦ ?_⟩
  have hIoo : α ∈ Set.Ioo 0 δ := ⟨hα.1, hα.2.trans_lt (half_lt_self hδ_pos)⟩
  have hmul : α⁻¹ * (Jred (p + α • d) - Jred p) < 0 := hsub hIoo
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα.1
  rcases mul_neg_iff.mp hmul with ⟨_, hsub_neg⟩ | ⟨hinv_neg, _⟩
  · exact sub_neg.mp hsub_neg
  · linarith

end LineSearchSlice

/-! ### 2. Wolfe Line-Search Conditions for Adjoint Optimization -/

section WolfeConditions

/-- Weak Wolfe line-search conditions for the reduced objective `Jred` at iterate `p` along
direction `d` with parameters `(c₁, c₂)` and step length `α`: Armijo sufficient decrease and the
weak Wolfe curvature condition on `lineSearchSlice Jred p d`. -/
def IsAdjointWolfeStep {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ)
    (p d : UIdx → ℝ) (c₁ c₂ α : ℝ) : Prop :=
  Optimization.SatisfiesWeakWolfe (lineSearchSlice Jred p d) c₁ c₂ α

/-- Definitional unfolding of `DiscreteAdjoint.IsAdjointWolfeStep`. -/
theorem isAdjointWolfeStep_def {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ)
    (p d : UIdx → ℝ) (c₁ c₂ α : ℝ) :
    IsAdjointWolfeStep Jred p d c₁ c₂ α =
      Optimization.SatisfiesWeakWolfe (lineSearchSlice Jred p d) c₁ c₂ α := rfl

@[simp, grind =]
theorem isAdjointWolfeStep_iff {UIdx : Type*} (Jred : (UIdx → ℝ) → ℝ)
    (p d : UIdx → ℝ) (c₁ c₂ α : ℝ) :
    IsAdjointWolfeStep Jred p d c₁ c₂ α ↔
      0 < α ∧
        Jred (p + α • d) ≤ Jred p + c₁ * α * deriv (lineSearchSlice Jred p d) 0 ∧
        c₂ * deriv (lineSearchSlice Jred p d) 0 ≤ deriv (lineSearchSlice Jred p d) α := by
  rw [isAdjointWolfeStep_def, Optimization.satisfiesWeakWolfe_iff, lineSearchSlice_apply,
    lineSearchSlice_apply, zero_smul, add_zero]

/-- Explicit gradient characterization of `DiscreteAdjoint.IsAdjointWolfeStep` when `Jred` is
differentiable at `p` and `p + α • d`: expresses both the Armijo sufficient-decrease inequality and
the Wolfe curvature inequality directly via `AdjointSensitivity.coordGrad Jred`. -/
theorem isAdjointWolfeStep_iff_grad {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ} {c₁ c₂ α : ℝ}
    (hp : DifferentiableAt ℝ Jred p) (hα : DifferentiableAt ℝ Jred (p + α • d)) :
    IsAdjointWolfeStep Jred p d c₁ c₂ α ↔
      0 < α ∧
        Jred (p + α • d) ≤ Jred p + c₁ * α * (AdjointSensitivity.coordGrad Jred p ⬝ᵥ d) ∧
        c₂ * (AdjointSensitivity.coordGrad Jred p ⬝ᵥ d) ≤
          AdjointSensitivity.coordGrad Jred (p + α • d) ⬝ᵥ d := by
  rw [isAdjointWolfeStep_def,
    Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt
      (hasDerivAt_lineSearchSlice hp) (hasDerivAt_lineSearchSlice_at hα),
    lineSearchSlice_apply, lineSearchSlice_apply, zero_smul, add_zero]

/-- Existence of a weak Wolfe step length `α > 0` with strict objective decrease
`Jred (p + α • d) < Jred p` for a globally differentiable objective `Jred` bounded below along
`α ≥ 0` in a descent direction `coordGrad Jred p ⬝ᵥ d < 0`. -/
theorem exists_isAdjointWolfeStep {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ} {c₁ c₂ : ℝ}
    (hJ : Differentiable ℝ Jred)
    (hbdd : BddBelow (lineSearchSlice Jred p d '' Set.Ici 0))
    (hdesc : AdjointSensitivity.coordGrad Jred p ⬝ᵥ d < 0)
    (hc₁ : 0 < c₁) (hc₁Lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, IsAdjointWolfeStep Jred p d c₁ c₂ α ∧ Jred (p + α • d) < Jred p := by
  have hfdesc : fderiv ℝ Jred p d < 0 := by
    rwa [AdjointSensitivity.fderiv_eq_dotProduct_coordGrad]
  have hbdd_ray : BddBelow ((fun t : ℝ ↦ Jred (p + t • d)) '' Set.Ici 0) := by
    simpa only [lineSearchSlice_def] using hbdd
  obtain ⟨α, hα_pos, hsw⟩ :=
    Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow hJ hbdd_ray hfdesc hc₁ hc₁Lt hc₁₂
  have hsw_slice : Optimization.SatisfiesStrongWolfe (lineSearchSlice Jred p d) c₁ c₂ α := by
    simpa only [lineSearchSlice_def] using hsw
  have hd0 : deriv (lineSearchSlice Jred p d) 0 < 0 := by
    rwa [(hasDerivAt_lineSearchSlice (hJ p)).deriv]
  have hww : Optimization.SatisfiesWeakWolfe (lineSearchSlice Jred p d) c₁ c₂ α :=
    hsw_slice.satisfiesWeakWolfe hd0.le
  have hlt : Jred (p + α • d) < Jred p := by
    have hslice_lt := hww.satisfiesArmijo.lt_zero hc₁ hd0
    simpa only [lineSearchSlice_apply, zero_smul, add_zero] using hslice_lt
  exact ⟨α, hα_pos, (isAdjointWolfeStep_def Jred p d c₁ c₂ α).mpr hww, hlt⟩

/-- Strict curvature automatic guarantee: any Wolfe step `IsAdjointWolfeStep Jred p d c₁ c₂ α`
with `c₂ < 1` along a descent direction `coordGrad Jred p ⬝ᵥ d < 0` yields strict positive
secant curvature `0 < y ⬝ᵥ s` for `s = α • d` and
`y = coordGrad Jred (p + α • d) - coordGrad Jred p`. -/
theorem curvature_pos_of_isAdjointWolfeStep {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {p d : UIdx → ℝ} {c₁ c₂ α : ℝ}
    (hp : DifferentiableAt ℝ Jred p) (hα : DifferentiableAt ℝ Jred (p + α • d))
    (hwolfe : IsAdjointWolfeStep Jred p d c₁ c₂ α)
    (hdesc : AdjointSensitivity.coordGrad Jred p ⬝ᵥ d < 0) (hc₂ : c₂ < 1) :
    0 < (AdjointSensitivity.coordGrad Jred (p + α • d) - AdjointSensitivity.coordGrad Jred p) ⬝ᵥ
      (α • d) := by
  obtain ⟨hα_pos, _, hcurv⟩ := (isAdjointWolfeStep_iff_grad hp hα).mp hwolfe
  have hdiff_pos :
      0 < AdjointSensitivity.coordGrad Jred (p + α • d) ⬝ᵥ d -
        AdjointSensitivity.coordGrad Jred p ⬝ᵥ d := by
    have hprod_pos : 0 < (c₂ - 1) * (AdjointSensitivity.coordGrad Jred p ⬝ᵥ d) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hc₂) hdesc
    linarith
  simp only [sub_dotProduct, dotProduct_smul, smul_eq_mul]
  exact mul_pos hα_pos hdiff_pos

end WolfeConditions

/-! ### 3. Adjoint-L-BFGS Search Direction, Curvature Guard, and One-Step Theorem -/

section LbfgsDirectionAndUpdate

/-- L-BFGS search direction `d = -B *ᵥ g` computed via the scaled two-loop recursion from
newest-first curvature history `pairs` and reduced gradient `g`. -/
noncomputable def adjointLbfgsDir {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (g : UIdx → ℝ) : UIdx → ℝ :=
  Optimization.lbfgsDir pairs g

/-- Definitional unfolding of `DiscreteAdjoint.adjointLbfgsDir`. -/
theorem adjointLbfgsDir_def {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (g : UIdx → ℝ) :
    adjointLbfgsDir pairs g = Optimization.lbfgsDir pairs g := rfl

@[simp, grind =]
theorem adjointLbfgsDir_nil {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx] (g : UIdx → ℝ) :
    adjointLbfgsDir [] g = -g := by
  rw [adjointLbfgsDir_def, Optimization.lbfgsDir_nil]

@[simp]
theorem adjointLbfgsDir_zero {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) :
    adjointLbfgsDir pairs 0 = 0 := by
  rw [adjointLbfgsDir_def, Optimization.lbfgsDir_zero]

/-- Dense inverse-Hessian representation of `DiscreteAdjoint.adjointLbfgsDir`. -/
theorem adjointLbfgsDir_eq_neg_inv_mulVec {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (g : UIdx → ℝ) :
    adjointLbfgsDir pairs g =
      -(Optimization.lbfgsInvMatrix (Optimization.lbfgsScaleGamma pairs • 1) pairs *ᵥ g) := by
  rw [adjointLbfgsDir_def, Optimization.lbfgsDir_eq_neg_mulVec]

/-- Two-loop recursion form of `DiscreteAdjoint.adjointLbfgsDir`. -/
theorem adjointLbfgsDir_eq_twoLoop {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (g : UIdx → ℝ) :
    adjointLbfgsDir pairs g =
      -(Optimization.lbfgsTwoLoop (Optimization.lbfgsScaleGamma pairs • 1) pairs g) := by
  rw [adjointLbfgsDir_def, Optimization.lbfgsDir_def]

/-- Explicit backward/forward two-pass sweep form of `DiscreteAdjoint.adjointLbfgsDir`. -/
theorem adjointLbfgsDir_eq_forwardSweep {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (g : UIdx → ℝ) :
    adjointLbfgsDir pairs g =
      -(Optimization.lbfgsForwardSweep (Optimization.lbfgsScaleGamma pairs • 1) pairs g) := by
  rw [adjointLbfgsDir_eq_twoLoop, Optimization.lbfgsTwoLoop_eq_lbfgsForwardSweep]

/-- Strict descent property of `DiscreteAdjoint.adjointLbfgsDir`: when every stored curvature pair
satisfies `0 < q.2 ⬝ᵥ q.1` and `g ≠ 0`, `g ⬝ᵥ adjointLbfgsDir pairs g < 0`. -/
theorem dotProduct_adjointLbfgsDir_lt_zero {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {pairs : List ((UIdx → ℝ) × (UIdx → ℝ))} (hcurv : ∀ q ∈ pairs, 0 < q.2 ⬝ᵥ q.1)
    {g : UIdx → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ adjointLbfgsDir pairs g < 0 := by
  rw [adjointLbfgsDir_def]
  exact Optimization.dotProduct_lbfgsDir_lt_zero hcurv hg

/-- Curvature-guarded bounded-memory L-BFGS history update: pushes `(s, y)` and retains at most `M`
pairs when `0 < y ⬝ᵥ s`, and resets the memory to `[]` otherwise (preventing non-descent directions
after bound projections). -/
noncomputable def safeLbfgsPushPair {UIdx : Type*} [Fintype UIdx] (M : ℕ) (s y : UIdx → ℝ)
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) : List ((UIdx → ℝ) × (UIdx → ℝ)) :=
  if 0 < y ⬝ᵥ s then Optimization.lbfgsPushPair M s y pairs else []

/-- Definitional unfolding of `DiscreteAdjoint.safeLbfgsPushPair`. -/
theorem safeLbfgsPushPair_def {UIdx : Type*} [Fintype UIdx] (M : ℕ) (s y : UIdx → ℝ)
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) :
    safeLbfgsPushPair M s y pairs =
      if 0 < y ⬝ᵥ s then Optimization.lbfgsPushPair M s y pairs else [] := rfl

@[simp]
theorem safeLbfgsPushPair_of_pos {UIdx : Type*} [Fintype UIdx] (M : ℕ) {s y : UIdx → ℝ}
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (hs : 0 < y ⬝ᵥ s) :
    safeLbfgsPushPair M s y pairs = Optimization.lbfgsPushPair M s y pairs := by
  simp [safeLbfgsPushPair_def, hs]

@[simp]
theorem safeLbfgsPushPair_of_nonpos {UIdx : Type*} [Fintype UIdx] (M : ℕ) {s y : UIdx → ℝ}
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) (hs : y ⬝ᵥ s ≤ 0) :
    safeLbfgsPushPair M s y pairs = [] := by
  simp [safeLbfgsPushPair_def, hs]

/-- Unconditional preservation of strict positive curvature under
`DiscreteAdjoint.safeLbfgsPushPair`, even when `y ⬝ᵥ s ≤ 0` triggers a memory reset. -/
theorem forall_curv_safeLbfgsPushPair {UIdx : Type*} [Fintype UIdx] (M : ℕ) (s y : UIdx → ℝ)
    {pairs : List ((UIdx → ℝ) × (UIdx → ℝ))} (hcurv : ∀ q ∈ pairs, 0 < q.2 ⬝ᵥ q.1) :
    ∀ q ∈ safeLbfgsPushPair M s y pairs, 0 < q.2 ⬝ᵥ q.1 := by
  by_cases hs : 0 < y ⬝ᵥ s
  · rw [safeLbfgsPushPair_of_pos M pairs hs]
    exact Optimization.forall_curv_lbfgsPushPair M hs hcurv
  · rw [safeLbfgsPushPair_of_nonpos M pairs (not_lt.mp hs)]
    intro q hq
    simp at hq

/-- Memory-capacity bound `(safeLbfgsPushPair M s y pairs).length ≤ M`. -/
theorem length_safeLbfgsPushPair_le {UIdx : Type*} [Fintype UIdx] (M : ℕ) (s y : UIdx → ℝ)
    (pairs : List ((UIdx → ℝ) × (UIdx → ℝ))) :
    (safeLbfgsPushPair M s y pairs).length ≤ M := by
  by_cases hs : 0 < y ⬝ᵥ s
  · rw [safeLbfgsPushPair_of_pos M pairs hs]
    exact Optimization.length_lbfgsPushPair_le M s y pairs
  · rw [safeLbfgsPushPair_of_nonpos M pairs (not_lt.mp hs)]
    simp

/-- **Combined One-Iteration Adjoint-L-BFGS Step Theorem**: given a state map `xMap` locally
solving `F (xMap u') u' = 0` near `p` with `xMap p = x`, a first-order adjoint multiplier `lam`
(`AdjointSensitivity.IsFirstOrderAdjoint J F x p lam`) yielding a nonzero reduced gradient
`g = (partialJacU F x p)ᵀ *ᵥ lam + partialGradU J x p ≠ 0`, a positive-curvature L-BFGS history
`pairs`, and Wolfe parameters `0 < c₁ < 1` and `c₁ ≤ c₂ < 1`, the L-BFGS direction
`d = adjointLbfgsDir pairs g` is a strict descent direction and admits a Wolfe step length `α > 0`
producing strict objective decrease, strict positive curvature `0 < y ⬝ᵥ s`, acceptance by
`safeLbfgsPushPair`, and preservation of both the positive-curvature and memory-length invariants.
-/
theorem adjointLbfgsStep_descent_and_wolfe
    {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    {pairs : List ((UIdx → ℝ) × (UIdx → ℝ))} {M : ℕ} {c₁ c₂ : ℝ}
    (hx_eq : xMap p = x)
    (hF_ev : ∀ᶠ u' in 𝓝 p, F (xMap u') u' = 0)
    (hJ : Differentiable ℝ (Function.uncurry J))
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, p))
    (hxMap : Differentiable ℝ xMap)
    (hlam : AdjointSensitivity.IsFirstOrderAdjoint J F x p lam)
    (hg_ne : (AdjointSensitivity.partialJacU F x p)ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradU J x p ≠ 0)
    (hcurv : ∀ q ∈ pairs, 0 < q.2 ⬝ᵥ q.1)
    (hbdd : BddBelow (lineSearchSlice (fun u' ↦ J (xMap u') u') p
      (adjointLbfgsDir pairs
        ((AdjointSensitivity.partialJacU F x p)ᵀ *ᵥ lam +
          AdjointSensitivity.partialGradU J x p)) '' Set.Ici 0))
    (hc₁ : 0 < c₁) (hc₁Lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (hc₂Lt : c₂ < 1) :
    let Jred : (UIdx → ℝ) → ℝ := fun u' ↦ J (xMap u') u'
    let g : UIdx → ℝ := (AdjointSensitivity.partialJacU F x p)ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradU J x p
    let d : UIdx → ℝ := adjointLbfgsDir pairs g
    g ⬝ᵥ d < 0 ∧
      ∃ α > 0,
        let s : UIdx → ℝ := α • d
        let y : UIdx → ℝ := AdjointSensitivity.coordGrad Jred (p + α • d) -
          AdjointSensitivity.coordGrad Jred p
        IsAdjointWolfeStep Jred p d c₁ c₂ α ∧
        Jred (p + α • d) < Jred p ∧
        0 < y ⬝ᵥ s ∧
        safeLbfgsPushPair M s y pairs = Optimization.lbfgsPushPair M s y pairs ∧
        (∀ q ∈ safeLbfgsPushPair M s y pairs, 0 < q.2 ⬝ᵥ q.1) ∧
        (safeLbfgsPushPair M s y pairs).length ≤ M := by
  intro Jred g d
  have hJred_diff : Differentiable ℝ Jred :=
    hJ.comp (hxMap.prodMk differentiable_id)
  have hg_eq : AdjointSensitivity.coordGrad Jred p = g := by
    have hlam' : AdjointSensitivity.IsFirstOrderAdjoint J F (xMap p) p lam := by
      rwa [hx_eq]
    have hF' : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p) := by
      rwa [hx_eq]
    have hred := AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint
      hF_ev (hJ (xMap p, p)) hF' (hxMap p) hlam'
    rw [hx_eq, add_comm] at hred
    exact hred
  have hdesc_g : g ⬝ᵥ d < 0 := dotProduct_adjointLbfgsDir_lt_zero hcurv hg_ne
  have hdesc_grad : AdjointSensitivity.coordGrad Jred p ⬝ᵥ d < 0 := by
    rwa [hg_eq]
  obtain ⟨α, hα_pos, hwolfe, hdec⟩ :=
    exists_isAdjointWolfeStep hJred_diff hbdd hdesc_grad hc₁ hc₁Lt hc₁₂
  have hy_curv : 0 < (AdjointSensitivity.coordGrad Jred (p + α • d) -
      AdjointSensitivity.coordGrad Jred p) ⬝ᵥ (α • d) :=
    curvature_pos_of_isAdjointWolfeStep (hJred_diff p) (hJred_diff (p + α • d))
      hwolfe hdesc_grad hc₂Lt
  refine ⟨hdesc_g, α, hα_pos, hwolfe, hdec, hy_curv,
    safeLbfgsPushPair_of_pos M pairs hy_curv,
    forall_curv_safeLbfgsPushPair M (α • d) _ hcurv,
    length_safeLbfgsPushPair_le M (α • d) _ pairs⟩

end LbfgsDirectionAndUpdate

/-! ### 4. Concrete `Fin 2` Quadratic Non-Vacuity and Safeguard Witnesses -/

section Witnesses

private lemma finTwo_coordGrad_red (p : Fin 2 → ℝ) :
    AdjointSensitivity.coordGrad
      (fun u' : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (u' 0 + 2) ^ 2 + 2 * (u' 0 + u' 1 - 1) ^ 2 + (1 / 2 : ℝ) * (u' 0) ^ 2) p =
      ![6 * p 0 + 4 * p 1 - 2, 4 * p 0 + 4 * p 1 - 4] := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  let f : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (6 * p 0 + 4 * p 1 - 2) • proj0 + (4 * p 0 + 4 * p 1 - 4) • proj1
  have hp0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 0) proj0 p := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 1) proj1 p := proj1.hasFDerivAt
  have ht1 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (u' 0 + 2) ^ 2)
      ((p 0 + 2) • proj0) p := by
    have hsq := (hp0.add_const (2 : ℝ)).pow 2
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, proj0, smul_eq_mul]
    ring
  have ht2 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ 2 * (u' 0 + u' 1 - 1) ^ 2)
      ((4 * (p 0 + p 1 - 1)) • (proj0 + proj1)) p := by
    have hsq := ((hp0.fun_add hp1).sub_const (1 : ℝ)).pow 2
    convert hsq.const_mul (2 : ℝ) using 1
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      proj0, proj1, smul_eq_mul]
    ring
  have ht3 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (u' 0) ^ 2) ((p 0) • proj0) p := by
    have hsq := hp0.pow 2
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, proj0, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun u' : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (u' 0 + 2) ^ 2 + 2 * (u' 0 + u' 1 - 1) ^ 2 + (1 / 2 : ℝ) * (u' 0) ^ 2)
      f p := by
    convert (ht1.fun_add ht2).fun_add ht3 using 1
    ext v
    simp only [f, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      proj0, proj1, smul_eq_mul]
    ring
  ext i
  rw [AdjointSensitivity.coordGrad_apply, hsum.fderiv]
  fin_cases i <;> simp [f, proj0, proj1]

private lemma differentiable_finTwoObj :
    Differentiable ℝ (Function.uncurry fun (x p : Fin 2 → ℝ) ↦
      (1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0) ^ 2) := by
  let projX0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let projX1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let projP0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hx0 : Differentiable ℝ projX0 := projX0.differentiable
  have hx1 : Differentiable ℝ projX1 := projX1.differentiable
  have hp0 : Differentiable ℝ projP0 := projP0.differentiable
  exact (((hx0.add_const (2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).fun_add
    (((hx1.sub_const (1 : ℝ)).pow 2).const_mul (2 : ℝ)) |>.fun_add
    ((hp0.pow 2).const_mul (1 / 2 : ℝ))

private lemma differentiable_finTwoStateEq :
    Differentiable ℝ (Function.uncurry fun (x p : Fin 2 → ℝ) ↦ ![x 0 - p 0, x 1 - x 0 - p 1]) := by
  let projX0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let projX1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let projP0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let projP1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  refine differentiable_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact projX0.differentiable.fun_sub projP0.differentiable
  · exact (projX1.differentiable.fun_sub projX0.differentiable).fun_sub projP1.differentiable

private lemma differentiable_finTwoStateMap :
    Differentiable ℝ (fun p : Fin 2 → ℝ ↦ ![p 0, p 0 + p 1]) := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  refine differentiable_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact proj0.differentiable
  · exact proj0.differentiable.fun_add proj1.differentiable

private lemma partialJacX_finTwoStateEq_zero :
    AdjointSensitivity.partialJacX
      (fun (x p : Fin 2 → ℝ) ↦ ![x 0 - p 0, x 1 - x 0 - p 1]) 0 0 =
      Matrix.of ![![(1 : ℝ), 0], ![-1, 1]] := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hx0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0) proj0 0 := proj0.hasFDerivAt
  have hx1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1 - x' 0) (proj1 - proj0) 0 := by
    convert proj1.hasFDerivAt.fun_sub proj0.hasFDerivAt using 1
    rfl
  have hrow0 : (fun x' : Fin 2 → ℝ ↦
      ![x' 0 - (0 : Fin 2 → ℝ) 0, x' 1 - x' 0 - (0 : Fin 2 → ℝ) 1] 0) = fun x' ↦ x' 0 := by
    ext x'; simp
  have hrow1 : (fun x' : Fin 2 → ℝ ↦
      ![x' 0 - (0 : Fin 2 → ℝ) 0, x' 1 - x' 0 - (0 : Fin 2 → ℝ) 1] 1) =
      fun x' ↦ x' 1 - x' 0 := by
    ext x'; simp
  ext i j
  rw [AdjointSensitivity.partialJacX_apply, Matrix.of_apply]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [hrow0, hx0.fderiv]
    fin_cases j <;> simp [proj0]
  · simp only [Fin.mk_one]
    rw [hrow1, hx1.fderiv]
    fin_cases j <;> simp [proj0, proj1]

private lemma partialJacU_finTwoStateEq_zero :
    AdjointSensitivity.partialJacU
      (fun (x p : Fin 2 → ℝ) ↦ ![x 0 - p 0, x 1 - x 0 - p 1]) 0 0 =
      Matrix.of ![![(-1 : ℝ), 0], ![0, -1]] := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hu0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ -u' 0) (-proj0) 0 := by
    convert proj0.hasFDerivAt.fun_neg using 1
    rfl
  have hu1 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ -u' 1) (-proj1) 0 := by
    convert proj1.hasFDerivAt.fun_neg using 1
    rfl
  have hrow0 :
      (fun u' : Fin 2 → ℝ ↦
        ![(0 : Fin 2 → ℝ) 0 - u' 0, (0 : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 0 - u' 1] 0) =
        fun u' ↦ -u' 0 := by
    ext u'; simp
  have hrow1 :
      (fun u' : Fin 2 → ℝ ↦
        ![(0 : Fin 2 → ℝ) 0 - u' 0, (0 : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 0 - u' 1] 1) =
        fun u' ↦ -u' 1 := by
    ext u'; simp
  ext i j
  rw [AdjointSensitivity.partialJacU_apply, Matrix.of_apply]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [hrow0, hu0.fderiv]
    fin_cases j <;> simp [proj0]
  · simp only [Fin.mk_one]
    rw [hrow1, hu1.fderiv]
    fin_cases j <;> simp [proj1]

private lemma partialGradX_finTwoObj_zero :
    AdjointSensitivity.partialGradX
      (fun (x p : Fin 2 → ℝ) ↦
        (1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0) ^ 2) 0 0 =
      ![2, -4] := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0) proj0 0 := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 1) proj1 0 := proj1.hasFDerivAt
  have hx0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (x' 0 + 2) ^ 2)
      ((2 : ℝ) • proj0) 0 := by
    have hsq := (hp0.add_const (2 : ℝ)).pow 2
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [proj0]
    ring
  have hx1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ 2 * (x' 1 - 1) ^ 2) ((-4 : ℝ) • proj1) 0 := by
    have hsq := (hp1.sub_const (1 : ℝ)).pow 2
    convert hsq.const_mul (2 : ℝ) using 1
    ext v
    simp [proj1]
    ring
  have hsum : HasFDerivAt
      (fun x' : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (x' 0 + 2) ^ 2 + 2 * (x' 1 - 1) ^ 2 + (1 / 2 : ℝ) * ((0 : Fin 2 → ℝ) 0) ^ 2)
      ((2 : ℝ) • proj0 + (-4 : ℝ) • proj1) 0 :=
    (hx0.fun_add hx1).add_const ((1 / 2 : ℝ) * ((0 : Fin 2 → ℝ) 0) ^ 2)
  ext i
  rw [AdjointSensitivity.partialGradX_apply, hsum.fderiv]
  fin_cases i <;> simp [proj0, proj1]

private lemma partialGradU_finTwoObj_zero :
    AdjointSensitivity.partialGradU
      (fun (x p : Fin 2 → ℝ) ↦
        (1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0) ^ 2) 0 0 = 0 := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  have hp0 : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 0) proj0 0 := proj0.hasFDerivAt
  have hu : HasFDerivAt
      (fun u' : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * ((0 : Fin 2 → ℝ) 0 + 2) ^ 2 + 2 * ((0 : Fin 2 → ℝ) 1 - 1) ^ 2 +
          (1 / 2 : ℝ) * (u' 0) ^ 2)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have hsq := (hp0.pow 2).const_mul (1 / 2 : ℝ)
    convert hsq.const_add
      ((1 / 2 : ℝ) * ((0 : Fin 2 → ℝ) 0 + 2) ^ 2 + 2 * ((0 : Fin 2 → ℝ) 1 - 1) ^ 2) using 1
    ext v
    simp [proj0]
  ext i
  rw [AdjointSensitivity.partialGradU_apply, hu.fderiv]
  simp

/-- **Concrete `Fin 2` quadratic witness**: on the coupled 2-step constrained quadratic problem
`F(x, p) = (x₀ - p₀, x₁ - x₀ - p₁)` with `J(x, p) = ½(x₀ + 2)² + 2(x₁ - 1)² + ½ p₀²`,
nontrivial L-BFGS history `pairs = [(![2, 0], ![1, 1])]`, and adjoint multiplier `λ = ![2, 4]`:
1. `AdjointSensitivity.IsFirstOrderAdjoint J F 0 0 lam` holds with reduced gradient
   `g = ![-2, -4]` and L-BFGS search direction `d = adjointLbfgsDir pairs g = ![2, 2]`;
2. `α = 1 / 6` satisfies `IsAdjointWolfeStep Jred 0 d (1 / 4) (1 / 2) (1 / 6)` and achieves strict
   decrease `Jred ((1 / 6) • d) = 3 < 4 = Jred 0`;
3. `curvature_pos_of_isAdjointWolfeStep` yields `y ⬝ᵥ s = 2 > 0`;
4. `safeLbfgsPushPair 2 s y pairs` accepts `(s, y)` while preserving positive curvature, whereas a
   projected bad pair `(![1, 0], ![-1, 1])` with `y_bad ⬝ᵥ s_bad = -1 ≤ 0` triggers the Section 6.3
   memory reset `safeLbfgsPushPair 2 (![1, 0]) (![-1, 1]) pairs = []`. -/
theorem exists_finTwo_adjointLbfgs_wolfe_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x p ↦ ![x 0 - p 0, x 1 - x 0 - p 1]
    let xMap : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ![p 0, p 0 + p 1]
    let J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x p ↦
      (1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0) ^ 2
    let Jred : (Fin 2 → ℝ) → ℝ := fun u' ↦ J (xMap u') u'
    let p : Fin 2 → ℝ := 0
    let lam : Fin 2 → ℝ := ![2, 4]
    let g : Fin 2 → ℝ := (AdjointSensitivity.partialJacU F 0 p)ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradU J 0 p
    let pairs : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := [(![2, 0], ![1, 1])]
    let d : Fin 2 → ℝ := adjointLbfgsDir pairs g
    let α : ℝ := 1 / 6
    let s : Fin 2 → ℝ := α • d
    let y : Fin 2 → ℝ := AdjointSensitivity.coordGrad Jred (p + s) -
      AdjointSensitivity.coordGrad Jred p
    AdjointSensitivity.IsFirstOrderAdjoint J F 0 p lam ∧
      g = ![-2, -4] ∧
      d = ![2, 2] ∧
      IsAdjointWolfeStep Jred p d (1 / 4) (1 / 2) α ∧
      Jred (p + α • d) < Jred p ∧
      0 < y ⬝ᵥ s ∧
      y ⬝ᵥ s = 2 ∧
      safeLbfgsPushPair 2 s y pairs = (s, y) :: pairs ∧
      (∀ q ∈ safeLbfgsPushPair 2 s y pairs, 0 < q.2 ⬝ᵥ q.1) ∧
      safeLbfgsPushPair 2 (![1, 0]) (![-1, 1]) pairs = [] ∧
      (∀ q ∈ safeLbfgsPushPair 2 (![1, 0]) (![-1, 1]) pairs, 0 < q.2 ⬝ᵥ q.1) := by
  intro F xMap J Jred p lam g pairs d α s y
  have hlam : AdjointSensitivity.IsFirstOrderAdjoint J F 0 p lam := by
    rw [AdjointSensitivity.isFirstOrderAdjoint_iff]
    change (AdjointSensitivity.partialJacX F 0 0)ᵀ *ᵥ lam = -AdjointSensitivity.partialGradX J 0 0
    rw [partialJacX_finTwoStateEq_zero, partialGradX_finTwoObj_zero]
    ext i
    fin_cases i <;> simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hg_eq : g = ![-2, -4] := by
    change (AdjointSensitivity.partialJacU F 0 0)ᵀ *ᵥ lam + AdjointSensitivity.partialGradU J 0 0 =
      ![-2, -4]
    rw [partialJacU_finTwoStateEq_zero, partialGradU_finTwoObj_zero]
    ext i
    fin_cases i <;> simp [lam]
  have hcurv : ∀ q ∈ pairs, 0 < q.2 ⬝ᵥ q.1 := by
    intro q hq
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hd_eq : d = ![2, 2] := by
    dsimp only [d]
    rw [hg_eq, adjointLbfgsDir_eq_twoLoop]
    ext i
    fin_cases i <;>
      simp [pairs, Optimization.lbfgsTwoLoop_cons, Optimization.lbfgsTwoLoop_nil,
        Optimization.lbfgsScaleGamma_cons, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hJred_eq : Jred = fun u' : Fin 2 → ℝ ↦
      (1 / 2 : ℝ) * (u' 0 + 2) ^ 2 + 2 * (u' 0 + u' 1 - 1) ^ 2 + (1 / 2 : ℝ) * (u' 0) ^ 2 := by
    ext u'
    simp [Jred, J, xMap]
  have hJred_diff : Differentiable ℝ Jred :=
    differentiable_finTwoObj.comp (differentiable_finTwoStateMap.prodMk differentiable_id)
  have hgrad0 : AdjointSensitivity.coordGrad Jred p = ![-2, -4] := by
    rw [hJred_eq, finTwo_coordGrad_red]
    ext i
    fin_cases i <;> simp [p]
  have hgrad_next : AdjointSensitivity.coordGrad Jred (p + α • d) = ![4 / 3, -4 / 3] := by
    rw [hJred_eq, finTwo_coordGrad_red]
    ext i
    fin_cases i <;> simp [p, α, hd_eq] <;> norm_num
  have hwolfe : IsAdjointWolfeStep Jred p d (1 / 4) (1 / 2) α := by
    rw [isAdjointWolfeStep_iff_grad (hJred_diff p) (hJred_diff (p + α • d)),
      hgrad0, hgrad_next, hd_eq]
    refine ⟨by norm_num [α], ?_, ?_⟩
    · norm_num [hJred_eq, p, α, dotProduct, Fin.sum_univ_two]
    · norm_num [dotProduct, Fin.sum_univ_two]
  have hdec : Jred (p + α • d) < Jred p := by
    norm_num [hJred_eq, p, α, hd_eq]
  have hdesc : AdjointSensitivity.coordGrad Jred p ⬝ᵥ d < 0 := by
    rw [hgrad0, hd_eq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hy_pos : 0 < y ⬝ᵥ s :=
    curvature_pos_of_isAdjointWolfeStep (hJred_diff p) (hJred_diff (p + α • d))
      hwolfe hdesc (by norm_num)
  have hy_val : y ⬝ᵥ s = 2 := by
    dsimp only [y, s]
    rw [hgrad0, hgrad_next, hd_eq]
    norm_num [α, dotProduct, Fin.sum_univ_two]
  have hpush_acc : safeLbfgsPushPair 2 s y pairs = (s, y) :: pairs := by
    rw [safeLbfgsPushPair_of_pos 2 pairs hy_pos, Optimization.lbfgsPushPair_def]
    simp [pairs]
  have hbad_nonpos : (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] ≤ 0 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hpush_rst : safeLbfgsPushPair 2 (![1, 0]) (![-1, 1]) pairs = [] :=
    safeLbfgsPushPair_of_nonpos 2 pairs hbad_nonpos
  exact ⟨hlam, hg_eq, hd_eq, hwolfe, hdec, hy_pos, hy_val, hpush_acc,
    forall_curv_safeLbfgsPushPair 2 s y hcurv, hpush_rst,
    forall_curv_safeLbfgsPushPair 2 (![1, 0]) (![-1, 1]) hcurv⟩

/-- Joint non-vacuity check: instantiates `DiscreteAdjoint.adjointLbfgsStep_descent_and_wolfe`
directly on the `Fin 2` quadratic constrained-optimization problem. -/
theorem exists_finTwo_adjointLbfgsStep_descent_and_wolfe :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x p ↦ ![x 0 - p 0, x 1 - x 0 - p 1]
    let xMap : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ![p 0, p 0 + p 1]
    let J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x p ↦
      (1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2 * (x 1 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0) ^ 2
    let Jred : (Fin 2 → ℝ) → ℝ := fun u' ↦ J (xMap u') u'
    let lam : Fin 2 → ℝ := ![2, 4]
    let g : Fin 2 → ℝ := (AdjointSensitivity.partialJacU F 0 0)ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradU J 0 0
    let pairs : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := [(![2, 0], ![1, 1])]
    let d : Fin 2 → ℝ := adjointLbfgsDir pairs g
    g ⬝ᵥ d < 0 ∧
      ∃ α > 0,
        let s : Fin 2 → ℝ := α • d
        let y : Fin 2 → ℝ := AdjointSensitivity.coordGrad Jred (0 + α • d) -
          AdjointSensitivity.coordGrad Jred 0
        IsAdjointWolfeStep Jred 0 d (1 / 4) (1 / 2) α ∧
        Jred (0 + α • d) < Jred 0 ∧
        0 < y ⬝ᵥ s ∧
        safeLbfgsPushPair 2 s y pairs = Optimization.lbfgsPushPair 2 s y pairs ∧
        (∀ q ∈ safeLbfgsPushPair 2 s y pairs, 0 < q.2 ⬝ᵥ q.1) ∧
        (safeLbfgsPushPair 2 s y pairs).length ≤ 2 := by
  intro F xMap J Jred lam g pairs d
  have hF_ev : ∀ᶠ u' in 𝓝 (0 : Fin 2 → ℝ), F (xMap u') u' = 0 :=
    Eventually.of_forall fun u' ↦ by
      ext i
      fin_cases i <;> simp [F, xMap]
  have hlam : AdjointSensitivity.IsFirstOrderAdjoint J F 0 0 lam := by
    rw [AdjointSensitivity.isFirstOrderAdjoint_iff, partialJacX_finTwoStateEq_zero,
      partialGradX_finTwoObj_zero]
    ext i
    fin_cases i <;> simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hg_ne : g ≠ 0 := by
    intro h0
    have hc := congr_fun h0 0
    dsimp only [g] at hc
    rw [partialJacU_finTwoStateEq_zero, partialGradU_finTwoObj_zero] at hc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply,
      lam] at hc
    norm_num at hc
  have hcurv : ∀ q ∈ pairs, 0 < q.2 ⬝ᵥ q.1 := by
    intro q hq
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hbdd : BddBelow (lineSearchSlice Jred 0 d '' Set.Ici 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [lineSearchSlice_apply]
    dsimp only [Jred, J]
    positivity
  have hx0 : xMap 0 = 0 := by
    ext i
    fin_cases i <;> simp [xMap]
  exact adjointLbfgsStep_descent_and_wolfe (M := 2) hx0 hF_ev differentiable_finTwoObj
    (differentiable_finTwoStateEq (0, 0)) differentiable_finTwoStateMap hlam hg_ne hcurv hbdd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Negative non-tautology witness: on the `Fin 2` quadratic problem, taking the overly large
unit step `α = 1` violates the Armijo condition (increasing `Jred` from `4` to `28`), so
`¬ IsAdjointWolfeStep Jred 0 ![2, 2] (1 / 4) (1 / 2) 1`. -/
theorem not_isAdjointWolfeStep_finTwo_unit_step :
    ¬ IsAdjointWolfeStep
      (fun u' : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (u' 0 + 2) ^ 2 + 2 * (u' 0 + u' 1 - 1) ^ 2 + (1 / 2 : ℝ) * (u' 0) ^ 2)
      0 ![2, 2] (1 / 4) (1 / 2) 1 := by
  let Jred : (Fin 2 → ℝ) → ℝ := fun u' ↦
    (1 / 2 : ℝ) * (u' 0 + 2) ^ 2 + 2 * (u' 0 + u' 1 - 1) ^ 2 + (1 / 2 : ℝ) * (u' 0) ^ 2
  have hJred_diff : Differentiable ℝ Jred :=
    differentiable_finTwoObj.comp (differentiable_finTwoStateMap.prodMk differentiable_id)
  rw [isAdjointWolfeStep_iff_grad (hJred_diff 0) (hJred_diff (0 + (1 : ℝ) • ![2, 2])),
    finTwo_coordGrad_red]
  intro ⟨_, harm, _⟩
  norm_num [Jred, dotProduct, Fin.sum_univ_two] at harm

end Witnesses

end DiscreteAdjoint

end Papers.arxiv_2610_04789
