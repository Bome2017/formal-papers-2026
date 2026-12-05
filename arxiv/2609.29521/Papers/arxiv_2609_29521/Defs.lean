/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Envelopt Problem Formulation and Stationarity Notions

Core problem definition `Problem` (`minimize f(x) + h(F(x)) subject to c(x) ∈ C`), first-order
differential operators (`gradF`, `adjF`, `adjC`), feasibility, exact KKT stationarity, asymptotic
KKT (AKKT) stationarity, and `ε`-KKT stationarity for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §§1–2).

## Main declarations

* `Papers.arxiv_2609_29521.Problem`: constrained convex composite optimization problem on
  finite-dimensional real inner product spaces `(X, Y, Z)` with `C¹` mappings `f, F, c`, proper
  lower semicontinuous convex `h`, and nonempty closed convex `C`.
* `Papers.arxiv_2609_29521.Problem.compositeObj`: extended-real objective
  `f(x) + h(F(x)) + χ(c(x) | C)`.
* `Papers.arxiv_2609_29521.Problem.gradF`, `Problem.adjF`, `Problem.adjC`: Hilbert gradient
  `∇f(x)` and adjoint Jacobian actions `∇F(x) y`, `∇c(x) z`.
* `Papers.arxiv_2609_29521.Problem.IsFeasible`, `Problem.IsKKT`,
  `Problem.IsAsymptoticKKT`, `Problem.IsEpsKKT`: feasibility, KKT, AKKT, and `ε`-KKT conditions.

## Source correspondence

* `envelopt.tex`: `\eqref{eq:constrained-convex-composite}`,
  `\eqref{eq:KKT}`, `\eqref{eq:def-AKKT}`, `\eqref{eq:approxKKT}`.

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_29521

section ProblemDef

/-- A constrained convex composite optimization problem
`minimize f(x) + h(F(x)) subject to c(x) ∈ C` over finite-dimensional real inner product spaces
`X`, `Y`, `Z`, where `f : X → ℝ`, `F : X → Y`, `c : X → Z` are `C¹`, `h : Y → EReal` is proper,
lower semicontinuous, and convex, and `C : Set Z` is nonempty, closed, and convex. -/
@[ext]
structure Problem (X Y Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] where
  /-- Smooth objective term `f`. -/
  f : X → ℝ
  /-- Smooth inner mapping `F` composed with `h`. -/
  F : X → Y
  /-- Smooth hard-constraint mapping `c`. -/
  c : X → Z
  /-- Proper, lsc, convex extended-real regularizer `h`. -/
  h : Y → EReal
  /-- Hard constraint set `C`. -/
  C : Set Z
  /-- `C¹` regularity of `f`. -/
  contDiff_f : ContDiff ℝ 1 f
  /-- `C¹` regularity of `F`. -/
  contDiff_F : ContDiff ℝ 1 F
  /-- `C¹` regularity of `c`. -/
  contDiff_c : ContDiff ℝ 1 c
  /-- Properness of `h`. -/
  isProper_h : TauCeti.IsProper h
  /-- Lower semicontinuity of `h`. -/
  lsc_h : LowerSemicontinuous h
  /-- Convexity of the real epigraph of `h`. -/
  convex_h : Convex ℝ {p : Y × ℝ | h p.1 ≤ p.2}
  /-- Nonemptiness of `C`. -/
  nonempty_C : C.Nonempty
  /-- Closedness of `C`. -/
  isClosed_C : IsClosed C
  /-- Convexity of `C`. -/
  convex_C : Convex ℝ C

end ProblemDef

end Papers.arxiv_2609_29521

end

end

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section DefinitionsAndAPI

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The extended-real composite objective `x ↦ (P.f x : EReal) + P.h (P.F x) + ι_C (P.c x)`. -/
def Problem.compositeObj (P : Problem X Y Z) (x : X) : EReal :=
  (P.f x : EReal) + P.h (P.F x) + TauCeti.erealIndicator P.C (P.c x)

/-- Definitional formula for `Problem.compositeObj`. -/
theorem Problem.compositeObj_def (P : Problem X Y Z) (x : X) :
    P.compositeObj x = (P.f x : EReal) + P.h (P.F x) + TauCeti.erealIndicator P.C (P.c x) := (rfl)

/-- The Hilbert-space gradient of `P.f` at `x`. -/
def Problem.gradF (P : Problem X Y Z) (x : X) : X :=
  gradient P.f x

/-- Definitional formula for `Problem.gradF`. -/
theorem Problem.gradF_def (P : Problem X Y Z) (x : X) :
    P.gradF x = gradient P.f x := (rfl)

/-- The gradient-vector product `∇F(x) v := (fderiv ℝ P.F x).adjoint v`. -/
def Problem.adjF (P : Problem X Y Z) (x : X) : Y →L[ℝ] X :=
  (fderiv ℝ P.F x).adjoint

/-- Definitional formula for `Problem.adjF`. -/
theorem Problem.adjF_def (P : Problem X Y Z) (x : X) :
    P.adjF x = (fderiv ℝ P.F x).adjoint := (rfl)

/-- The gradient-vector product `∇c(x) z := (fderiv ℝ P.c x).adjoint z`. -/
def Problem.adjC (P : Problem X Y Z) (x : X) : Z →L[ℝ] X :=
  (fderiv ℝ P.c x).adjoint

/-- Definitional formula for `Problem.adjC`. -/
theorem Problem.adjC_def (P : Problem X Y Z) (x : X) :
    P.adjC x = (fderiv ℝ P.c x).adjoint := (rfl)

/-- `Problem.gradF` realizes the Fréchet gradient of `P.f` at every `x`. -/
theorem Problem.hasGradientAt_f (P : Problem X Y Z) (x : X) :
    HasGradientAt P.f (P.gradF x) x := by
  rw [Problem.gradF_def]
  exact (P.contDiff_f.differentiable one_ne_zero x).hasGradientAt

/-- `Problem.gradF` is continuous in `x`. -/
theorem Problem.continuous_gradF (P : Problem X Y Z) : Continuous P.gradF := by
  have hf : Continuous (fun x ↦ fderiv ℝ P.f x) := P.contDiff_f.continuous_fderiv one_ne_zero
  have hcomp : P.gradF = fun x ↦ (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ P.f x) := by
    ext x; rw [Problem.gradF_def]; rfl
  rw [hcomp]
  exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp hf

/-- `x ↦ P.adjF x` is continuous in the operator norm topology. -/
theorem Problem.continuous_adjF (P : Problem X Y Z) : Continuous P.adjF := by
  have hF : Continuous (fun x ↦ fderiv ℝ P.F x) := P.contDiff_F.continuous_fderiv one_ne_zero
  have heq : P.adjF = fun x ↦ (fderiv ℝ P.F x).adjoint := funext P.adjF_def
  rw [heq]
  exact ContinuousLinearMap.adjoint.continuous.comp hF

/-- `x ↦ P.adjC x` is continuous in the operator norm topology. -/
theorem Problem.continuous_adjC (P : Problem X Y Z) : Continuous P.adjC := by
  have hc : Continuous (fun x ↦ fderiv ℝ P.c x) := P.contDiff_c.continuous_fderiv one_ne_zero
  have heq : P.adjC = fun x ↦ (fderiv ℝ P.c x).adjoint := funext P.adjC_def
  rw [heq]
  exact ContinuousLinearMap.adjoint.continuous.comp hc

/-- Chain rule for gradients along `P.F`: if `HasGradientAt φ g (P.F x)`, then
`HasGradientAt (fun z ↦ φ (P.F z)) (P.adjF x g) x`. -/
theorem Problem.hasGradientAt_comp_F (P : Problem X Y Z) {φ : Y → ℝ} {x : X} {g : Y}
    (hφ : HasGradientAt φ g (P.F x)) :
    HasGradientAt (fun z ↦ φ (P.F z)) (P.adjF x g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdF : HasFDerivAt P.F (fderiv ℝ P.F x) x :=
    (P.contDiff_F.differentiable one_ne_zero x).hasFDerivAt
  have hcomp := (hφ.hasFDerivAt).comp x hdF
  have heq : (InnerProductSpace.toDual ℝ Y g).comp (fderiv ℝ P.F x) =
      InnerProductSpace.toDual ℝ X (P.adjF x g) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, Problem.adjF_def,
      ← ContinuousLinearMap.adjoint_inner_left]
  exact heq ▸ hcomp

/-- Chain rule for gradients along `P.c`: if `HasGradientAt φ g (P.c x)`, then
`HasGradientAt (fun z ↦ φ (P.c z)) (P.adjC x g) x`. -/
theorem Problem.hasGradientAt_comp_c (P : Problem X Y Z) {φ : Z → ℝ} {x : X} {g : Z}
    (hφ : HasGradientAt φ g (P.c x)) :
    HasGradientAt (fun z ↦ φ (P.c z)) (P.adjC x g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdc : HasFDerivAt P.c (fderiv ℝ P.c x) x :=
    (P.contDiff_c.differentiable one_ne_zero x).hasFDerivAt
  have hcomp := (hφ.hasFDerivAt).comp x hdc
  have heq : (InnerProductSpace.toDual ℝ Z g).comp (fderiv ℝ P.c x) =
      InnerProductSpace.toDual ℝ X (P.adjC x g) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, Problem.adjC_def,
      ← ContinuousLinearMap.adjoint_inner_left]
  exact heq ▸ hcomp

/-- Adjoint evaluation with inner product: `⟪P.adjF x y, v⟫ = ⟪y, fderiv ℝ P.F x v⟫`. -/
theorem Problem.inner_adjF_left (P : Problem X Y Z) (x : X) (y : Y) (v : X) :
    ⟪P.adjF x y, v⟫ = ⟪y, fderiv ℝ P.F x v⟫ := by
  rw [Problem.adjF_def, real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Adjoint evaluation with inner product: `⟪P.adjC x z, v⟫ = ⟪z, fderiv ℝ P.c x v⟫`. -/
theorem Problem.inner_adjC_left (P : Problem X Y Z) (x : X) (z : Z) (v : X) :
    ⟪P.adjC x z, v⟫ = ⟪z, fderiv ℝ P.c x v⟫ := by
  rw [Problem.adjC_def, real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Feasibility of `x` for `P`: `P.h (P.F x) ≠ ⊤` and `P.c x ∈ P.C`. -/
def Problem.IsFeasible (P : Problem X Y Z) (x : X) : Prop :=
  P.h (P.F x) ≠ ⊤ ∧ P.c x ∈ P.C

/-- Definitional characterization of `Problem.IsFeasible`. -/
theorem Problem.isFeasible_def (P : Problem X Y Z) (x : X) :
    P.IsFeasible x ↔ P.h (P.F x) ≠ ⊤ ∧ P.c x ∈ P.C := (Iff.rfl)

/-- Simp characterization of `Problem.IsFeasible`. -/
@[simp, grind =]
theorem Problem.isFeasible_iff (P : Problem X Y Z) {x : X} :
    P.IsFeasible x ↔ P.h (P.F x) ≠ ⊤ ∧ P.c x ∈ P.C := (Iff.rfl)

/-- Exact Karush–Kuhn–Tucker (KKT) stationarity of `x` for `P`. -/
def Problem.IsKKT (P : Problem X Y Z) (x : X) : Prop :=
  P.IsFeasible x ∧ ∃ (y : Y) (z : Z),
    y ∈ TauCeti.subdifferential (innerₗ Y) P.h (P.F x) ∧
    z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
    P.gradF x + P.adjF x y + P.adjC x z = 0

/-- Definitional characterization of `Problem.IsKKT`. -/
theorem Problem.isKKT_def (P : Problem X Y Z) (x : X) :
    P.IsKKT x ↔ P.IsFeasible x ∧ ∃ (y : Y) (z : Z),
      y ∈ TauCeti.subdifferential (innerₗ Y) P.h (P.F x) ∧
      z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
      P.gradF x + P.adjF x y + P.adjC x z = 0 := (Iff.rfl)

/-- Simp characterization of `Problem.IsKKT`. -/
@[simp, grind =]
theorem Problem.isKKT_iff (P : Problem X Y Z) {x : X} :
    P.IsKKT x ↔ P.IsFeasible x ∧ ∃ (y : Y) (z : Z),
      y ∈ TauCeti.subdifferential (innerₗ Y) P.h (P.F x) ∧
      z ∈ VariationalAnalysis.convexNormalCone P.C (P.c x) ∧
      P.gradF x + P.adjF x y + P.adjC x z = 0 := (Iff.rfl)

/-- Asymptotic Karush–Kuhn–Tucker (AKKT) stationarity of a feasible point `x` for `P`. -/
def Problem.IsAsymptoticKKT (P : Problem X Y Z) (x : X) : Prop :=
  P.IsFeasible x ∧ ∃ (xk : ℕ → X) (uk yk : ℕ → Y) (wk zk : ℕ → Z),
    Tendsto xk atTop (𝓝 x) ∧
    (∀ k, P.h (uk k) ≠ ⊤) ∧
    (∀ k, yk k ∈ TauCeti.subdifferential (innerₗ Y) P.h (uk k)) ∧
    (∀ k, wk k ∈ P.C) ∧
    (∀ k, zk k ∈ VariationalAnalysis.convexNormalCone P.C (wk k)) ∧
    Tendsto (fun k ↦ P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k))
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦ P.F (xk k) - uk k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ P.c (xk k) - wk k) atTop (𝓝 0)

/-- Definitional characterization of `Problem.IsAsymptoticKKT`. -/
theorem Problem.isAsymptoticKKT_def (P : Problem X Y Z) (x : X) :
    P.IsAsymptoticKKT x ↔
      P.IsFeasible x ∧ ∃ (xk : ℕ → X) (uk yk : ℕ → Y) (wk zk : ℕ → Z),
        Tendsto xk atTop (𝓝 x) ∧
        (∀ k, P.h (uk k) ≠ ⊤) ∧
        (∀ k, yk k ∈ TauCeti.subdifferential (innerₗ Y) P.h (uk k)) ∧
        (∀ k, wk k ∈ P.C) ∧
        (∀ k, zk k ∈ VariationalAnalysis.convexNormalCone P.C (wk k)) ∧
        Tendsto (fun k ↦ P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k))
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ P.F (xk k) - uk k) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ P.c (xk k) - wk k) atTop (𝓝 0) := (Iff.rfl)

/-- Approximate `ε`-KKT stationarity of `x` for `P`. -/
def Problem.IsEpsKKT (P : Problem X Y Z) (ε : ℝ) (x : X) : Prop :=
  ∃ (u y : Y) (w z : Z),
    P.h u ≠ ⊤ ∧
    y ∈ TauCeti.subdifferential (innerₗ Y) P.h u ∧
    w ∈ P.C ∧
    z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
    ‖P.gradF x + P.adjF x y + P.adjC x z‖ ≤ ε ∧
    ‖P.F x - u‖ ≤ ε ∧
    ‖P.c x - w‖ ≤ ε

/-- Definitional characterization of `Problem.IsEpsKKT`. -/
theorem Problem.isEpsKKT_def (P : Problem X Y Z) (ε : ℝ) (x : X) :
    P.IsEpsKKT ε x ↔ ∃ (u y : Y) (w z : Z),
      P.h u ≠ ⊤ ∧
      y ∈ TauCeti.subdifferential (innerₗ Y) P.h u ∧
      w ∈ P.C ∧
      z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
      ‖P.gradF x + P.adjF x y + P.adjC x z‖ ≤ ε ∧
      ‖P.F x - u‖ ≤ ε ∧
      ‖P.c x - w‖ ≤ ε := (Iff.rfl)

/-- Simp characterization of `Problem.IsEpsKKT`. -/
@[simp, grind =]
theorem Problem.isEpsKKT_iff (P : Problem X Y Z) {ε : ℝ} {x : X} :
    P.IsEpsKKT ε x ↔ ∃ (u y : Y) (w z : Z),
      P.h u ≠ ⊤ ∧
      y ∈ TauCeti.subdifferential (innerₗ Y) P.h u ∧
      w ∈ P.C ∧
      z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
      ‖P.gradF x + P.adjF x y + P.adjC x z‖ ≤ ε ∧
      ‖P.F x - u‖ ≤ ε ∧
      ‖P.c x - w‖ ≤ ε := (Iff.rfl)

/-- Every exact KKT point is `ε`-stationary for every `ε ≥ 0`. -/
theorem Problem.isEpsKKT_of_isKKT (P : Problem X Y Z) {ε : ℝ} (hε : 0 ≤ ε) {x : X}
    (hx : P.IsKKT x) : P.IsEpsKKT ε x := by
  rcases hx with ⟨⟨hF, hc⟩, y, z, hy, hz, hgrad⟩
  exact ⟨P.F x, y, P.c x, z, hF, hy, hc, hz, by simp [hgrad, hε], by simp [hε], by simp [hε]⟩

/-- Every exact KKT point is asymptotically stationary (take constant sequences). -/
theorem Problem.isAsymptoticKKT_of_isKKT (P : Problem X Y Z) {x : X} (hx : P.IsKKT x) :
    P.IsAsymptoticKKT x := by
  rw [Problem.isAsymptoticKKT_def]
  rcases hx with ⟨hfeas, y, z, hy, hz, hgrad⟩
  exact ⟨hfeas, fun _ ↦ x, fun _ ↦ P.F x, fun _ ↦ y, fun _ ↦ P.c x, fun _ ↦ z,
    tendsto_const_nhds, fun _ ↦ hfeas.1, fun _ ↦ hy, fun _ ↦ hfeas.2, fun _ ↦ hz,
    by simp [hgrad], by simp, by simp⟩

/-- Feasibility implies that the composite objective at `x` is real-valued. -/
theorem Problem.compositeObj_eq_coe_of_isFeasible (P : Problem X Y Z) {x : X}
    (hx : P.IsFeasible x) :
    P.compositeObj x = ((P.f x + (P.h (P.F x)).toReal : ℝ) : EReal) := by
  rw [Problem.compositeObj_def, TauCeti.erealIndicator_of_mem hx.2, add_zero, EReal.coe_add,
    EReal.coe_toReal hx.1 (P.isProper_h.ne_bot _)]

/-- Outside feasibility (`c x ∉ C` or `h (F x) = ⊤`), `P.compositeObj x = ⊤`. -/
theorem Problem.compositeObj_eq_top_of_not_isFeasible (P : Problem X Y Z) {x : X}
    (hx : ¬ P.IsFeasible x) : P.compositeObj x = ⊤ := by
  rw [Problem.compositeObj_def]
  by_cases hc : P.c x ∈ P.C
  · have htop : P.h (P.F x) = ⊤ := by_contra fun hne ↦ hx ⟨hne, hc⟩
    rw [TauCeti.erealIndicator_of_mem hc, add_zero, htop, EReal.coe_add_top]
  · rw [TauCeti.erealIndicator_of_notMem hc,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, P.isProper_h.ne_bot _⟩)]

end DefinitionsAndAPI

end Papers.arxiv_2609_29521

end

end
