module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Sirotenko, "On the Universality of
   Simple Trust-Region Algorithms", arXiv:2607.19647, https://arxiv.org/abs/2607.19647. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.IndefiniteSubproblem

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Algorithmic Framework, Standing Assumptions, and Well-Definedness (`arXiv:2607.19647`)

Parameterized quadratic trust-region algorithmic framework (Variant I: Basic inexact TR,
Variant II: Exact UniCAT), standing nonconvex/bounded-Hessian/convex assumptions, quadratic model
approximation bounds, Gay–Sorensen subproblem characterization, Cauchy decrease, well-definedness
and monotonicity, infinitely many successful iterations, and the successful/unsuccessful iteration
count relation.

## Main declarations

- **Standing assumptions**: `minimizerSet`, `infValue`, `NonconvexAssumptions`, `BoundedHessian`,
  `hessianSupBound`, `boundedHessian_of_nu_eq_zero`, `hasLipschitzGrad_of_boundedHessian`,
  `ConvexAssumptions`, `levelSetDistBound`, `levelSetDistBound_pos`.
- **Model, ratio, and constants**: `trModel`, `actualDecrease`, `predDecrease`, `psiGrad`,
  `acceptRatio`, `logPos`, `constCf`, `constCg`, `constAlpha`.
- **Algorithm 1 & variants**: `IsTRParameters`, `IsTRFrameworkTrajectory`, `IsBasicTRTrajectory`,
  `IsUniCATTrajectory`, `isSuccessful`, `isVerySuccessful`, `succFinset`, `unsuccFinset`.
- **Preliminaries & Section 2 results**: `model_approximation_func`, `model_approximation_grad`,
  `global_solution_subproblem_iff`, `global_solution_subproblem_univ`, `normal_cauchy_decrease`,
  `well_definedness_basic`, `well_definedness_unicat`, `infinite_successful_set_basic`,
  `infinite_successful_set_unicat`, `relation_successful_unsuccessful`.

## Source correspondence

Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"*, `arXiv:2607.19647`
(`arxiv_submission1.tex`):
- `\label{alg:abstract_tr_algorithm}`, `\label{var:variant2}`:
  `IsTRParameters`, `IsTRFrameworkTrajectory`, `IsBasicTRTrajectory`,
  `IsUniCATTrajectory`.
- `\label{ass:nonconvex_assumptions}`: `NonconvexAssumptions`.
- `\label{ass:bounded_hessian}`: `BoundedHessian`, `hessianSupBound`,
  `boundedHessian_of_nu_eq_zero`, `hasLipschitzGrad_of_boundedHessian`.
- `\label{ass:convex_assumptions}`: `ConvexAssumptions`, `levelSetDistBound`.
- `\label{lem:model_approximation}`: `model_approximation_func`, `model_approximation_grad`.
- `\label{thm:global_solution_subproblem}`: `global_solution_subproblem_iff`,
  `global_solution_subproblem_univ`.
- `\label{lem:normal_cauchy_decrease}`: `normal_cauchy_decrease`.
- `\label{lem:well-definedness}`: `well_definedness_basic`, `well_definedness_unicat`.
- `\label{thm:infinite_successful_set}`: `infinite_successful_set_basic`,
  `infinite_successful_set_unicat`.
- `\label{thm:relation_successful_unsuccessful}`: `relation_successful_unsuccessful`.

## Formalization Notes

None.
-/

public section

open Filter Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_19647

section Definitions

/-- Global minimizer set `X_★ = argmin_{x ∈ H} f x`. -/
@[expose] def minimizerSet {H : Type*} (f : H → ℝ) : Set H :=
  { x : H | IsMinOn f univ x }

theorem minimizerSet_def {H : Type*} (f : H → ℝ) :
    minimizerSet f = { x : H | IsMinOn f univ x } := rfl

@[simp, grind =]
theorem mem_minimizerSet_iff {H : Type*} {f : H → ℝ} {x : H} :
    x ∈ minimizerSet f ↔ IsMinOn f univ x := Iff.rfl

/-- Infimum value `f_★ = sInf (Set.range f)`. -/
@[expose] noncomputable def infValue {H : Type*} (f : H → ℝ) : ℝ :=
  sInf (Set.range f)

theorem infValue_def {H : Type*} (f : H → ℝ) :
    infValue f = sInf (Set.range f) := rfl

theorem infValue_le {H : Type*} {f : H → ℝ} (hf : BddBelow (Set.range f)) (x : H) :
    infValue f ≤ f x :=
  csInf_le hf (mem_range_self x)

theorem infValue_eq_of_mem_minimizerSet {H : Type*} {f : H → ℝ} {xStar : H}
    (hx : xStar ∈ minimizerSet f) : infValue f = f xStar := by
  have hle : ∀ y ∈ Set.range f, f xStar ≤ y := by
    rintro y ⟨x, rfl⟩
    exact hx (mem_univ x)
  exact le_antisymm (csInf_le ⟨f xStar, hle⟩ (mem_range_self xStar))
    (le_csInf ⟨f xStar, mem_range_self xStar⟩ hle)

theorem mem_minimizerSet_iff_eq_infValue {H : Type*} {f : H → ℝ}
    (hne : (minimizerSet f).Nonempty) {x : H} :
    x ∈ minimizerSet f ↔ f x = infValue f := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hinf := infValue_eq_of_mem_minimizerSet hxStar
  constructor
  · intro hx
    exact (infValue_eq_of_mem_minimizerSet hx).symm
  · intro hfx y _
    rw [hfx, hinf]
    exact hxStar (mem_univ y)

theorem isClosed_minimizerSet {H : Type*} [TopologicalSpace H] {f : H → ℝ} (hf : Continuous f) :
    IsClosed (minimizerSet f) := by
  have heq : minimizerSet f = ⋂ y : H, { x : H | f x ≤ f y } := by
    ext x
    simp only [mem_minimizerSet_iff, isMinOn_iff, mem_univ, forall_true_left, mem_iInter,
      mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

theorem convex_minimizerSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) : Convex ℝ (minimizerSet f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_minimizerSet_iff] at hx hy ⊢
  intro z _
  have hcv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have hxz : f x ≤ f z := hx (mem_univ z)
  have hyz : f y ≤ f z := hy (mem_univ z)
  have hsm : a • f x + b • f y ≤ a • f z + b • f z :=
    add_le_add (smul_le_smul_of_nonneg_left hxz ha) (smul_le_smul_of_nonneg_left hyz hb)
  have hrhs : a • f z + b • f z = f z := by
    simp only [smul_eq_mul]
    linear_combination f z * hab
  exact hcv.trans (hsm.trans_eq hrhs)

/-- Positive part of the natural logarithm `log_+(x) = max 0 (Real.log x)`. -/
@[expose] noncomputable def logPos (x : ℝ) : ℝ :=
  max 0 (Real.log x)

theorem logPos_def (x : ℝ) : logPos x = max 0 (Real.log x) := rfl

theorem logPos_nonneg (x : ℝ) : 0 ≤ logPos x := le_max_left _ _

theorem log_le_logPos (x : ℝ) : Real.log x ≤ logPos x := le_max_right _ _

/-- Quadratic model remainder constant `C_f = L_ν / ((1 + ν) * (2 + ν))`. -/
@[expose] noncomputable def constCf (ν Lν : ℝ) : ℝ :=
  Lν / ((1 + ν) * (2 + ν))

theorem constCf_def (ν Lν : ℝ) : constCf ν Lν = Lν / ((1 + ν) * (2 + ν)) := rfl

/-- Gradient model remainder constant `C_g = L_ν / (1 + ν)`. -/
@[expose] noncomputable def constCg (ν Lν : ℝ) : ℝ :=
  Lν / (1 + ν)

theorem constCg_def (ν Lν : ℝ) : constCg ν Lν = Lν / (1 + ν) := rfl

/-- Dual Hölder exponent `α = 1 / (1 + ν)`. -/
@[expose] noncomputable def constAlpha (ν : ℝ) : ℝ :=
  1 / (1 + ν)

theorem constAlpha_def (ν : ℝ) : constAlpha ν = 1 / (1 + ν) := rfl

/-- Parameter threshold constraints for the parameterized trust-region framework:
`ϑ ≥ 0`, `0 < η₁ ≤ η₂ < 1`, and `0 < γ₁ ≤ γ₂ < 1 ≤ γ₃`. -/
@[expose] def IsTRParameters (ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ) : Prop :=
  0 ≤ ϑ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 1 ≤ γ₃

theorem isTRParameters_def (ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ) :
    IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃ =
      (0 ≤ ϑ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 1 ≤ γ₃) := rfl

@[simp, grind =]
theorem isTRParameters_iff (ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ) :
    IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃ ↔
      0 ≤ ϑ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ < 1 ∧ 1 ≤ γ₃ := Iff.rfl

end Definitions

section HilbertDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing assumptions for the nonconvex regime: `f` is twice continuously differentiable,
bounded below with a nonempty global minimizer set, and `∇² f` is globally `(L_ν, ν)`-Hölder
continuous with `L_ν > 0` and `ν ∈ [0, 1]`. -/
structure NonconvexAssumptions (f : H → ℝ) (ν Lν : ℝ) : Prop where
  /-- Twice continuous differentiability of the objective `f`. -/
  contDiff : ContDiff ℝ 2 f
  /-- Lower boundedness of the range of `f`. -/
  bddBelow : BddBelow (Set.range f)
  /-- Nonemptiness of the global minimizer set `minimizerSet f`. -/
  nonempty_minimizers : (minimizerSet f).Nonempty
  /-- Positivity of the Hölder constant `L_ν > 0`. -/
  Lν_pos : 0 < Lν
  /-- Nonnegativity of the Hölder exponent `ν ≥ 0`. -/
  ν_nonneg : 0 ≤ ν
  /-- Upper bound `ν ≤ 1` on the Hölder exponent. -/
  ν_le_one : ν ≤ 1
  /-- Global `(L_ν, ν)`-Hölder continuity of `gradHessian f`. -/
  hessian_holder :
    ∀ x y : H, ‖gradHessian f x - gradHessian f y‖ ≤ Lν * ‖x - y‖ ^ ν

theorem NonconvexAssumptions.one_add_nu_pos {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : 0 < 1 + ν := by
  linarith [h.ν_nonneg]

theorem NonconvexAssumptions.two_add_nu_pos {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : 0 < 2 + ν := by
  linarith [h.ν_nonneg]

theorem NonconvexAssumptions.constCf_pos {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : 0 < constCf ν Lν := by
  rw [constCf_def]
  exact div_pos h.Lν_pos (mul_pos h.one_add_nu_pos h.two_add_nu_pos)

theorem NonconvexAssumptions.constCg_pos {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : 0 < constCg ν Lν := by
  rw [constCg_def]
  exact div_pos h.Lν_pos h.one_add_nu_pos

theorem NonconvexAssumptions.constAlpha_pos {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : 0 < constAlpha ν := by
  rw [constAlpha_def]
  exact div_pos zero_lt_one h.one_add_nu_pos

theorem NonconvexAssumptions.constAlpha_le_one {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : constAlpha ν ≤ 1 := by
  rw [constAlpha_def, div_le_one h.one_add_nu_pos]
  linarith [h.ν_nonneg]

theorem NonconvexAssumptions.constAlpha_mul_one_add {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) : constAlpha ν * (1 + ν) = 1 := by
  rw [constAlpha_def]
  field_simp [h.one_add_nu_pos.ne']

theorem NonconvexAssumptions.hasGradientAt {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (x : H) :
    HasGradientAt f (gradient f x) x :=
  (h.contDiff.differentiable (by decide) x).hasGradientAt

theorem NonconvexAssumptions.hasFDerivAt_gradient {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (x : H) :
    HasFDerivAt (gradient f) (gradHessian f x) x := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (ContDiff.fderiv_right h.contDiff (m := 1) (by decide)).differentiable one_ne_zero
  exact hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfd x))

theorem NonconvexAssumptions.isSymmetric_gradHessian {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (x : H) :
    (gradHessian f x : H →ₗ[ℝ] H).IsSymmetric :=
  Optimization.isSymmetric_gradHessian (h.contDiff.contDiffAt) le_rfl

/-- Uniform boundedness of the Hessian operator norms over `H`. -/
@[expose] def BoundedHessian (f : H → ℝ) : Prop :=
  BddAbove (Set.range fun x : H ↦ ‖gradHessian f x‖)

theorem boundedHessian_def (f : H → ℝ) :
    BoundedHessian f = BddAbove (Set.range fun x : H ↦ ‖gradHessian f x‖) := rfl

@[simp, grind =]
theorem boundedHessian_iff {f : H → ℝ} :
    BoundedHessian f ↔ BddAbove (Set.range fun x : H ↦ ‖gradHessian f x‖) := Iff.rfl

/-- Supremum bound `M_H = sup_{x ∈ H} ‖∇² f x‖` of the Hessian operator norm. -/
@[expose] noncomputable def hessianSupBound (f : H → ℝ) : ℝ :=
  sSup (Set.range fun x : H ↦ ‖gradHessian f x‖)

theorem hessianSupBound_def (f : H → ℝ) :
    hessianSupBound f = sSup (Set.range fun x : H ↦ ‖gradHessian f x‖) := rfl

theorem hessianSupBound_nonneg {f : H → ℝ} (hf : BoundedHessian f) :
    0 ≤ hessianSupBound f :=
  (norm_nonneg (gradHessian f 0)).trans (le_csSup hf (mem_range_self 0))

theorem norm_gradHessian_le_hessianSupBound {f : H → ℝ} (hf : BoundedHessian f) (x : H) :
    ‖gradHessian f x‖ ≤ hessianSupBound f :=
  le_csSup hf (mem_range_self x)

/-- If `NonconvexAssumptions` holds with Hölder exponent `ν = 0`, then `BoundedHessian` holds
automatically on any real Hilbert space. -/
theorem boundedHessian_of_nu_eq_zero {f : H → ℝ} {L₀ : ℝ}
    (h : NonconvexAssumptions f 0 L₀) : BoundedHessian f := by
  refine ⟨‖gradHessian f 0‖ + L₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hh := h.hessian_holder x 0
  rw [Real.rpow_zero, mul_one] at hh
  have htr : ‖gradHessian f x‖ ≤ ‖gradHessian f x - gradHessian f 0‖ + ‖gradHessian f 0‖ :=
    norm_le_norm_sub_add (gradHessian f x) (gradHessian f 0)
  linarith

/-- Under `ContDiff ℝ 2 f` and `BoundedHessian f`, `gradient f` is globally `M_H`-Lipschitz, so
`TauCeti.HasLipschitzGrad (hessianSupBound f) f (gradient f)` holds. -/
theorem hasLipschitzGrad_of_boundedHessian {f : H → ℝ}
    (hC2 : ContDiff ℝ 2 f) (hbdd : BoundedHessian f) :
    TauCeti.HasLipschitzGrad (hessianSupBound f) f (gradient f) := by
  have hdiff_grad : Differentiable ℝ (gradient f) := by
    intro x
    have hfd : Differentiable ℝ (fderiv ℝ f) :=
      (ContDiff.fderiv_right hC2 (m := 1) (by decide)).differentiable one_ne_zero
    exact differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfd x)
  have hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ hessianSupBound f * ‖x - y‖ := by
    intro x y
    have hbound : ∀ z ∈ univ, ‖fderiv ℝ (gradient f) z‖ ≤ hessianSupBound f := by
      intro z _
      exact norm_gradHessian_le_hessianSupBound hbdd z
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff_grad z) hbound (mem_univ y) (mem_univ x)
  refine ⟨hessianSupBound_nonneg hbdd, fun x ↦ ?_, hlip⟩
  exact (hC2.differentiable (by decide) x).hasGradientAt.hasFDerivAt

/-- Standing assumptions for the convex regime: `NonconvexAssumptions` together with convexity of
`f` and finiteness of `D = sup { dist(x, X_★) : f x ≤ f x₀ }`. -/
structure ConvexAssumptions (f : H → ℝ) (x₀ : H) (ν Lν : ℝ) : Prop where
  /-- Underlying twice-differentiable Hölder-Hessian assumptions. -/
  nonconvex : NonconvexAssumptions f ν Lν
  /-- Global convexity of `f` on `H`. -/
  convex : ConvexOn ℝ univ f
  /-- Boundedness above of distances from the initial sublevel set `{ x | f x ≤ f x₀ }` to
  `minimizerSet f`. -/
  bddAbove_levelDist :
    BddAbove { r : ℝ | ∃ x : H, f x ≤ f x₀ ∧ r = Metric.infDist x (minimizerSet f) }

/-- Initial level-set distance radius `D = sSup { dist(x, X_★) : f x ≤ f x₀ }`. -/
@[expose] noncomputable def levelSetDistBound (f : H → ℝ) (x₀ : H) : ℝ :=
  sSup { r : ℝ | ∃ x : H, f x ≤ f x₀ ∧ r = Metric.infDist x (minimizerSet f) }

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem levelSetDistBound_def (f : H → ℝ) (x₀ : H) :
    levelSetDistBound f x₀ =
      sSup { r : ℝ | ∃ x : H, f x ≤ f x₀ ∧ r = Metric.infDist x (minimizerSet f) } := rfl

/-- Distance from any point in `{ x | f x ≤ f x₀ }` to `minimizerSet f` is bounded by
`levelSetDistBound f x₀`. -/
theorem infDist_minimizerSet_le_levelSetDistBound {f : H → ℝ} {x₀ : H} {ν Lν : ℝ}
    (h : ConvexAssumptions f x₀ ν Lν) {x : H} (hx : f x ≤ f x₀) :
    Metric.infDist x (minimizerSet f) ≤ levelSetDistBound f x₀ :=
  le_csSup h.bddAbove_levelDist ⟨x, hx, rfl⟩

/-- Nonnegativity of `levelSetDistBound f x₀` under `ConvexAssumptions`. -/
theorem levelSetDistBound_nonneg {f : H → ℝ} {x₀ : H} {ν Lν : ℝ}
    (h : ConvexAssumptions f x₀ ν Lν) : 0 ≤ levelSetDistBound f x₀ :=
  Metric.infDist_nonneg.trans (infDist_minimizerSet_le_levelSetDistBound h le_rfl)

/-- Strict positivity of `levelSetDistBound f x₀` whenever `infValue f < f x₀`. -/
theorem levelSetDistBound_pos {f : H → ℝ} {x₀ : H} {ν Lν : ℝ}
    (h : ConvexAssumptions f x₀ ν Lν) (hF0 : infValue f < f x₀) :
    0 < levelSetDistBound f x₀ := by
  have hcont : Continuous f := h.nonconvex.contDiff.continuous
  have hclosed : IsClosed (minimizerSet f) := isClosed_minimizerSet hcont
  have hx0_notMem : x₀ ∉ minimizerSet f := by
    intro hx0
    rw [mem_minimizerSet_iff_eq_infValue h.nonconvex.nonempty_minimizers] at hx0
    linarith
  have hne_zero : Metric.infDist x₀ (minimizerSet f) ≠ 0 := by
    intro hz
    have hcl := (Metric.mem_closure_iff_infDist_zero h.nonconvex.nonempty_minimizers).mpr hz
    rw [hclosed.closure_eq] at hcl
    exact hx0_notMem hcl
  have hpos : 0 < Metric.infDist x₀ (minimizerSet f) :=
    lt_of_le_of_ne Metric.infDist_nonneg hne_zero.symm
  exact lt_of_lt_of_le hpos (infDist_minimizerSet_le_levelSetDistBound h le_rfl)

/-- Quadratic trust-region model `m_k(s) = f x + ⟪∇ f x, s⟫ + (1 / 2) ⟪s, ∇² f x s⟫` around `x`. -/
@[expose] noncomputable def trModel (f : H → ℝ) (x s : H) : ℝ :=
  quadraticModel (f x) (gradient f x) (gradHessian f x) 0 s

theorem trModel_def (f : H → ℝ) (x s : H) :
    trModel f x s = quadraticModel (f x) (gradient f x) (gradHessian f x) 0 s := rfl

@[simp, grind =]
theorem trModel_zero (f : H → ℝ) (x : H) : trModel f x 0 = f x := by
  rw [trModel_def, quadraticModel_self]

theorem trModel_eq (f : H → ℝ) (x s : H) :
    trModel f x s = f x + ⟪gradient f x, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, gradHessian f x s⟫_ℝ := by
  rw [trModel_def, quadraticModel_def, sub_zero]

/-- Actual objective decrease `a_k(s) = f x - f (x + s)`. -/
@[expose] noncomputable def actualDecrease (f : H → ℝ) (x s : H) : ℝ :=
  f x - f (x + s)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem actualDecrease_def (f : H → ℝ) (x s : H) :
    actualDecrease f x s = f x - f (x + s) := rfl

/-- Predicted model decrease `p_k(s) = m_k(0) - m_k(s)`. -/
@[expose] noncomputable def predDecrease (f : H → ℝ) (x s : H) : ℝ :=
  trModel f x 0 - trModel f x s

theorem predDecrease_def (f : H → ℝ) (x s : H) :
    predDecrease f x s = trModel f x 0 - trModel f x s := rfl

@[simp]
theorem predDecrease_zero (f : H → ℝ) (x : H) : predDecrease f x 0 = 0 := by
  rw [predDecrease_def, sub_self]

theorem predDecrease_eq (f : H → ℝ) (x s : H) :
    predDecrease f x s = -⟪gradient f x, s⟫_ℝ - (1 / 2 : ℝ) * ⟪s, gradHessian f x s⟫_ℝ := by
  rw [predDecrease_def, trModel_zero, trModel_eq]
  ring

theorem actualDecrease_sub_predDecrease (f : H → ℝ) (x s : H) :
    actualDecrease f x s - predDecrease f x s = trModel f x s - f (x + s) := by
  rw [actualDecrease_def, predDecrease_def, trModel_zero]
  ring

/-- Minimum gradient norm along the step `ψ_k = min ‖∇ f x‖ ‖∇ f (x + s)‖`. -/
@[expose] noncomputable def psiGrad (f : H → ℝ) (x s : H) : ℝ :=
  min ‖gradient f x‖ ‖gradient f (x + s)‖

theorem psiGrad_def (f : H → ℝ) (x s : H) :
    psiGrad f x s = min ‖gradient f x‖ ‖gradient f (x + s)‖ := rfl

theorem psiGrad_nonneg (f : H → ℝ) (x s : H) : 0 ≤ psiGrad f x s :=
  le_min (norm_nonneg _) (norm_nonneg _)

theorem psiGrad_le_left (f : H → ℝ) (x s : H) : psiGrad f x s ≤ ‖gradient f x‖ :=
  min_le_left _ _

theorem psiGrad_le_right (f : H → ℝ) (x s : H) : psiGrad f x s ≤ ‖gradient f (x + s)‖ :=
  min_le_right _ _

/-- Parameterized acceptance ratio `ρ_k^ϑ`. For `ϑ = 0`, this reduces to the classical ratio
`actualDecrease f x s / predDecrease f x s`. -/
@[expose] noncomputable def acceptRatio (f : H → ℝ) (ϑ : ℝ) (x s : H) : ℝ :=
  actualDecrease f x s / (predDecrease f x s + (ϑ / 2) * psiGrad f x s * ‖s‖)

theorem acceptRatio_def (f : H → ℝ) (ϑ : ℝ) (x s : H) :
    acceptRatio f ϑ x s =
      actualDecrease f x s / (predDecrease f x s + (ϑ / 2) * psiGrad f x s * ‖s‖) := rfl

@[simp]
theorem acceptRatio_zero_theta (f : H → ℝ) (x s : H) :
    acceptRatio f 0 x s = actualDecrease f x s / predDecrease f x s := by
  rw [acceptRatio_def, zero_div, zero_mul, zero_mul, add_zero]

/-- Parameterized quadratic trust-region trajectory, including the finite stationary-point
termination branch when `gradient f (x k) = 0`. -/
structure IsTRFrameworkTrajectory (f : H → ℝ) (ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ)
    (x s : ℕ → H) (Δ : ℕ → ℝ) : Prop where
  /-- Admissibility of the algorithmic thresholds `ϑ, η₁, η₂, γ₁, γ₂, γ₃`. -/
  params : IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃
  /-- Strict positivity of the initial trust-region radius `Δ 0 > 0`. -/
  delta_zero_pos : 0 < Δ 0
  /-- Trust-region feasibility `‖s k‖ ≤ Δ k` at every iteration. -/
  step_feasible : ∀ k, ‖s k‖ ≤ Δ k
  /-- Stationary termination rule when `gradient f (x k) = 0`. -/
  terminated_branch : ∀ k, gradient f (x k) = 0 → s k = 0 ∧ x (k + 1) = x k ∧ Δ (k + 1) = Δ k
  /-- Iterate acceptance update `x (k + 1) = x k + s k` if `η₁ ≤ ρ_k^ϑ` and `x k` otherwise. -/
  iterate_update : ∀ k, gradient f (x k) ≠ 0 →
    x (k + 1) = if η₁ ≤ acceptRatio f ϑ (x k) (s k) then x k + s k else x k
  /-- Radius contraction `Δ (k + 1) ∈ [γ₁ Δ k, γ₂ Δ k]` on unsuccessful iterations. -/
  radius_unsucc : ∀ k, gradient f (x k) ≠ 0 → acceptRatio f ϑ (x k) (s k) < η₁ →
    γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k
  /-- Radius maintenance `Δ (k + 1) ∈ [γ₂ Δ k, Δ k]` on successful but not very successful steps. -/
  radius_succ_not_very : ∀ k, gradient f (x k) ≠ 0 →
    η₁ ≤ acceptRatio f ϑ (x k) (s k) → acceptRatio f ϑ (x k) (s k) < η₂ →
    γ₂ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ Δ k
  /-- Radius expansion `Δ (k + 1) ∈ [Δ k, γ₃ Δ k]` on very successful steps. -/
  radius_very_succ : ∀ k, gradient f (x k) ≠ 0 → η₂ ≤ acceptRatio f ϑ (x k) (s k) →
    Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₃ * Δ k

/-- Every radius `Δ k` along a parameterized trust-region trajectory is strictly positive. -/
theorem IsTRFrameworkTrajectory.delta_pos {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (k : ℕ) : 0 < Δ k := by
  induction k with
  | zero => exact htraj.delta_zero_pos
  | succ k ih =>
    by_cases hg : gradient f (x k) = 0
    · rw [(htraj.terminated_branch k hg).2.2]
      exact ih
    · rcases lt_or_ge (acceptRatio f ϑ (x k) (s k)) η₁ with h1 | h1
      · exact lt_of_lt_of_le (mul_pos htraj.params.2.2.2.2.1 ih)
          (htraj.radius_unsucc k hg h1).1
      · rcases lt_or_ge (acceptRatio f ϑ (x k) (s k)) η₂ with h2 | h2
        · have hγ₂ : 0 < γ₂ :=
            lt_of_lt_of_le htraj.params.2.2.2.2.1 htraj.params.2.2.2.2.2.1
          exact lt_of_lt_of_le (mul_pos hγ₂ ih) (htraj.radius_succ_not_very k hg h1 h2).1
        · exact lt_of_lt_of_le ih (htraj.radius_very_succ k hg h2).1

/-- Basic inexact trust-region trajectory (`ϑ = 0`) with relative subproblem inexactness
parameters `τ k ∈ [0, τBar)`. -/
structure IsBasicTRTrajectory (f : H → ℝ) (η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ)
    (x s : ℕ → H) (Δ τ : ℕ → ℝ) : Prop where
  /-- Underlying parameterized trust-region trajectory with `ϑ = 0`. -/
  framework : IsTRFrameworkTrajectory f 0 η₁ η₂ γ₁ γ₂ γ₃ x s Δ
  /-- Strict positivity of the uniform inexactness cap `τBar > 0`. -/
  τBar_pos : 0 < τBar
  /-- Nonnegativity `0 ≤ τ k` of the inexactness tolerance at active steps. -/
  tau_nonneg : ∀ k, gradient f (x k) ≠ 0 → 0 ≤ τ k
  /-- Strict upper bound `τ k < τBar` at active steps. -/
  tau_lt : ∀ k, gradient f (x k) ≠ 0 → τ k < τBar
  /-- Fractional optimal-model decrease `m_k(0) - m_k(s_k) ≥ (1 / (1 + τ_k)) (m_k(0) - m_k(s_k^★))`
  relative to an exact trust-region subproblem minimizer `sStar`. -/
  subproblem_inexact : ∀ k, gradient f (x k) ≠ 0 →
    ∃ sStar : H, IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧
      predDecrease f (x k) (s k) ≥ (1 / (1 + τ k)) * predDecrease f (x k) sStar

/-- Exact universal consistently adaptive trust-region (UniCAT) trajectory with `ϑ > 0` and exact
trust-region subproblem solves. -/
structure IsUniCATTrajectory (f : H → ℝ) (ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ)
    (x s : ℕ → H) (Δ : ℕ → ℝ) : Prop where
  /-- Underlying parameterized trust-region trajectory with parameter `ϑ`. -/
  framework : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ
  /-- Strict positivity of the gradient-regularized ratio weight `ϑ > 0`. -/
  ϑ_pos : 0 < ϑ
  /-- Exact global minimization of `trModel f (x k)` on `closedBall 0 (Δ k)` at active steps. -/
  subproblem_exact : ∀ k, gradient f (x k) ≠ 0 →
    IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) (s k)

/-- Successful iteration predicate `k ∈ 𝒮`: `∇ f (x k) ≠ 0` and `η₁ ≤ ρ_k^ϑ`. -/
@[expose] def isSuccessful (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) : Prop :=
  gradient f (x k) ≠ 0 ∧ η₁ ≤ acceptRatio f ϑ (x k) (s k)

theorem isSuccessful_def (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    isSuccessful f ϑ η₁ x s k =
      (gradient f (x k) ≠ 0 ∧ η₁ ≤ acceptRatio f ϑ (x k) (s k)) := rfl

@[simp, grind =]
theorem isSuccessful_iff {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k : ℕ} :
    isSuccessful f ϑ η₁ x s k ↔
      gradient f (x k) ≠ 0 ∧ η₁ ≤ acceptRatio f ϑ (x k) (s k) := Iff.rfl

/-- Very successful iteration predicate: `∇ f (x k) ≠ 0` and `η₂ ≤ ρ_k^ϑ`. -/
@[expose] def isVerySuccessful (f : H → ℝ) (ϑ η₂ : ℝ) (x s : ℕ → H) (k : ℕ) : Prop :=
  gradient f (x k) ≠ 0 ∧ η₂ ≤ acceptRatio f ϑ (x k) (s k)

theorem isVerySuccessful_def (f : H → ℝ) (ϑ η₂ : ℝ) (x s : ℕ → H) (k : ℕ) :
    isVerySuccessful f ϑ η₂ x s k =
      (gradient f (x k) ≠ 0 ∧ η₂ ≤ acceptRatio f ϑ (x k) (s k)) := rfl

@[simp, grind =]
theorem isVerySuccessful_iff {f : H → ℝ} {ϑ η₂ : ℝ} {x s : ℕ → H} {k : ℕ} :
    isVerySuccessful f ϑ η₂ x s k ↔
      gradient f (x k) ≠ 0 ∧ η₂ ≤ acceptRatio f ϑ (x k) (s k) := Iff.rfl

/-- Finite set `𝒮_{k-1} = { j < k | j ∈ 𝒮 }` of successful iterations strictly before `k`. -/
@[expose] noncomputable def succFinset (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ (fun j ↦ isSuccessful f ϑ η₁ x s j) (Classical.decPred _) (Finset.range k)

theorem succFinset_def (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    succFinset f ϑ η₁ x s k =
      @Finset.filter ℕ (fun j ↦ isSuccessful f ϑ η₁ x s j) (Classical.decPred _)
        (Finset.range k) := rfl

theorem mem_succFinset_iff {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k j : ℕ} :
    j ∈ succFinset f ϑ η₁ x s k ↔ j < k ∧ isSuccessful f ϑ η₁ x s j := by
  classical
  simp only [succFinset_def, Finset.mem_filter, Finset.mem_range]

/-- Finite set `𝒰_{k-1} = { j < k | j ∉ 𝒮 }` of unsuccessful iterations strictly before `k`. -/
@[expose] noncomputable def unsuccFinset (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ (fun j ↦ ¬ isSuccessful f ϑ η₁ x s j) (Classical.decPred _) (Finset.range k)

theorem unsuccFinset_def (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    unsuccFinset f ϑ η₁ x s k =
      @Finset.filter ℕ (fun j ↦ ¬ isSuccessful f ϑ η₁ x s j) (Classical.decPred _)
        (Finset.range k) := rfl

theorem mem_unsuccFinset_iff {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k j : ℕ} :
    j ∈ unsuccFinset f ϑ η₁ x s k ↔ j < k ∧ ¬ isSuccessful f ϑ η₁ x s j := by
  classical
  simp only [unsuccFinset_def, Finset.mem_filter, Finset.mem_range]

theorem succFinset_card_add_unsuccFinset_card (f : H → ℝ) (ϑ η₁ : ℝ) (x s : ℕ → H) (k : ℕ) :
    (succFinset f ϑ η₁ x s k).card + (unsuccFinset f ϑ η₁ x s k).card = k := by
  classical
  rw [succFinset_def, unsuccFinset_def]
  convert Finset.card_filter_add_card_filter_not (s := Finset.range k)
    (fun j ↦ isSuccessful f ϑ η₁ x s j)
  exact (Finset.card_range k).symm

theorem succFinset_mono {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k l : ℕ} (hkl : k ≤ l) :
    succFinset f ϑ η₁ x s k ⊆ succFinset f ϑ η₁ x s l := by
  intro j hj
  rw [mem_succFinset_iff] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hkl, hj.2⟩

theorem card_succFinset_succ_of_mem {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k : ℕ}
    (hk : isSuccessful f ϑ η₁ x s k) :
    (succFinset f ϑ η₁ x s (k + 1)).card = (succFinset f ϑ η₁ x s k).card + 1 := by
  classical
  have heq : succFinset f ϑ η₁ x s (k + 1) = insert k (succFinset f ϑ η₁ x s k) := by
    ext j
    rw [mem_succFinset_iff, Finset.mem_insert, mem_succFinset_iff]
    constructor
    · rintro ⟨hjk, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq_k
      · exact Or.inr ⟨hlt, hj⟩
      · exact Or.inl heq_k
    · rintro (rfl | ⟨hlt, hj⟩)
      · exact ⟨Nat.lt_succ_self _, hk⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hj⟩
  have hnot : k ∉ succFinset f ϑ η₁ x s k := by
    rw [mem_succFinset_iff]
    intro hc
    exact (lt_irrefl k) hc.1
  rw [heq, Finset.card_insert_of_notMem hnot]

theorem card_succFinset_succ_of_notMem {f : H → ℝ} {ϑ η₁ : ℝ} {x s : ℕ → H} {k : ℕ}
    (hk : ¬ isSuccessful f ϑ η₁ x s k) :
    (succFinset f ϑ η₁ x s (k + 1)).card = (succFinset f ϑ η₁ x s k).card := by
  classical
  have heq : succFinset f ϑ η₁ x s (k + 1) = succFinset f ϑ η₁ x s k := by
    ext j
    rw [mem_succFinset_iff, mem_succFinset_iff]
    constructor
    · rintro ⟨hjk, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact ⟨hlt, hj⟩
      · exact absurd hj hk
    · rintro ⟨hlt, hj⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hj⟩
  rw [heq]

end HilbertDefinitions

section SubproblemTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Gay–Sorensen Karush–Kuhn–Tucker characterization of global trust-region subproblem minimizers
for a self-adjoint operator `B : H →L[ℝ] H` and radius `Δ > 0`. -/
theorem global_solution_subproblem_iff (f₀ : ℝ) {B : H →L[ℝ] H}
    (hB : (B : H →ₗ[ℝ] H).IsSymmetric) (g : H) {Δ : ℝ} (hΔ : 0 < Δ) (sStar : H) :
    (‖sStar‖ ≤ Δ ∧ IsMinOn (quadraticModel f₀ g B 0) { s : H | ‖s‖ ≤ Δ } sStar) ↔
      ∃ lam : ℝ, IsSymmBallKKT B g Δ sStar lam :=
  isMinOn_norm_le_quadraticModel_iff_exists_isSymmBallKKT f₀ hB g hΔ sStar

/-- Any strict interior minimizer `‖sStar‖ < Δ` of `quadraticModel f₀ g B 0` on `closedBall 0 Δ`
solves the unconstrained quadratic minimization problem globally on `H`. -/
theorem global_solution_subproblem_univ (f₀ : ℝ) {B : H →L[ℝ] H}
    (hB : (B : H →ₗ[ℝ] H).IsSymmetric) {g : H} {Δ : ℝ} {sStar : H}
    (hmin : IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall 0 Δ) sStar)
    (hlt : ‖sStar‖ < Δ) :
    IsMinOn (quadraticModel f₀ g B 0) univ sStar :=
  isMinOn_univ_quadraticModel_of_isMinOn_closedBall_of_lt f₀ hB hmin hlt

end SubproblemTheorem

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Second-order Taylor remainder bound for the quadratic trust-region model under globally
`(L_ν, ν)`-Hölder continuous Hessians:
`|f (x + s) - trModel f x s| ≤ constCf ν Lν * ‖s‖ ^ (2 + ν)`. -/
theorem model_approximation_func {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (x s : H) :
    |f (x + s) - trModel f x s| ≤ constCf ν Lν * ‖s‖ ^ (2 + ν) := by
  rw [trModel_def, constCf_def]
  exact abs_sub_quadraticModel_zero_gradHessian_le_of_holder h.contDiff h.ν_nonneg
    h.hessian_holder x s

/-- First-order gradient remainder bound for the quadratic trust-region model under globally
`(L_ν, ν)`-Hölder continuous Hessians:
`‖∇ f (x + s) - ∇ f x - ∇² f x s‖ ≤ constCg ν Lν * ‖s‖ ^ (1 + ν)`. -/
theorem model_approximation_grad {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν) (x s : H) :
    ‖gradient f (x + s) - gradient f x - gradHessian f x s‖ ≤ constCg ν Lν * ‖s‖ ^ (1 + ν) := by
  rw [constCg_def]
  exact norm_grad_sub_gradHessian_le_of_holder h.contDiff h.ν_nonneg h.hessian_holder x s

/-- For any `Δ ≥ 0` and `x : H`, the Cauchy point `cauchyPoint (gradHessian f x) (gradient f x) Δ`
achieves fractional Cauchy decrease with constant `κ_C = 1 / 2 ∈ (0, 1)`. -/
theorem normal_cauchy_decrease (f : H → ℝ) (x : H) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (1 / 2 : ℝ) * ‖gradient f x‖ *
        min (‖gradient f x‖ / (1 + ‖gradHessian f x‖)) Δ ≤
      predDecrease f x (cauchyPoint (gradHessian f x) (gradient f x) Δ) := by
  rw [predDecrease_def, trModel_zero, trModel_def]
  exact sub_quadraticModel_cauchyPoint_ge (f x) (gradHessian f x) (gradient f x) hΔ

/-- Unconditional lower bound on predicted decrease at a global minimizer `sStar` of
`trModel f x` on `closedBall 0 Δ`:
`predDecrease f x sStar ≥ (1 / 2) * ‖g‖ * min (‖g‖ / (1 + ‖H‖)) Δ`. -/
theorem predDecrease_min_ge_cauchy {f : H → ℝ} {x : H} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {sStar : H} (hmin : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) sStar) :
    (1 / 2 : ℝ) * ‖gradient f x‖ *
        min (‖gradient f x‖ / (1 + ‖gradHessian f x‖)) Δ ≤
      predDecrease f x sStar := by
  have hcp_mem : cauchyPoint (gradHessian f x) (gradient f x) Δ ∈ Metric.closedBall 0 Δ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_cauchyPoint_le _ _ hΔ
  have hle : trModel f x sStar ≤ trModel f x (cauchyPoint (gradHessian f x) (gradient f x) Δ) :=
    hmin hcp_mem
  have hcd := normal_cauchy_decrease f x hΔ
  rw [predDecrease_def] at hcd ⊢
  linarith

/-- Strict positivity of predicted decrease at any nonzero gradient step solving `closedBall 0 Δ`
within factor `1 / (1 + τ)`. -/
theorem predDecrease_pos_of_inexact {f : H → ℝ} {x s sStar : H} {Δ τ : ℝ}
    (hΔ : 0 < Δ) (hg : gradient f x ≠ 0) (hτ : 0 ≤ τ)
    (hmin : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) sStar)
    (hfrac : predDecrease f x s ≥ (1 / (1 + τ)) * predDecrease f x sStar) :
    0 < predDecrease f x s := by
  have hg_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
  have hH_pos : 0 < 1 + ‖gradHessian f x‖ := by linarith [norm_nonneg (gradHessian f x)]
  have hmin_pos : 0 < min (‖gradient f x‖ / (1 + ‖gradHessian f x‖)) Δ :=
    lt_min (div_pos hg_pos hH_pos) hΔ
  have hcd_pos : 0 < predDecrease f x sStar := by
    have hcd := predDecrease_min_ge_cauchy hΔ.le hmin
    exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hg_pos) hmin_pos) hcd
  have hfac_pos : 0 < 1 / (1 + τ) := div_pos zero_lt_one (by linarith)
  exact lt_of_lt_of_le (mul_pos hfac_pos hcd_pos) hfrac

/-- Well-definedness and objective monotonicity for basic inexact trust-region trajectories:
at every step with `∇ f (x k) ≠ 0`, `predDecrease f (x k) (s k) > 0`, and `f (x (k + 1)) ≤ f (x k)`
holds unconditionally with strict decrease on successful steps. -/
theorem well_definedness_basic {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) (k : ℕ) :
    (gradient f (x k) ≠ 0 → 0 < predDecrease f (x k) (s k)) ∧
      f (x (k + 1)) ≤ f (x k) ∧
      (isSuccessful f 0 η₁ x s k → f (x (k + 1)) < f (x k)) := by
  have hden : gradient f (x k) ≠ 0 → 0 < predDecrease f (x k) (s k) := by
    intro hg
    obtain ⟨sStar, hmin, hfrac⟩ := htraj.subproblem_inexact k hg
    exact predDecrease_pos_of_inexact (htraj.framework.delta_pos k) hg
      (htraj.tau_nonneg k hg) hmin hfrac
  refine ⟨hden, ?_, ?_⟩
  · by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).2.1]
    · have hpos := hden hg
      rw [htraj.framework.iterate_update k hg]
      split_ifs with hs
      · rw [acceptRatio_zero_theta] at hs
        have hact : η₁ * predDecrease f (x k) (s k) ≤ actualDecrease f (x k) (s k) :=
          (le_div_iff₀ hpos).mp hs
        have hdrop : 0 < η₁ * predDecrease f (x k) (s k) :=
          mul_pos htraj.framework.params.2.1 hpos
        rw [actualDecrease_def] at hact
        linarith
      · exact le_rfl
  · rintro ⟨hg, hs⟩
    have hpos := hden hg
    rw [htraj.framework.iterate_update k hg]
    split_ifs
    rw [acceptRatio_zero_theta] at hs
    have hact : η₁ * predDecrease f (x k) (s k) ≤ actualDecrease f (x k) (s k) :=
      (le_div_iff₀ hpos).mp hs
    have hdrop : 0 < η₁ * predDecrease f (x k) (s k) :=
      mul_pos htraj.framework.params.2.1 hpos
    rw [actualDecrease_def] at hact
    linarith

/-- Well-definedness and objective monotonicity for exact UniCAT trajectories: at every step with
`∇ f (x k) ≠ 0`, `predDecrease f (x k) (s k) + (ϑ / 2) * ψ_k * ‖s_k‖ > 0`, and
`f (x (k + 1)) ≤ f (x k)` holds unconditionally with strict decrease on successful steps. -/
theorem well_definedness_unicat {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ}
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) (k : ℕ) :
    (gradient f (x k) ≠ 0 →
      0 < predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) ∧
      f (x (k + 1)) ≤ f (x k) ∧
      (isSuccessful f ϑ η₁ x s k → f (x (k + 1)) < f (x k)) := by
  have hden : gradient f (x k) ≠ 0 →
      0 < predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖ := by
    intro hg
    have hp : 0 < predDecrease f (x k) (s k) :=
      predDecrease_pos_of_inexact (sStar := s k) (htraj.framework.delta_pos k) hg le_rfl
        (htraj.subproblem_exact k hg) (by simp)
    have h2 : 0 ≤ (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖ :=
      mul_nonneg (mul_nonneg (div_nonneg htraj.ϑ_pos.le zero_le_two) (psiGrad_nonneg _ _ _))
        (norm_nonneg _)
    linarith
  refine ⟨hden, ?_, ?_⟩
  · by_cases hg : gradient f (x k) = 0
    · rw [(htraj.framework.terminated_branch k hg).2.1]
    · have hpos := hden hg
      rw [htraj.framework.iterate_update k hg]
      split_ifs with hs
      · rw [acceptRatio_def] at hs
        have hact : η₁ * (predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) ≤
            actualDecrease f (x k) (s k) := (le_div_iff₀ hpos).mp hs
        have hdrop :
            0 < η₁ * (predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) :=
          mul_pos htraj.framework.params.2.1 hpos
        rw [actualDecrease_def] at hact
        linarith
      · exact le_rfl
  · rintro ⟨hg, hs⟩
    have hpos := hden hg
    rw [htraj.framework.iterate_update k hg]
    split_ifs
    rw [acceptRatio_def] at hs
    have hact : η₁ * (predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) ≤
        actualDecrease f (x k) (s k) := (le_div_iff₀ hpos).mp hs
    have hdrop :
        0 < η₁ * (predDecrease f (x k) (s k) + (ϑ / 2) * psiGrad f (x k) (s k) * ‖s k‖) :=
      mul_pos htraj.framework.params.2.1 hpos
    rw [actualDecrease_def] at hact
    linarith

/-- Objective sequence `k ↦ f (x k)` is antitone along any basic inexact trust-region trajectory. -/
theorem IsBasicTRTrajectory.antitone {f : H → ℝ} {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ}
    {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ (well_definedness_basic htraj k).2.1

/-- Objective sequence `k ↦ f (x k)` is antitone along any exact UniCAT trajectory. -/
theorem IsUniCATTrajectory.antitone {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ}
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ (well_definedness_unicat htraj k).2.1

private lemma radius_tendsto_zero_of_all_unsucc {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (K₀ : ℕ) (hactive : ∀ k ≥ K₀, gradient f (x k) ≠ 0)
    (hunsucc : ∀ k ≥ K₀, acceptRatio f ϑ (x k) (s k) < η₁) :
    Tendsto Δ atTop (𝓝 0) := by
  have hγ₂_nonneg : 0 ≤ γ₂ := (lt_of_lt_of_le htraj.params.2.2.2.2.1 htraj.params.2.2.2.2.2.1).le
  have hpow : ∀ n : ℕ, Δ (n + K₀) ≤ γ₂ ^ n * Δ K₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := htraj.radius_unsucc (n + K₀) (hactive _ (Nat.le_add_left K₀ n))
        (hunsucc _ (Nat.le_add_left K₀ n))
      calc Δ (n + 1 + K₀) = Δ (n + K₀ + 1) := by ring_nf
        _ ≤ γ₂ * Δ (n + K₀) := hk.2
        _ ≤ γ₂ * (γ₂ ^ n * Δ K₀) := mul_le_mul_of_nonneg_left ih hγ₂_nonneg
        _ = γ₂ ^ (n + 1) * Δ K₀ := by ring
  have htend_shift : Tendsto (fun n ↦ Δ (n + K₀)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (htraj.delta_pos (n + K₀)).le) hpow ?_
    have hp : Tendsto (fun n : ℕ ↦ γ₂ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ₂_nonneg htraj.params.2.2.2.2.2.2.1
    simpa using hp.mul_const (Δ K₀)
  exact (tendsto_add_atTop_iff_nat K₀).mp htend_shift

private lemma x_eq_const_of_all_unsucc {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (K₀ : ℕ) (hactive : ∀ k ≥ K₀, gradient f (x k) ≠ 0)
    (hunsucc : ∀ k ≥ K₀, acceptRatio f ϑ (x k) (s k) < η₁) :
    ∀ k ≥ K₀, x k = x K₀ := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg := hactive (K₀ + n) (Nat.le_add_right K₀ n)
    have hr := hunsucc (K₀ + n) (Nat.le_add_right K₀ n)
    rw [show K₀ + (n + 1) = (K₀ + n) + 1 by ring, htraj.iterate_update _ hg]
    split_ifs with hcond
    · exact absurd hcond hr.not_ge
    · exact ih (Nat.le_add_right K₀ n)

/-- Under `NonconvexAssumptions`, any basic inexact trust-region trajectory either reaches a
first-order stationary point in finitely many iterations or generates infinitely many successful
iterations. -/
theorem infinite_successful_set_basic {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν)
    {η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} {x s : ℕ → H} {Δ τ : ℕ → ℝ}
    (htraj : IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ) :
    (∃ k : ℕ, gradient f (x k) = 0) ∨
      { k : ℕ | isSuccessful f 0 η₁ x s k }.Infinite := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hactive, hfin⟩ := hcon
  have hbdd : ∃ K₀ : ℕ, ∀ k ≥ K₀, ¬ isSuccessful f 0 η₁ x s k := by
    by_cases hne : { k : ℕ | isSuccessful f 0 η₁ x s k }.Nonempty
    · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1, fun k hk hs ↦ ?_⟩
      have hle := Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr hs)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun k _ hs ↦ ?_⟩
      have : k ∈ (∅ : Set ℕ) := hne ▸ hs
      exact this
  obtain ⟨K₀, hK₀⟩ := hbdd
  have hunsucc : ∀ k ≥ K₀, acceptRatio f 0 (x k) (s k) < η₁ := by
    intro k hk
    have hns := hK₀ k hk
    rw [isSuccessful_iff] at hns
    push Not at hns
    exact hns (hactive k)
  have hx_const := x_eq_const_of_all_unsucc htraj.framework K₀ (fun k _ ↦ hactive k) hunsucc
  have hΔ_zero := radius_tendsto_zero_of_all_unsucc htraj.framework K₀ (fun k _ ↦ hactive k) hunsucc
  set xBar := x K₀
  set gBar := gradient f xBar
  set HBar := gradHessian f xBar
  have hg_pos : 0 < ‖gBar‖ := norm_pos_iff.mpr (hactive K₀)
  have hH_pos : 0 < 1 + ‖HBar‖ := by linarith [norm_nonneg HBar]
  have hthresh_pos : 0 < ‖gBar‖ / (1 + ‖HBar‖) := div_pos hg_pos hH_pos
  have hev_small : ∀ᶠ k in atTop, Δ k ≤ ‖gBar‖ / (1 + ‖HBar‖) :=
    hΔ_zero.eventually (eventually_le_nhds hthresh_pos)
  set c := ‖gBar‖ / (2 * (1 + τBar))
  have hc_pos : 0 < c := div_pos hg_pos (by linarith [htraj.τBar_pos])
  have hev_rpow : ∀ᶠ k in atTop, (constCf ν Lν / c) * (Δ k) ^ (1 + ν) < 1 - η₁ := by
    have hpow_zero : Tendsto (fun k ↦ (Δ k) ^ (1 + ν)) atTop (𝓝 0) :=
      Filter.Tendsto.rpow_const_nhds_zero hΔ_zero h.one_add_nu_pos
    have hm_zero : Tendsto (fun k ↦ (constCf ν Lν / c) * (Δ k) ^ (1 + ν)) atTop (𝓝 0) := by
      simpa using hpow_zero.const_mul (constCf ν Lν / c)
    have h1η₁ : 0 < 1 - η₁ :=
      by linarith [htraj.framework.params.2.2.1, htraj.framework.params.2.2.2.1]
    exact hm_zero.eventually (eventually_lt_nhds h1η₁)
  obtain ⟨K₁, hk_ge, hk_small, hk_rpow⟩ :=
    ((eventually_ge_atTop K₀).and (hev_small.and hev_rpow)).exists
  have hxk : x K₁ = xBar := hx_const K₁ hk_ge
  have hΔ_pos := htraj.framework.delta_pos K₁
  obtain ⟨sStar, hmin, hfrac⟩ := htraj.subproblem_inexact K₁ (hactive K₁)
  have hcd := predDecrease_min_ge_cauchy hΔ_pos.le hmin
  rw [hxk] at hcd
  have hmin_eq : min (‖gBar‖ / (1 + ‖HBar‖)) (Δ K₁) = Δ K₁ := min_eq_right hk_small
  rw [hmin_eq] at hcd
  have hp_ge : c * Δ K₁ ≤ predDecrease f (x K₁) (s K₁) := by
    have h1 : 1 / (1 + τBar) ≤ 1 / (1 + τ K₁) := by
      apply one_div_le_one_div_of_le (by linarith [htraj.tau_nonneg K₁ (hactive K₁)])
      linarith [htraj.tau_lt K₁ (hactive K₁)]
    have hpstar_nonneg : 0 ≤ predDecrease f (x K₁) sStar := by
      rw [hxk]
      exact (mul_nonneg (mul_nonneg (by norm_num) hg_pos.le) hΔ_pos.le).trans hcd
    have hp1 : (1 / (1 + τBar)) * predDecrease f (x K₁) sStar ≤ predDecrease f (x K₁) (s K₁) :=
      (mul_le_mul_of_nonneg_right h1 hpstar_nonneg).trans hfrac
    have hτBar_pos : 0 < 1 + τBar := by linarith [htraj.τBar_pos]
    have hp2 : c * Δ K₁ ≤ (1 / (1 + τBar)) * predDecrease f (x K₁) sStar := by
      have hc_eq : c * Δ K₁ = (1 / (1 + τBar)) * ((1 / 2 : ℝ) * ‖gBar‖ * Δ K₁) := by
        simp only [c]
        field_simp [hτBar_pos.ne']
      rw [hc_eq, hxk]
      exact mul_le_mul_of_nonneg_left hcd (one_div_nonneg.mpr hτBar_pos.le)
    exact hp2.trans hp1
  have hp_pos : 0 < predDecrease f (x K₁) (s K₁) := lt_of_lt_of_le (mul_pos hc_pos hΔ_pos) hp_ge
  have hrem := model_approximation_func h (x K₁) (s K₁)
  have hnorm_s : ‖s K₁‖ ≤ Δ K₁ := htraj.framework.step_feasible K₁
  have hrpow_s : ‖s K₁‖ ^ (2 + ν) ≤ (Δ K₁) ^ (2 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_s h.two_add_nu_pos.le
  have hrem_Δ : |f (x K₁ + s K₁) - trModel f (x K₁) (s K₁)| ≤ constCf ν Lν * (Δ K₁) ^ (2 + ν) :=
    hrem.trans (mul_le_mul_of_nonneg_left hrpow_s h.constCf_pos.le)
  have hsub_eq : |1 - acceptRatio f 0 (x K₁) (s K₁)| =
      |f (x K₁ + s K₁) - trModel f (x K₁) (s K₁)| / predDecrease f (x K₁) (s K₁) := by
    rw [acceptRatio_zero_theta, one_sub_div hp_pos.ne', abs_div, abs_of_pos hp_pos,
      predDecrease_def, actualDecrease_def, trModel_zero]
    congr 2
    ring
  have hΔ_rpow_eq : (Δ K₁) ^ (2 + ν) = Δ K₁ * (Δ K₁) ^ (1 + ν) := by
    rw [show (2 : ℝ) + ν = 1 + (1 + ν) by ring, Real.rpow_add hΔ_pos, Real.rpow_one]
  have herr_lt : |1 - acceptRatio f 0 (x K₁) (s K₁)| < 1 - η₁ := by
    have hrhs_nn : 0 ≤ constCf ν Lν * (Δ K₁) ^ (2 + ν) :=
      mul_nonneg h.constCf_pos.le (Real.rpow_nonneg hΔ_pos.le _)
    calc |1 - acceptRatio f 0 (x K₁) (s K₁)|
        = |f (x K₁ + s K₁) - trModel f (x K₁) (s K₁)| / predDecrease f (x K₁) (s K₁) := hsub_eq
      _ ≤ (constCf ν Lν * (Δ K₁) ^ (2 + ν)) / (c * Δ K₁) :=
          div_le_div₀ hrhs_nn hrem_Δ (mul_pos hc_pos hΔ_pos) hp_ge
      _ = (constCf ν Lν / c) * (Δ K₁) ^ (1 + ν) := by
          rw [hΔ_rpow_eq]
          field_simp [hc_pos.ne', hΔ_pos.ne']
      _ < 1 - η₁ := hk_rpow
  have hρ_ge : η₁ ≤ acceptRatio f 0 (x K₁) (s K₁) := by
    have h1 := (abs_lt.mp herr_lt).2
    linarith
  exact absurd hρ_ge (hunsucc K₁ hk_ge).not_ge

/-- Under `NonconvexAssumptions` and `0 < η₁ < 1 / (1 + ϑ / 2)`, any exact UniCAT trajectory either
reaches a first-order stationary point in finitely many iterations or generates infinitely many
successful iterations. -/
theorem infinite_successful_set_unicat {f : H → ℝ} {ν Lν : ℝ}
    (h : NonconvexAssumptions f ν Lν)
    {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} {x s : ℕ → H} {Δ : ℕ → ℝ}
    (htraj : IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    (hη₁_upper : η₁ < 1 / (1 + ϑ / 2)) :
    (∃ k : ℕ, gradient f (x k) = 0) ∨
      { k : ℕ | isSuccessful f ϑ η₁ x s k }.Infinite := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hactive, hfin⟩ := hcon
  have hbdd : ∃ K₀ : ℕ, ∀ k ≥ K₀, ¬ isSuccessful f ϑ η₁ x s k := by
    by_cases hne : { k : ℕ | isSuccessful f ϑ η₁ x s k }.Nonempty
    · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1, fun k hk hs ↦ ?_⟩
      have hle := Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr hs)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun k _ hs ↦ ?_⟩
      have : k ∈ (∅ : Set ℕ) := hne ▸ hs
      exact this
  obtain ⟨K₀, hK₀⟩ := hbdd
  have hunsucc : ∀ k ≥ K₀, acceptRatio f ϑ (x k) (s k) < η₁ := by
    intro k hk
    have hns := hK₀ k hk
    rw [isSuccessful_iff] at hns
    push Not at hns
    exact hns (hactive k)
  have hx_const := x_eq_const_of_all_unsucc htraj.framework K₀ (fun k _ ↦ hactive k) hunsucc
  have hΔ_zero := radius_tendsto_zero_of_all_unsucc htraj.framework K₀ (fun k _ ↦ hactive k) hunsucc
  set xBar := x K₀
  set gBar := gradient f xBar
  set HBar := gradHessian f xBar
  have hg_pos : 0 < ‖gBar‖ := norm_pos_iff.mpr (hactive K₀)
  have h1ϑ_pos : 0 < 1 + ϑ / 2 := by linarith [htraj.ϑ_pos]
  let lhs : ℕ → ℝ := fun k ↦
    (1 - ((1 / 2 : ℝ) * ‖HBar‖ * Δ k + constCf ν Lν * (Δ k) ^ (1 + ν)) / ‖gBar‖) /
      (1 + ((1 / 2 : ℝ) * ‖HBar‖ * Δ k) / ‖gBar‖ + ϑ / 2)
  have htend_num : Tendsto (fun k ↦
      1 - ((1 / 2 : ℝ) * ‖HBar‖ * Δ k + constCf ν Lν * (Δ k) ^ (1 + ν)) / ‖gBar‖)
      atTop (𝓝 1) := by
    have hp : Tendsto (fun k ↦ (Δ k) ^ (1 + ν)) atTop (𝓝 0) :=
      Filter.Tendsto.rpow_const_nhds_zero hΔ_zero h.one_add_nu_pos
    have hlim : Tendsto (fun k ↦
        ((1 / 2 : ℝ) * ‖HBar‖ * Δ k + constCf ν Lν * (Δ k) ^ (1 + ν)) / ‖gBar‖) atTop (𝓝 0) := by
      have h0 :
          ((1 / 2 : ℝ) * ‖HBar‖ * (0 : ℝ) + constCf ν Lν * (0 : ℝ)) / ‖gBar‖ = 0 := by
        simp
      rw [← h0]
      exact ((hΔ_zero.const_mul _).add (hp.const_mul _)).div_const _
    simpa using tendsto_const_nhds.sub hlim
  have htend_den : Tendsto (fun k ↦
      1 + ((1 / 2 : ℝ) * ‖HBar‖ * Δ k) / ‖gBar‖ + ϑ / 2)
      atTop (𝓝 (1 + ϑ / 2)) := by
    have h0 : 1 + ((1 / 2 : ℝ) * ‖HBar‖ * (0 : ℝ)) / ‖gBar‖ + ϑ / 2 = 1 + ϑ / 2 := by simp
    rw [← h0]
    exact (tendsto_const_nhds.add ((hΔ_zero.const_mul _).div_const _)).add tendsto_const_nhds
  have htend_lhs : Tendsto lhs atTop (𝓝 (1 / (1 + ϑ / 2))) :=
    htend_num.div htend_den h1ϑ_pos.ne'
  have hev_lhs : ∀ᶠ k in atTop, η₁ ≤ lhs k :=
    htend_lhs.eventually (eventually_ge_nhds hη₁_upper)
  have hev_num_pos : ∀ᶠ k in atTop,
      0 < ‖gBar‖ - ((1 / 2 : ℝ) * ‖HBar‖ * Δ k + constCf ν Lν * (Δ k) ^ (1 + ν)) := by
    have ht : Tendsto (fun k ↦
        ‖gBar‖ - ((1 / 2 : ℝ) * ‖HBar‖ * Δ k + constCf ν Lν * (Δ k) ^ (1 + ν)))
        atTop (𝓝 ‖gBar‖) := by
      have hp : Tendsto (fun k ↦ (Δ k) ^ (1 + ν)) atTop (𝓝 0) :=
        Filter.Tendsto.rpow_const_nhds_zero hΔ_zero h.one_add_nu_pos
      simpa using tendsto_const_nhds.sub ((hΔ_zero.const_mul _).add (hp.const_mul _))
    exact ht.eventually (eventually_gt_nhds hg_pos)
  obtain ⟨K₁, hk_ge, hk_lhs, hk_num_pos⟩ :=
    ((eventually_ge_atTop K₀).and (hev_lhs.and hev_num_pos)).exists
  have hxk : x K₁ = xBar := hx_const K₁ hk_ge
  have hΔ_pos := htraj.framework.delta_pos K₁
  have hmin := htraj.subproblem_exact K₁ (hactive K₁)
  let sTilde : H := -(Δ K₁ / ‖gBar‖) • gBar
  have hsTilde_mem : sTilde ∈ Metric.closedBall (0 : H) (Δ K₁) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [sTilde, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hΔ_pos.le hg_pos.le),
      div_mul_cancel₀ _ hg_pos.ne', le_rfl]
  have hopt : trModel f (x K₁) (s K₁) ≤ trModel f (x K₁) sTilde := hmin hsTilde_mem
  have hp_ge : ‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 ≤
      predDecrease f (x K₁) (s K₁) := by
    have hsTilde_eq : predDecrease f xBar sTilde =
        ‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ⟪sTilde, HBar sTilde⟫_ℝ := by
      rw [predDecrease_eq]
      have hg_inn : -⟪gBar, sTilde⟫_ℝ = ‖gBar‖ * Δ K₁ := by
        simp only [sTilde, inner_smul_right, neg_smul, inner_neg_right, neg_neg,
          real_inner_self_eq_norm_sq]
        field_simp [hg_pos.ne']
      change -⟪gBar, sTilde⟫_ℝ - (1 / 2 : ℝ) * ⟪sTilde, HBar sTilde⟫_ℝ = _
      rw [hg_inn]
    have hnorm_sTilde : ‖sTilde‖ = Δ K₁ := by
      simp only [sTilde, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hΔ_pos.le hg_pos.le),
        div_mul_cancel₀ _ hg_pos.ne']
    have hcs : |⟪sTilde, HBar sTilde⟫_ℝ| ≤ ‖HBar‖ * (Δ K₁) ^ 2 := by
      calc |⟪sTilde, HBar sTilde⟫_ℝ|
          ≤ ‖sTilde‖ * ‖HBar sTilde‖ := abs_real_inner_le_norm sTilde (HBar sTilde)
        _ ≤ ‖sTilde‖ * (‖HBar‖ * ‖sTilde‖) :=
            mul_le_mul_of_nonneg_left (HBar.le_opNorm sTilde) (norm_nonneg _)
        _ = ‖HBar‖ * (Δ K₁) ^ 2 := by rw [hnorm_sTilde]; ring
    have hcs_upper : ⟪sTilde, HBar sTilde⟫_ℝ ≤ ‖HBar‖ * (Δ K₁) ^ 2 := (abs_le.mp hcs).2
    have h1 : predDecrease f (x K₁) sTilde ≤ predDecrease f (x K₁) (s K₁) := by
      rw [predDecrease_def, predDecrease_def]
      linarith
    rw [hxk] at h1 ⊢
    linarith [hsTilde_eq]
  have hp_le : predDecrease f (x K₁) (s K₁) ≤
      ‖gBar‖ * Δ K₁ + (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 := by
    rw [predDecrease_eq, hxk]
    have hs_feas := htraj.framework.step_feasible K₁
    have h1 : -⟪gBar, s K₁⟫_ℝ ≤ ‖gBar‖ * Δ K₁ := by
      have hcs := abs_real_inner_le_norm gBar (s K₁)
      have hm := mul_le_mul_of_nonneg_left hs_feas hg_pos.le
      linarith [(abs_le.mp hcs).1]
    have h2 : -⟪s K₁, HBar (s K₁)⟫_ℝ ≤ ‖HBar‖ * (Δ K₁) ^ 2 := by
      have hcs := abs_real_inner_le_norm (s K₁) (HBar (s K₁))
      have hnorm : ‖s K₁‖ * ‖HBar (s K₁)‖ ≤ ‖HBar‖ * (Δ K₁) ^ 2 := by
        calc ‖s K₁‖ * ‖HBar (s K₁)‖
            ≤ ‖s K₁‖ * (‖HBar‖ * ‖s K₁‖) :=
              mul_le_mul_of_nonneg_left (HBar.le_opNorm _) (norm_nonneg _)
          _ ≤ Δ K₁ * (‖HBar‖ * Δ K₁) := by gcongr
          _ = ‖HBar‖ * (Δ K₁) ^ 2 := by ring
      linarith [(abs_le.mp hcs).1]
    linarith
  have hrem := model_approximation_func h (x K₁) (s K₁)
  have hrpow_s : ‖s K₁‖ ^ (2 + ν) ≤ (Δ K₁) ^ (2 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) (htraj.framework.step_feasible K₁) h.two_add_nu_pos.le
  have hrem_Δ : |f (x K₁ + s K₁) - trModel f (x K₁) (s K₁)| ≤ constCf ν Lν * (Δ K₁) ^ (2 + ν) :=
    hrem.trans (mul_le_mul_of_nonneg_left hrpow_s h.constCf_pos.le)
  have hnum_ge :
      ‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 - constCf ν Lν * (Δ K₁) ^ (2 + ν) ≤
        actualDecrease f (x K₁) (s K₁) := by
    have hdiff := actualDecrease_sub_predDecrease f (x K₁) (s K₁)
    have hle := (abs_le.mp hrem_Δ).2
    linarith
  have hpsi_le : psiGrad f (x K₁) (s K₁) * ‖s K₁‖ ≤ ‖gBar‖ * Δ K₁ := by
    have hleft : psiGrad f (x K₁) (s K₁) ≤ ‖gBar‖ := by
      change psiGrad f (x K₁) (s K₁) ≤ ‖gradient f xBar‖
      rw [← hxk]
      exact psiGrad_le_left _ _ _
    exact mul_le_mul hleft (htraj.framework.step_feasible K₁) (norm_nonneg _) hg_pos.le
  have hden_le :
      predDecrease f (x K₁) (s K₁) + (ϑ / 2) * psiGrad f (x K₁) (s K₁) * ‖s K₁‖ ≤
        ‖gBar‖ * Δ K₁ + (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 + (ϑ / 2) * ‖gBar‖ * Δ K₁ := by
    have h2 : (ϑ / 2) * psiGrad f (x K₁) (s K₁) * ‖s K₁‖ ≤ (ϑ / 2) * ‖gBar‖ * Δ K₁ := by
      rw [mul_assoc, mul_assoc (ϑ / 2) ‖gBar‖ (Δ K₁)]
      exact mul_le_mul_of_nonneg_left hpsi_le (div_nonneg htraj.ϑ_pos.le zero_le_two)
    linarith
  have hden_pos := (well_definedness_unicat htraj K₁).1 (hactive K₁)
  have hnum_pos : 0 ≤
      ‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 - constCf ν Lν * (Δ K₁) ^ (2 + ν) := by
    have hrpow : (Δ K₁) ^ (2 + ν) = Δ K₁ * (Δ K₁) ^ (1 + ν) := by
      rw [show (2 : ℝ) + ν = 1 + (1 + ν) by ring, Real.rpow_add hΔ_pos, Real.rpow_one]
    have hfact :
        ‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 - constCf ν Lν * (Δ K₁) ^ (2 + ν) =
          Δ K₁ * (‖gBar‖ - ((1 / 2 : ℝ) * ‖HBar‖ * Δ K₁ + constCf ν Lν * (Δ K₁) ^ (1 + ν))) := by
      rw [hrpow]
      ring
    rw [hfact]
    exact mul_nonneg hΔ_pos.le hk_num_pos.le
  have hact_nn : 0 ≤ actualDecrease f (x K₁) (s K₁) := hnum_pos.trans hnum_ge
  have hratio_ge :
      lhs K₁ ≤ acceptRatio f ϑ (x K₁) (s K₁) := by
    have hlhs_eq : lhs K₁ =
        (‖gBar‖ * Δ K₁ - (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 - constCf ν Lν * (Δ K₁) ^ (2 + ν)) /
          (‖gBar‖ * Δ K₁ + (1 / 2 : ℝ) * ‖HBar‖ * (Δ K₁) ^ 2 + (ϑ / 2) * ‖gBar‖ * Δ K₁) := by
      have hrpow : (Δ K₁) ^ (2 + ν) = Δ K₁ * (Δ K₁) ^ (1 + ν) := by
        rw [show (2 : ℝ) + ν = 1 + (1 + ν) by ring, Real.rpow_add hΔ_pos, Real.rpow_one]
      simp only [lhs]
      rw [hrpow]
      field_simp [hg_pos.ne', hΔ_pos.ne']
      ring
    rw [hlhs_eq, acceptRatio_def]
    exact div_le_div₀ hact_nn hnum_ge hden_pos hden_le
  exact absurd (hk_lhs.trans hratio_ge) (hunsucc K₁ hk_ge).not_ge

/-- Total iteration bound in terms of the number of successful steps prior to iteration `k`:
for any `k : ℕ` and `Δeps > 0` with `Δeps ≤ Δ k`, assuming the trajectory has not terminated prior
to step `k` (`∀ i < k, ∇ f (x i) ≠ 0`),
`k ≤ (1 + Real.log γ₃ / |Real.log γ₂|) * (succFinset f ϑ η₁ x s k).card +
  (1 / |Real.log γ₂|) * logPos (Δ 0 / Δeps)`. -/
theorem relation_successful_unsuccessful {f : H → ℝ} {ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ}
    {x s : ℕ → H} {Δ : ℕ → ℝ} (htraj : IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ)
    {k : ℕ} {Δeps : ℝ} (hΔeps_pos : 0 < Δeps) (hΔeps_le : Δeps ≤ Δ k)
    (hactive : ∀ i < k, gradient f (x i) ≠ 0) :
    (k : ℝ) ≤ (1 + Real.log γ₃ / |Real.log γ₂|) * (succFinset f ϑ η₁ x s k).card +
      (1 / |Real.log γ₂|) * logPos (Δ 0 / Δeps) := by
  have hp := htraj.params
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hγ₂_lt : γ₂ < 1 := hp.2.2.2.2.2.2.1
  have hγ₃_ge : 1 ≤ γ₃ := hp.2.2.2.2.2.2.2
  have hγ₃_pos : 0 < γ₃ := lt_of_lt_of_le zero_lt_one hγ₃_ge
  have hlog_γ₂_neg : Real.log γ₂ < 0 := Real.log_neg hγ₂_pos hγ₂_lt
  have habs_log_γ₂ : |Real.log γ₂| = -Real.log γ₂ := abs_of_neg hlog_γ₂_neg
  have habs_log_γ₂_pos : 0 < |Real.log γ₂| := abs_pos.mpr hlog_γ₂_neg.ne
  have hprod : ∀ m ≤ k, Δ m ≤
      Δ 0 * γ₃ ^ (succFinset f ϑ η₁ x s m).card * γ₂ ^ (unsuccFinset f ϑ η₁ x s m).card := by
    intro m hm
    induction m with
    | zero =>
      simp [succFinset_def, unsuccFinset_def]
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have ih_m := ih hm_le
      have hm_lt : m < k := hm
      have hg_m := hactive m hm_lt
      have htot1 := succFinset_card_add_unsuccFinset_card f ϑ η₁ x s (m + 1)
      have htot0 := succFinset_card_add_unsuccFinset_card f ϑ η₁ x s m
      by_cases hsm : isSuccessful f ϑ η₁ x s m
      · have hsm_s := card_succFinset_succ_of_mem hsm
        have hsm_u : (unsuccFinset f ϑ η₁ x s (m + 1)).card =
            (unsuccFinset f ϑ η₁ x s m).card := by
          omega
        rw [hsm_s, hsm_u, pow_succ]
        have hr_le : Δ (m + 1) ≤ γ₃ * Δ m := by
          rcases lt_or_ge (acceptRatio f ϑ (x m) (s m)) η₂ with h2 | h2
          · have hr := (htraj.radius_succ_not_very m hg_m hsm.2 h2).2
            exact hr.trans (le_mul_of_one_le_left (htraj.delta_pos m).le hγ₃_ge)
          · exact (htraj.radius_very_succ m hg_m h2).2
        calc Δ (m + 1) ≤ γ₃ * Δ m := hr_le
          _ ≤ γ₃ * (Δ 0 * γ₃ ^ (succFinset f ϑ η₁ x s m).card *
              γ₂ ^ (unsuccFinset f ϑ η₁ x s m).card) :=
              mul_le_mul_of_nonneg_left ih_m hγ₃_pos.le
          _ = Δ 0 * (γ₃ ^ (succFinset f ϑ η₁ x s m).card * γ₃) *
              γ₂ ^ (unsuccFinset f ϑ η₁ x s m).card := by ring
      · have hsm_s := card_succFinset_succ_of_notMem hsm
        have hsm_u : (unsuccFinset f ϑ η₁ x s (m + 1)).card =
            (unsuccFinset f ϑ η₁ x s m).card + 1 := by
          omega
        rw [hsm_s, hsm_u, pow_succ]
        have hr_le : Δ (m + 1) ≤ γ₂ * Δ m := by
          have hrho : acceptRatio f ϑ (x m) (s m) < η₁ := by
            rw [isSuccessful_iff] at hsm
            push Not at hsm
            exact hsm hg_m
          exact (htraj.radius_unsucc m hg_m hrho).2
        calc Δ (m + 1) ≤ γ₂ * Δ m := hr_le
          _ ≤ γ₂ * (Δ 0 * γ₃ ^ (succFinset f ϑ η₁ x s m).card *
              γ₂ ^ (unsuccFinset f ϑ η₁ x s m).card) :=
              mul_le_mul_of_nonneg_left ih_m hγ₂_pos.le
          _ = Δ 0 * γ₃ ^ (succFinset f ϑ η₁ x s m).card *
              (γ₂ ^ (unsuccFinset f ϑ η₁ x s m).card * γ₂) := by ring
  have hk_bound := hΔeps_le.trans (hprod k le_rfl)
  set sc : ℕ := (succFinset f ϑ η₁ x s k).card
  set uc : ℕ := (unsuccFinset f ϑ η₁ x s k).card
  have hdiv : Δeps / Δ 0 ≤ γ₃ ^ sc * γ₂ ^ uc := by
    rw [div_le_iff₀ htraj.delta_zero_pos]
    calc Δeps ≤ Δ 0 * γ₃ ^ sc * γ₂ ^ uc := hk_bound
      _ = γ₃ ^ sc * γ₂ ^ uc * Δ 0 := by ring
  have hpos_lhs : 0 < Δeps / Δ 0 := div_pos hΔeps_pos htraj.delta_zero_pos
  have hlog : Real.log (Δeps / Δ 0) ≤ (sc : ℝ) * Real.log γ₃ + (uc : ℝ) * Real.log γ₂ := by
    have hl := Real.log_le_log hpos_lhs hdiv
    rwa [Real.log_mul (pow_pos hγ₃_pos sc).ne' (pow_pos hγ₂_pos uc).ne',
      Real.log_pow, Real.log_pow] at hl
  have hlog_neg_rev : Real.log (Δ 0 / Δeps) = -Real.log (Δeps / Δ 0) := by
    rw [← inv_div Δeps (Δ 0), Real.log_inv]
  have huc : (uc : ℝ) * |Real.log γ₂| ≤ (sc : ℝ) * Real.log γ₃ + Real.log (Δ 0 / Δeps) := by
    rw [habs_log_γ₂, hlog_neg_rev]
    linarith
  have huc_div : (uc : ℝ) ≤ (Real.log γ₃ / |Real.log γ₂|) * (sc : ℝ) +
      (1 / |Real.log γ₂|) * Real.log (Δ 0 / Δeps) := by
    rw [← le_div_iff₀ habs_log_γ₂_pos] at huc
    calc (uc : ℝ) ≤ ((sc : ℝ) * Real.log γ₃ + Real.log (Δ 0 / Δeps)) / |Real.log γ₂| := huc
      _ = (Real.log γ₃ / |Real.log γ₂|) * (sc : ℝ) +
          (1 / |Real.log γ₂|) * Real.log (Δ 0 / Δeps) := by ring
  have hsum : sc + uc = k := succFinset_card_add_unsuccFinset_card f ϑ η₁ x s k
  have hk_real : (k : ℝ) = (sc : ℝ) + (uc : ℝ) := by exact_mod_cast hsum.symm
  have hlog_le := mul_le_mul_of_nonneg_left (log_le_logPos (Δ 0 / Δeps))
    (one_div_nonneg.mpr habs_log_γ₂_pos.le)
  linarith

end Preliminaries

end Papers.arxiv_2607_19647
