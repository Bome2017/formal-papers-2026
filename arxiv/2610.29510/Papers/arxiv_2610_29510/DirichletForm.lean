module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Probability.Density

/-!
# Dirichlet Forms, Stein Scores, and Kernel Conditions for Stein Operators

Formalization of Section 4.1–4.2 and Appendices B.1–B.2 of Nagai and Yano (2026),
"A unified approach for estimation of unnormalized models via Stein operators"
(`arXiv:2610.29510v1`).

## Main declarations

* `Papers.arxiv_2610_29510.dirichletForm`: the bilinear Dirichlet form `E_θ(f, g)` associated
  with a Stein operator, with symmetry (`dirichletForm_symm`), nonnegativity
  (`dirichletForm_nonneg`), and integration-by-parts identities
  (`dirichletForm_eq_neg_densityExpect_steinOp`, `dirichletForm_eq_neg_densityExpect_steinOp_left`).
* `Papers.arxiv_2610_29510.IsSteinScore`: Stein score functions `ψ_{θ, j} ∈ Dom A_θ` solving
  `A_θ ψ_{θ, j} = -∂_{θ_j} log p_θ` with zero expectation under `p_θ`.
* `Papers.arxiv_2610_29510.HasSteinFormKernel`, `Papers.arxiv_2610_29510.HasDKernel`,
  `Papers.arxiv_2610_29510.hasLIdentifiability_of_hasDKernel`,
  `Papers.arxiv_2610_29510.hasSteinFormKernel_of_hasDKernel`: kernel conditions on `E_θ` and
  `D_θ` together with their sufficiency implications.
* `Papers.arxiv_2610_29510.HasPoincareInequality`,
  `Papers.arxiv_2610_29510.steinOp_ae_eq_zero_iff_const`,
  `Papers.arxiv_2610_29510.isSteinScore_ae_eq`,
  `Papers.arxiv_2610_29510.steinOpPMap`,
  `Papers.arxiv_2610_29510.exists_isSteinScore_of_isSelfAdjoint`: Poincaré inequality, kernel
  characterization and uniqueness of Stein scores, and existence of Stein scores via closed-range
  adjoint bounds on `Lp ℝ 2 (modelMeasure μ (p θ))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.29510v1`):
* Section 4.1–4.2 & Appendix B.1 (`\eqref{eq:SteinForm}`).
* Appendix B.2 (`\label{assumption:DKernel}`, and the Existence Proposition).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2610_29510

section DirichletForm

variable {X : Type*} {d m : ℕ}

/-- The Dirichlet form `E_θ(f, g) = -E_θ[⟪h_{yy}(X, L p_θ(X) / p_θ(X)) D_θ f(X), D_θ g(X)⟫]`
associated with a Stein operator (`\eqref{eq:SteinForm}`). -/
def dirichletForm [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (f g : X → ℝ) : ℝ :=
  -densityExpect μ (p θ) fun x ↦
    ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x), steinDiff L p θ g x⟫_ℝ

theorem dirichletForm_def [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (f g : X → ℝ) :
    dirichletForm μ L h p θ f g = -densityExpect μ (p θ) fun x ↦
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x), steinDiff L p θ g x⟫_ℝ := rfl

theorem dirichletForm_smul_left [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (c : ℝ) {f : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL)
    (g : X → ℝ) :
    dirichletForm μ L h p θ (fun z ↦ c * f z) g = c * dirichletForm μ L h p θ f g := by
  simp only [dirichletForm_def]
  have hpt : (fun x ↦ ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
      (steinDiff L p θ (fun z ↦ c * f z) x), steinDiff L p θ g x⟫_ℝ) = fun x ↦ c *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x), steinDiff L p θ g x⟫_ℝ := by
    ext x; rw [steinDiff_smul hL c hfL x, map_smul, real_inner_smul_left]
  rw [hpt, densityExpect_const_mul, mul_neg]

theorem dirichletForm_neg_left [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {f : X → ℝ} (hfL : (fun z ↦ f z * p θ z) ∈ domL)
    (g : X → ℝ) :
    dirichletForm μ L h p θ (fun z ↦ -f z) g = -dirichletForm μ L h p θ f g := by
  simpa only [neg_one_mul] using dirichletForm_smul_left μ hL h p θ (-1) hfL g

theorem dirichletForm_add_left [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {f₁ f₂ g : X → ℝ} (hf₁L : (fun z ↦ f₁ z * p θ z) ∈ domL)
    (hf₂L : (fun z ↦ f₂ z * p θ z) ∈ domL)
    (hint₁ : Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₁ x), steinDiff L p θ g x⟫_ℝ) μ)
    (hint₂ : Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₂ x), steinDiff L p θ g x⟫_ℝ) μ) :
    dirichletForm μ L h p θ (fun z ↦ f₁ z + f₂ z) g =
      dirichletForm μ L h p θ f₁ g + dirichletForm μ L h p θ f₂ g := by
  simp only [dirichletForm_def]
  have hpt : (fun x ↦ ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
      (steinDiff L p θ (fun z ↦ f₁ z + f₂ z) x), steinDiff L p θ g x⟫_ℝ) = fun x ↦
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₁ x), steinDiff L p θ g x⟫_ℝ +
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₂ x), steinDiff L p θ g x⟫_ℝ := by
    ext x; rw [steinDiff_add hL hf₁L hf₂L x, map_add, inner_add_left]
  rw [hpt, densityExpect_add μ hint₁ hint₂, neg_add]

theorem dirichletForm_sub_left [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {f₁ f₂ g : X → ℝ} (hf₁L : (fun z ↦ f₁ z * p θ z) ∈ domL)
    (hf₂L : (fun z ↦ f₂ z * p θ z) ∈ domL)
    (hint₁ : Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₁ x), steinDiff L p θ g x⟫_ℝ) μ)
    (hint₂ : Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₂ x), steinDiff L p θ g x⟫_ℝ) μ) :
    dirichletForm μ L h p θ (fun z ↦ f₁ z - f₂ z) g =
      dirichletForm μ L h p θ f₁ g - dirichletForm μ L h p θ f₂ g := by
  have hf₂negL : (fun z ↦ (-f₂ z) * p θ z) ∈ domL := by
    rw [show (fun z ↦ (-f₂ z) * p θ z) = -(fun z ↦ f₂ z * p θ z) from funext fun z ↦ neg_mul _ _]
    exact hL.neg_mem hf₂L
  have hint₂' : Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ (fun z ↦ -f₂ z) x),
        steinDiff L p θ g x⟫_ℝ) μ := by
    have hpt : (fun x ↦ p θ x * ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x)
        (steinDiff L p θ (fun z ↦ -f₂ z) x), steinDiff L p θ g x⟫_ℝ) = fun x ↦ -(p θ x *
        ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f₂ x), steinDiff L p θ g x⟫_ℝ) := by
      ext x
      have hneg : steinDiff L p θ (fun z ↦ -f₂ z) x = -steinDiff L p θ f₂ x := by
        simpa only [neg_one_mul, neg_one_smul] using steinDiff_smul hL (-1) hf₂L x
      rw [hneg, map_neg, inner_neg_left, mul_neg]
    rw [hpt]; exact hint₂.neg
  simpa only [sub_eq_add_neg, dirichletForm_neg_left μ hL h p θ hf₂L g] using
    dirichletForm_add_left μ hL h p θ hf₁L hf₂negL hint₁ hint₂'

/-- Symmetry of `yHess h x y` when `h x` is differentiable on an open set `Y` containing `y`
and `yGrad h x` is differentiable at `y`. -/
theorem yHess_isSymmetric {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {h : X → EuclideanSpace ℝ (Fin m) → ℝ} (x : X) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y)
    (hDiff : ∀ w ∈ Y, DifferentiableAt ℝ (h x) w)
    (hyGradDiff : DifferentiableAt ℝ (yGrad h x) y) :
    (yHess h x y : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hY.eventually_mem hy).mono fun w hw ↦ hDiff w hw) hyGradDiff.hasFDerivAt

/-- Symmetry of the Dirichlet form `E_θ(f, g) = E_θ(g, f)`. -/
theorem dirichletForm_symm [MeasurableSpace X] (μ : Measure X)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (f g : X → ℝ)
    (huY : ∀ x, (p θ x)⁻¹ • L (p θ) x ∈ Y) (hDiff : ∀ x, ∀ w ∈ Y, DifferentiableAt ℝ (h x) w)
    (hyGradDiff : ∀ x, DifferentiableAt ℝ (yGrad h x) ((p θ x)⁻¹ • L (p θ) x)) :
    dirichletForm μ L h p θ f g = dirichletForm μ L h p θ g f := by
  simp only [dirichletForm_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; congr 1
  exact (yHess_isSymmetric hY x (huY x) (hDiff x) (hyGradDiff x)
    (steinDiff L p θ f x) (steinDiff L p θ g x)).trans (real_inner_comm _ _)

theorem dirichletForm_smul_right [MeasurableSpace X] (μ : Measure X)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (huY : ∀ x, (p θ x)⁻¹ • L (p θ) x ∈ Y)
    (hDiff : ∀ x, ∀ w ∈ Y, DifferentiableAt ℝ (h x) w)
    (hyGradDiff : ∀ x, DifferentiableAt ℝ (yGrad h x) ((p θ x)⁻¹ • L (p θ) x))
    (f : X → ℝ) (c : ℝ) {g : X → ℝ} (hgL : (fun z ↦ g z * p θ z) ∈ domL) :
    dirichletForm μ L h p θ f (fun z ↦ c * g z) = c * dirichletForm μ L h p θ f g := by
  rw [dirichletForm_symm μ hY L h p θ f _ huY hDiff hyGradDiff,
    dirichletForm_smul_left μ hL h p θ c hgL f,
    dirichletForm_symm μ hY L h p θ g f huY hDiff hyGradDiff]

theorem dirichletForm_const_left [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hpθ : p θ ∈ domL) (c : ℝ) (g : X → ℝ) :
    dirichletForm μ L h p θ (fun _ ↦ c) g = 0 := by
  simp only [dirichletForm_def]
  have hzero : (fun x ↦ ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ (fun _ ↦ c) x),
      steinDiff L p θ g x⟫_ℝ) = 0 := funext fun x ↦ by simp [steinDiff_const hL hpθ c x]
  rw [hzero, densityExpect_zero, neg_zero]

theorem dirichletForm_const_right [MeasurableSpace X] (μ : Measure X) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} (hL : IsLinearOp domL L)
    (h : X → EuclideanSpace ℝ (Fin m) → ℝ) {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hpθ : p θ ∈ domL) (f : X → ℝ) (c : ℝ) :
    dirichletForm μ L h p θ f (fun _ ↦ c) = 0 := by
  simp only [dirichletForm_def]
  have hzero : (fun x ↦ ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x),
      steinDiff L p θ (fun _ ↦ c) x⟫_ℝ) = 0 := funext fun x ↦ by simp [steinDiff_const hL hpθ c x]
  rw [hzero, densityExpect_zero, neg_zero]

/-- Negative semidefiniteness of `yHess h x y` when `h x` is concave and differentiable on an
open convex set `Y` containing `y` and `yGrad h x` is differentiable at `y`. -/
theorem yHess_nonpos_of_concaveOn {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hConcave : ConcaveOn ℝ Y φ)
    (hDiff : ∀ w ∈ Y, DifferentiableAt ℝ φ w) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Y)
    (hyGradDiff : DifferentiableAt ℝ (gradient φ) y) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ ≤ 0 := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hY y hy
  set r : ℝ := δ / (‖v‖ + 1)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hmem : ∀ t ∈ Set.Ioo (-r) r, y + t • v ∈ Y := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
      _ < r * (‖v‖ + 1) := by gcongr; exact abs_lt.mpr ht
      _ = δ := div_mul_cancel₀ δ (by positivity)
  let g : ℝ → ℝ := fun t ↦ -φ (y + t • v)
  let g' : ℝ → ℝ := fun t ↦ -⟪gradient φ (y + t • v), v⟫_ℝ
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hgDeriv : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hcomp := (hDiff _ (hmem t ht)).hasGradientAt.hasFDerivAt.neg.comp_hasDerivAt t (hline t)
    change HasDerivAt g
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient φ (y + t • v)) v)) t
      at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hgConv : ConvexOn ℝ (Set.Ioo (-r) r) g :=
    ⟨convex_Ioo (-r) r, fun s hs t ht a b ha hb hab ↦ by
      have hlin : y + (a * s + b * t) • v = a • (y + s • v) + b • (y + t • v) := by
        calc y + (a * s + b * t) • v = (a + b) • y + (a * s + b * t) • v := by rw [hab, one_smul]
          _ = a • (y + s • v) + b • (y + t • v) := by simp only [add_smul, smul_add, mul_smul]; abel
      change -φ (y + (a * s + b * t) • v) ≤ a * -φ (y + s • v) + b * -φ (y + t • v)
      rw [hlin]; exact hConcave.neg.2 (hmem s hs) (hmem t ht) ha hb hab⟩
  have hgMono : MonotoneOn g' (Set.Ioo (-r) r) :=
    (hgConv.monotoneOn_deriv fun t ht ↦ (hgDeriv t ht).differentiableAt).congr
      fun t ht ↦ (hgDeriv t ht).deriv
  have hg'Deriv : HasDerivAt g' (-⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ) 0 := by
    have hy0 : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hyGradDiff.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ ⟪gradient φ (y + t • v), v⟫_ℝ)
        ⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ 0 := by
      simpa using HasDerivAt.inner ℝ (hy0.comp_hasDerivAt 0 (hline 0)) (hasDerivAt_const 0 v)
    exact h2.neg
  have hnonneg : 0 ≤ -⟪fderiv ℝ (gradient φ) y v, v⟫_ℝ := by
    refine ge_of_tendsto hg'Deriv.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    have htmem : 0 + t ∈ Set.Ioo (-r) r := by
      rw [zero_add]; exact ⟨(neg_lt_zero.mpr hr_pos).trans ht.1, ht.2⟩
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (sub_nonneg.mpr (hgMono h0mem htmem (by linarith [ht.1])))
  linarith

/-- Nonnegativity of the Dirichlet form `E_θ(f, f) ≥ 0` when `y ↦ h x y` is concave. -/
theorem dirichletForm_nonneg [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (huY : ∀ x, (p θ x)⁻¹ • L (p θ) x ∈ Y) (hConcave : ∀ x, ConcaveOn ℝ Y (h x))
    (hDiff : ∀ x, ∀ w ∈ Y, DifferentiableAt ℝ (h x) w)
    (hyGradDiff : ∀ x, DifferentiableAt ℝ (yGrad h x) ((p θ x)⁻¹ • L (p θ) x)) (f : X → ℝ) :
    0 ≤ dirichletForm μ L h p θ f f := by
  rw [dirichletForm_def, ← densityExpect_neg]
  exact densityExpect_nonneg (fun x ↦ (hp.pos hθ x).le) fun x ↦ neg_nonneg.mpr
    (yHess_nonpos_of_concaveOn hY (hConcave x) (hDiff x) (huY x) (hyGradDiff x)
      (steinDiff L p θ f x))

private lemma inner_symm_polarization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (u v : E) :
    ⟪H u, v⟫_ℝ = (1 / 4 : ℝ) * (⟪H (u + v), u + v⟫_ℝ - ⟪H (u - v), u - v⟫_ℝ) := by
  have h1 : ⟪H (u + v), u + v⟫_ℝ = ⟪H u, u⟫_ℝ + ⟪H u, v⟫_ℝ + ⟪H v, u⟫_ℝ + ⟪H v, v⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  have h2 : ⟪H (u - v), u - v⟫_ℝ = ⟪H u, u⟫_ℝ - ⟪H u, v⟫_ℝ - ⟪H v, u⟫_ℝ + ⟪H v, v⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hvu : ⟪H v, u⟫_ℝ = ⟪H u, v⟫_ℝ := by
    change ⟪(H : E →ₗ[ℝ] E) v, u⟫_ℝ = ⟪H u, v⟫_ℝ; rw [hH v u, real_inner_comm]; rfl
  linarith

/-- Polarization integrability of `p θ x * ⟪yHess h x (u x) (D_θ f x), D_θ g x⟫` for
`f, g ∈ domSteinOp`. -/
theorem integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    Integrable (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x), steinDiff L p θ g x⟫_ℝ) μ := by
  have hadd := domSteinOp.add_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY hConcave
    hDiff hyGradDiff hH_meas hf hg
  have hsub := domSteinOp.sub_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY hConcave
    hDiff hyGradDiff hH_meas hf hg
  have hpol : (fun x ↦ p θ x *
      ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ f x), steinDiff L p θ g x⟫_ℝ) =
      fun x ↦ (1 / 4 : ℝ) *
        (p θ x * ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ (fun z ↦ f z + g z) x),
          steinDiff L p θ (fun z ↦ f z + g z) x⟫_ℝ -
        p θ x * ⟪yHess h x ((p θ x)⁻¹ • L (p θ) x) (steinDiff L p θ (fun z ↦ f z - g z) x),
          steinDiff L p θ (fun z ↦ f z - g z) x⟫_ℝ) := by
    ext x
    rw [steinDiff_add hL hf.2.1 hg.2.1 x, steinDiff_sub hL hf.2.1 hg.2.1 x,
      inner_symm_polarization _ (yHess_isSymmetric hY x (huY x) (hDiff x) (hyGradDiff x))]
    ring
  rw [hpol]
  exact (hadd.2.2.2.2.2.sub hsub.2.2.2.2.2).const_mul (1 / 4)

/-- **Lemma.** For all `f, g ∈ domSteinOp`,
`E_θ(f, g) = -E_θ[f(X) A_θ g(X)]`. -/
theorem dirichletForm_eq_neg_densityExpect_steinOp [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    dirichletForm μ L h p θ f g =
      -densityExpect μ (p θ) (fun x ↦ f x * steinOp L LStar h p θ g x) := by
  let u : X → EuclideanSpace ℝ (Fin m) := fun z ↦ (p θ z)⁻¹ • L (p θ) z
  let V : X → EuclideanSpace ℝ (Fin m) := fun z ↦ yHess h z (u z) (steinDiff L p θ g z)
  have hprob : IsProbabilityMeasure (modelMeasure μ (p θ)) :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hp_meas : Measurable (p θ) := hp.measurable hθ
  have hp_nn : 0 ≤ᵐ[μ] p θ := Eventually.of_forall fun z ↦ (hp.pos hθ z).le
  have hint_LStar : Integrable (fun x ↦ (f x * p θ x) * LStar V x) μ := by
    have hmul : Integrable (fun x ↦ f x * LStar V x) (modelMeasure μ (p θ)) :=
      hf.1.integrable_mul hg.2.2.2.1
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hp_meas.aemeasurable hp_nn] at hmul
    exact hmul.congr (Eventually.of_forall fun x ↦ by simp only [smul_eq_mul]; ring)
  have hint_inner : Integrable (fun x ↦ p θ x * (f x * ⟪V x, u x⟫_ℝ)) μ := by
    have hmul : Integrable (fun x ↦ f x * ⟪V x, u x⟫_ℝ) (modelMeasure μ (p θ)) :=
      hf.1.integrable_mul hg.2.2.2.2.1
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hp_meas.aemeasurable hp_nn] at hmul
    simpa only [smul_eq_mul] using hmul
  have hint_DF : Integrable (fun x ↦ p θ x * ⟪V x, steinDiff L p θ f x⟫_ℝ) μ :=
    integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp hp hθ hY hL hLStar hL_meas hpθ
      huY hConcave hDiff hyGradDiff hH_meas hg hf
  have hLfp_eq : ∀ x, ⟪V x, L (fun z ↦ f z * p θ z) x⟫_ℝ =
      p θ x * ⟪V x, steinDiff L p θ f x⟫_ℝ + p θ x * (f x * ⟪V x, u x⟫_ℝ) := fun x ↦ by
    have hp_pos : p θ x ≠ 0 := (hp.pos hθ x).ne'
    have hLx : L (fun z ↦ f z * p θ z) x = p θ x • steinDiff L p θ f x + (p θ x * f x) • u x := by
      dsimp only [u]
      rw [steinDiff_def, smul_smul, mul_inv_cancel₀ hp_pos, one_smul, smul_smul,
        mul_comm (p θ x) (f x), mul_assoc, mul_inv_cancel₀ hp_pos, mul_one, sub_add_cancel]
    rw [hLx, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hadj_eq := hAdj (fun z ↦ f z * p θ z) hf.2.1 V hg.2.2.1 hint_LStar
    (by simp_rw [hLfp_eq]; exact hint_DF.add hint_inner)
  simp_rw [hLfp_eq] at hadj_eq
  rw [integral_add hint_DF hint_inner] at hadj_eq
  have hOp : densityExpect μ (p θ) (fun x ↦ f x * steinOp L LStar h p θ g x) =
      (∫ x, (f x * p θ x) * LStar V x ∂μ) - ∫ x, p θ x * (f x * ⟪V x, u x⟫_ℝ) ∂μ := by
    have hsplit : (fun x ↦ p θ x * (f x * steinOp L LStar h p θ g x)) =
        fun x ↦ (f x * p θ x) * LStar V x - p θ x * (f x * ⟪V x, u x⟫_ℝ) := by
      ext x; simp only [steinOp_def, V, u]; ring
    rw [densityExpect_def, hsplit, integral_sub hint_LStar hint_inner]
  rw [dirichletForm_symm μ hY L h p θ f g huY hDiff hyGradDiff, dirichletForm_def, hOp, hadj_eq]
  simp only [densityExpect_def, V, u]; ring

/-- **Lemma (`\label{lem:SteinFormSymmetry}`, left operator form).** For all `f, g ∈ domSteinOp`,
`E_θ(f, g) = -E_θ[g(X) A_θ f(X)]`. -/
theorem dirichletForm_eq_neg_densityExpect_steinOp_left [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {f g : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    dirichletForm μ L h p θ f g =
      -densityExpect μ (p θ) (fun x ↦ g x * steinOp L LStar h p θ f x) := by
  rw [dirichletForm_symm μ hY L h p θ f g huY hDiff hyGradDiff,
    dirichletForm_eq_neg_densityExpect_steinOp hp hθ hY hL hLStar hAdj hL_meas hpθ huY hConcave
      hDiff hyGradDiff hH_meas hg hf]

end DirichletForm

section SteinScoreAndKernels

variable {X : Type*} {d m : ℕ}

/-- **Definition.** A function `ψ ∈ domSteinOp` is a Stein score
function for coordinate `j` at `θ` if `A_θ ψ = -∂_{θ_j} log p_θ` `μ`-a.e. and
`E_θ[ψ(X)] = 0`. -/
def IsSteinScore [MeasurableSpace X] (μ : Measure X) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (ψ : X → ℝ) : Prop :=
  ψ ∈ domSteinOp μ p domL L domLStar LStar h θ ∧
    steinOp L LStar h p θ ψ =ᵐ[μ] (fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) ∧
    densityExpect μ (p θ) ψ = 0

theorem isSteinScore_def [MeasurableSpace X] (μ : Measure X) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (ψ : X → ℝ) :
    IsSteinScore μ p domL L domLStar LStar h θ j ψ ↔
      ψ ∈ domSteinOp μ p domL L domLStar LStar h θ ∧
        steinOp L LStar h p θ ψ =ᵐ[μ] (fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) ∧
        densityExpect μ (p θ) ψ = 0 := Iff.rfl

theorem IsSteinScore.mem_domSteinOp [MeasurableSpace X] {μ : Measure X}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {j : Fin d} {ψ : X → ℝ}
    (hψ : IsSteinScore μ p domL L domLStar LStar h θ j ψ) :
    ψ ∈ domSteinOp μ p domL L domLStar LStar h θ := hψ.1

theorem IsSteinScore.steinOp_ae_eq [MeasurableSpace X] {μ : Measure X}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {j : Fin d} {ψ : X → ℝ}
    (hψ : IsSteinScore μ p domL L domLStar LStar h θ j ψ) :
    steinOp L LStar h p θ ψ =ᵐ[μ] (fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) :=
  hψ.2.1

theorem IsSteinScore.densityExpect_eq_zero [MeasurableSpace X] {μ : Measure X}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {j : Fin d} {ψ : X → ℝ}
    (hψ : IsSteinScore μ p domL L domLStar LStar h θ j ψ) :
    densityExpect μ (p θ) ψ = 0 := hψ.2.2

/-- **Assumption.** For every `θ ∈ Θ` and
`f ∈ domSteinOp`, `E_θ(f, f) = 0` only if `f` is `μ`-almost everywhere constant. -/
def HasSteinFormKernel [MeasurableSpace X] (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ) :
    Prop :=
  ∀ θ ∈ Θ, ∀ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
    dirichletForm μ L h p θ f f = 0 → ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c

theorem hasSteinFormKernel_def [MeasurableSpace X] (μ : Measure X)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (domL : Set (X → ℝ)) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ) :
    HasSteinFormKernel μ Θ p domL L domLStar LStar h ↔
      ∀ θ ∈ Θ, ∀ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
        dirichletForm μ L h p θ f f = 0 → ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := Iff.rfl

/-- **Assumption.** For every `θ ∈ Θ` and measurable `f` with
`f * p θ ∈ domL`, `D_θ f = 0` `μ`-a.e. if and only if `f` is `μ`-a.e. constant. -/
def HasDKernel [MeasurableSpace X] (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ θ ∈ Θ, ∀ f : X → ℝ, AEStronglyMeasurable f μ → (fun z ↦ f z * p θ z) ∈ domL →
    ((steinDiff L p θ f =ᵐ[μ] 0) ↔ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c)

theorem hasDKernel_def [MeasurableSpace X] (μ : Measure X) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) :
    HasDKernel μ Θ p domL L ↔
      ∀ θ ∈ Θ, ∀ f : X → ℝ, AEStronglyMeasurable f μ → (fun z ↦ f z * p θ z) ∈ domL →
        ((steinDiff L p θ f =ᵐ[μ] 0) ↔ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c) := Iff.rfl

/-- **Proposition (`\label{proposition:SuffCondForAsm}`, Part 1).** Assumption
`\label{assumption:DKernel}` implies `L`-identifiability (`HasLIdentifiability`). -/
theorem hasLIdentifiability_of_hasDKernel [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    (hp : IsParametricDensityModel μ Θ p) (hpDom : ∀ θ ∈ Θ, p θ ∈ domL)
    (hDK : HasDKernel μ Θ p domL L) : HasLIdentifiability μ Θ p L := by
  intro θ hθ θStar hθStar
  refine ⟨fun hu ↦ ?_, by rintro rfl; rfl⟩
  let f : X → ℝ := fun z ↦ p θStar z / p θ z
  have hf_meas : AEStronglyMeasurable f μ :=
    ((hp.measurable hθStar).div (hp.measurable hθ)).aestronglyMeasurable
  have hf_dom : (fun z ↦ f z * p θ z) ∈ domL := by
    rw [show (fun z ↦ f z * p θ z) = p θStar from
      funext fun z ↦ div_mul_cancel₀ (p θStar z) (hp.pos hθ z).ne']
    exact hpDom θStar hθStar
  have hDf : steinDiff L p θ f =ᵐ[μ] 0 := by
    filter_upwards [hu] with z hz
    rw [steinDiff_densityRatio L p (fun w ↦ (hp.pos hθ w).ne')
      (fun w ↦ (hp.pos hθStar w).ne') z, sub_eq_zero.mpr hz.symm, smul_zero]; rfl
  obtain ⟨c, hfc⟩ := (hDK θ hθ f hf_meas hf_dom).mp hDf
  have hp_eq_mul : p θStar =ᵐ[μ] fun z ↦ c * p θ z := by
    filter_upwards [hfc] with z hz
    exact (div_eq_iff (hp.pos hθ z).ne').mp (hz : p θStar z / p θ z = c)
  have hc1 : c = 1 := by
    have h1 := hp.integral_eq_one hθStar
    rw [integral_congr_ae hp_eq_mul, integral_const_mul, hp.integral_eq_one hθ, mul_one] at h1
    exact h1
  exact ((hp.ae_eq_iff hθStar hθ).mp (hp_eq_mul.mono fun z hz ↦ by
    simpa only [hc1, one_mul] using hz)).symm

private lemma aestronglyMeasurable_of_memLp_modelMeasure [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x)
    (hprob : IsProbabilityMeasure (modelMeasure μ q)) {f : X → ℝ}
    (hf : MemLp f 2 (modelMeasure μ q)) : AEStronglyMeasurable f μ := by
  have hf1 : Integrable f (modelMeasure μ q) := hf.integrable one_le_two
  rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hq_meas.aemeasurable (Eventually.of_forall fun x ↦ (hq_pos x).le)] at hf1
  exact (hq_meas.aemeasurable.inv.aestronglyMeasurable.mul hf1.aestronglyMeasurable).congr
    (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ (hq_pos x).ne' (f x))

theorem integrable_mul_of_memLp_modelMeasure [MeasurableSpace X] {μ : Measure X}
    {q f : X → ℝ} (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x)
    (hprob : IsProbabilityMeasure (modelMeasure μ q)) (hf : MemLp f 2 (modelMeasure μ q)) :
    Integrable (fun z ↦ q z * f z) μ := by
  have hf1 : Integrable f (modelMeasure μ q) := hf.integrable one_le_two
  rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hq_meas.aemeasurable (Eventually.of_forall fun z ↦ (hq_pos z).le)] at hf1
  simpa only [smul_eq_mul] using hf1

theorem densityExpect_mul_of_memLp [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x)
    {f g : X → ℝ} (hf : MemLp f 2 (modelMeasure μ q)) (hg : MemLp g 2 (modelMeasure μ q)) :
    Integrable (fun x ↦ q x * (f x * g x)) μ := by
  have hmul : Integrable (fun x ↦ f x * g x) (modelMeasure μ q) := hf.integrable_mul hg
  rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    hq_meas.aemeasurable (Eventually.of_forall fun z ↦ (hq_pos z).le)] at hmul
  simpa only [smul_eq_mul] using hmul

/-- **Proposition (`\label{proposition:SuffCondForAsm}`, Part 2).** When `y ↦ h x y` is strictly
concave (`IsNegDef`), Assumption `\label{assumption:DKernel}` implies Assumption
`\label{assumption:SteinFormKernel}`. -/
theorem hasSteinFormKernel_of_hasDKernel [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : IsParametricDensityModel μ Θ p) (huY : ∀ θ ∈ Θ, ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y)
    (hNegDef : IsNegDef h Y) (hDK : HasDKernel μ Θ p domL L) :
    HasSteinFormKernel μ Θ p domL L domLStar LStar h := by
  intro θ hθ f hf hEff
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hf_meas := aestronglyMeasurable_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ)
    hprob hf.1
  let g : X → ℝ := fun z ↦
    -⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z), steinDiff L p θ f z⟫_ℝ
  have hg_int : Integrable (fun z ↦ p θ z * g z) μ := by
    rw [show (fun z ↦ p θ z * g z) = fun z ↦ -(p θ z *
        ⟪yHess h z ((p θ z)⁻¹ • L (p θ) z) (steinDiff L p θ f z), steinDiff L p θ f z⟫_ℝ) from
      funext fun z ↦ by simp only [g, mul_neg]]
    exact hf.2.2.2.2.2.neg
  have hg_exp : densityExpect μ (p θ) g = 0 := by
    rw [dirichletForm_def, neg_eq_zero] at hEff
    simpa only [g, densityExpect_neg, neg_eq_zero] using hEff
  have hg_ae : g =ᵐ[μ] 0 := (densityExpect_eq_zero_iff_of_nonneg (hp.pos hθ) hg_int
    fun z ↦ neg_nonneg.mpr ((hNegDef z _ (huY θ hθ z)).nonpos (steinDiff L p θ f z))).mp hg_exp
  exact (hDK θ hθ f hf_meas hf.2.1).mp <| hg_ae.mono fun z hz ↦
    ((hNegDef z _ (huY θ hθ z)).eq_zero_iff (steinDiff L p θ f z)).mp (neg_eq_zero.mp hz)

/-- **Definition.** The Dirichlet form `E_θ` satisfies a
Poincaré inequality with constant `α > 0` if `(1 / α) * Var_θ[f(X)] ≤ E_θ(f, f)` for all
`f ∈ domSteinOp`. -/
def HasPoincareInequality [MeasurableSpace X] (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) : Prop :=
  0 < α ∧ ∀ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
    (1 / α) * Var[f; modelMeasure μ (p θ)] ≤ dirichletForm μ L h p θ f f

theorem hasPoincareInequality_def [MeasurableSpace X] (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    HasPoincareInequality μ p domL L domLStar LStar h θ α ↔
      0 < α ∧ ∀ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
        (1 / α) * Var[f; modelMeasure μ (p θ)] ≤ dirichletForm μ L h p θ f f := Iff.rfl

private lemma ae_eq_of_ae_eq_modelMeasure [MeasurableSpace X] {μ : Measure X}
    {q f g : X → ℝ} (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x)
    (hfg : f =ᵐ[modelMeasure μ q] g) : f =ᵐ[μ] g :=
  ((ae_withDensity_iff hq_meas.ennreal_ofReal).mp hfg).mono fun x hx ↦
    hx (ENNReal.ofReal_pos.mpr (hq_pos x)).ne'

/-- A Poincaré inequality at every `θ ∈ Θ` implies Assumption `\label{assumption:SteinFormKernel}`.
-/
theorem hasSteinFormKernel_of_hasPoincareInequality [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hp : IsParametricDensityModel μ Θ p)
    (hPoincare : ∀ θ ∈ Θ, ∃ α : ℝ, HasPoincareInequality μ p domL L domLStar LStar h θ α) :
    HasSteinFormKernel μ Θ p domL L domLStar LStar h := by
  intro θ hθ f hf hEff
  obtain ⟨α, hα, hPI⟩ := hPoincare θ hθ
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hVar_le : (1 / α) * Var[f; modelMeasure μ (p θ)] ≤ 0 := hEff ▸ hPI f hf
  have hVar_le0 : Var[f; modelMeasure μ (p θ)] ≤ 0 := by
    by_contra! hpos
    exact absurd hVar_le (not_le_of_gt (mul_pos (one_div_pos.mpr hα) hpos))
  exact ⟨(modelMeasure μ (p θ))[f], ae_eq_of_ae_eq_modelMeasure (hp.measurable hθ) (hp.pos hθ)
    (ae_eq_integral_of_variance_eq_zero hf.1 (le_antisymm hVar_le0 (variance_nonneg _ _)))⟩

/-- **Lemma.** Under Assumption
`\label{assumption:SteinFormKernel}`, `A_θ f = 0` `μ`-a.e. if and only if `f` is `μ`-a.e.
constant for `f ∈ domSteinOp`. -/
theorem steinOp_ae_eq_zero_iff_const [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    (hKernel : HasSteinFormKernel μ Θ p domL L domLStar LStar h)
    {f : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (steinOp L LStar h p θ f =ᵐ[μ] 0) ↔ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  refine ⟨fun hA0 ↦ hKernel θ hθ f hf ?_, ?_⟩
  · rw [dirichletForm_eq_neg_densityExpect_steinOp hp hθ hY hL hLStar hAdj hL_meas hpθ huY
      hConcave hDiff hyGradDiff hH_meas hf hf]
    have hzero : (fun x ↦ p θ x * (f x * steinOp L LStar h p θ f x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hA0.mono fun x hx ↦ by simp [show steinOp L LStar h p θ f x = 0 from hx]
    rw [densityExpect_def, integral_congr_ae hzero, integral_zero, neg_zero]
  · rintro ⟨c, hfc⟩
    have hc_dom := domSteinOp.const_mem hp hθ hL hLStar (h := h) hpθ c
    exact (steinOp_ae_eq_of_isAEEqCongr hLCongr hLStarCongr h p θ hf.2.1 hc_dom.2.1
      hf.2.2.1 hc_dom.2.2.1 hfc).mono fun x hx ↦ by rw [hx, steinOp_const hL hLStar hpθ c x]; rfl

/-- **Corollary.** Under Assumption
`\label{assumption:SteinFormKernel}`, Stein score functions are uniquely determined `μ`-almost
everywhere. -/
theorem isSteinScore_ae_eq [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    (hKernel : HasSteinFormKernel μ Θ p domL L domLStar LStar h)
    {j : Fin d} {ψ₁ ψ₂ : X → ℝ} (hψ₁ : IsSteinScore μ p domL L domLStar LStar h θ j ψ₁)
    (hψ₂ : IsSteinScore μ p domL L domLStar LStar h θ j ψ₂) : ψ₁ =ᵐ[μ] ψ₂ := by
  have hsub_dom := domSteinOp.sub_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY hConcave
    hDiff hyGradDiff hH_meas hψ₁.mem_domSteinOp hψ₂.mem_domSteinOp
  have hA0 : steinOp L LStar h p θ (fun z ↦ ψ₁ z - ψ₂ z) =ᵐ[μ] 0 := by
    filter_upwards [hψ₁.steinOp_ae_eq, hψ₂.steinOp_ae_eq] with x hx₁ hx₂
    rw [steinOp_sub hL hLStar hψ₁.mem_domSteinOp.2.1 hψ₂.mem_domSteinOp.2.1
      hψ₁.mem_domSteinOp.2.2.1 hψ₂.mem_domSteinOp.2.2.1 x, hx₁, hx₂, sub_self]; rfl
  obtain ⟨c, hc⟩ := (steinOp_ae_eq_zero_iff_const hp hθ hY hL hLStar hLCongr hLStarCongr hAdj
    hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hKernel hsub_dom).mp hA0
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  have hc0 : c = 0 := by
    have hE1 : densityExpect μ (p θ) (fun z ↦ ψ₁ z - ψ₂ z) = 0 := by
      rw [densityExpect_sub μ
        (integrable_mul_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ) hprob
          hψ₁.mem_domSteinOp.1)
        (integrable_mul_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ) hprob
          hψ₂.mem_domSteinOp.1),
        hψ₁.densityExpect_eq_zero, hψ₂.densityExpect_eq_zero, sub_zero]
    have hE2 : densityExpect μ (p θ) (fun z ↦ ψ₁ z - ψ₂ z) = c := by
      have hmul : (fun z ↦ p θ z * (ψ₁ z - ψ₂ z)) =ᵐ[μ] fun z ↦ c * p θ z :=
        hc.mono fun z (hz : ψ₁ z - ψ₂ z = c) ↦
          show p θ z * (ψ₁ z - ψ₂ z) = c * p θ z by rw [hz, mul_comm]
      rw [densityExpect_def, integral_congr_ae hmul, integral_const_mul,
        hp.integral_eq_one hθ, mul_one]
    exact hE2.symm.trans hE1
  exact hc.mono fun z hz ↦ sub_eq_zero.mp (by simpa only [hc0] using hz)

end SteinScoreAndKernels

section ExistenceProposition

variable {X : Type*} {d m : ℕ}

/-- Every `f ∈ domSteinOp` has `A_θ f ∈ L²(p_θ)`. -/
theorem memLp_steinOp [MeasurableSpace X] {μ : Measure X}
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {f : X → ℝ}
    (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    MemLp (steinOp L LStar h p θ f) 2 (modelMeasure μ (p θ)) :=
  hf.2.2.2.1.sub hf.2.2.2.2.1

private lemma ae_eq_modelMeasure_of_ae_eq' [MeasurableSpace X] {μ : Measure X} {q : X → ℝ}
    (hq_meas : Measurable q) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    f =ᵐ[modelMeasure μ q] g := by
  rw [EventuallyEq, modelMeasure_def, ae_withDensity_iff hq_meas.ennreal_ofReal]
  exact hfg.mono fun x hx _ ↦ hx

theorem integral_modelMeasure_eq_densityExpect [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) (f : X → ℝ) :
    (∫ x, f x ∂(modelMeasure μ q)) = densityExpect μ q f := by
  rw [modelMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    hq_meas.aemeasurable (Eventually.of_forall fun x ↦ (hq_pos x).le)]
  simp only [smul_eq_mul, densityExpect_def]

/-- The domain of `A_θ` realized as a linear submodule of `Lp ℝ 2 (modelMeasure μ (p θ))`. -/
def steinOpDomain [MeasurableSpace X] (μ : Measure X)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ) :
    Submodule ℝ (Lp ℝ 2 (modelMeasure μ (p θ))) where
  carrier := {F : Lp ℝ 2 (modelMeasure μ (p θ)) |
    ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ, (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] F}
  zero_mem' := ⟨0, domSteinOp.zero_mem hp hθ hL hLStar hpθ,
    (Lp.coeFn_zero ℝ 2 (modelMeasure μ (p θ))).symm⟩
  add_mem' := by
    rintro F G ⟨f, hf, hff⟩ ⟨g, hg, hgg⟩
    refine ⟨fun z ↦ f z + g z, domSteinOp.add_mem_of_concaveOn hp hθ hY hL hLStar hL_meas
      hpθ huY hConcave hDiff hyGradDiff hH_meas hf hg, ?_⟩
    filter_upwards [hff, hgg, Lp.coeFn_add F G] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.add_apply]
  smul_mem' := by
    rintro c F ⟨f, hf, hff⟩
    refine ⟨fun z ↦ c * f z, domSteinOp.smul_mem hL hLStar c hf, ?_⟩
    filter_upwards [hff, Lp.coeFn_smul c F] with x h1 h2
    simp only [h1, h2, Pi.smul_apply, smul_eq_mul]

private lemma toLp_steinOp_congr [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (f g : X → ℝ) (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hg : g ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hfg : (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] g) :
    (memLp_steinOp hf).toLp (steinOp L LStar h p θ f) =
      (memLp_steinOp hg).toLp (steinOp L LStar h p θ g) := by
  have hA := ae_eq_modelMeasure_of_ae_eq' (hp.measurable hθ) <|
    steinOp_ae_eq_of_isAEEqCongr hLCongr hLStarCongr h p θ hf.2.1 hg.2.1 hf.2.2.1 hg.2.2.1
      (ae_eq_of_ae_eq_modelMeasure (hp.measurable hθ) (hp.pos hθ) hfg)
  ext1
  filter_upwards [(memLp_steinOp hf).coeFn_toLp, (memLp_steinOp hg).coeFn_toLp, hA]
    with x h1 h2 h3
  change (memLp_steinOp hf).toLp (steinOp L LStar h p θ f) x =
    (memLp_steinOp hg).toLp (steinOp L LStar h p θ g) x
  rw [h1, h2, h3]

/-- The unbounded Stein operator `A_θ` on `Lp ℝ 2 (modelMeasure μ (p θ))` realized as a
`LinearPMap`. -/
noncomputable def steinOpPMap [MeasurableSpace X] (μ : Measure X)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ) :
    Lp ℝ 2 (modelMeasure μ (p θ)) →ₗ.[ℝ] Lp ℝ 2 (modelMeasure μ (p θ)) where
  domain := steinOpDomain μ p hp hθ hY domL L domLStar LStar h hL hLStar hL_meas hpθ huY
    hConcave hDiff hyGradDiff hH_meas
  toFun :=
    { toFun := fun F ↦
        let hEx : ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (F : Lp ℝ 2 (modelMeasure μ (p θ))) := F.2
        (memLp_steinOp (Classical.choose_spec hEx).1).toLp
          (steinOp L LStar h p θ (Classical.choose hEx))
      map_add' := fun F G ↦ by
        have hF : ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (F : Lp ℝ 2 (modelMeasure μ (p θ))) := F.2
        have hG : ∃ g ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (g : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (G : Lp ℝ 2 (modelMeasure μ (p θ))) := G.2
        have hFG : ∃ fg ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (fg : X → ℝ) =ᵐ[modelMeasure μ (p θ)]
              ((F + G : _) : Lp ℝ 2 (modelMeasure μ (p θ))) := (F + G).2
        let f := Classical.choose hF; have hf := (Classical.choose_spec hF).1
        let g := Classical.choose hG; have hg := (Classical.choose_spec hG).1
        let fg := Classical.choose hFG; have hfg := (Classical.choose_spec hFG).1
        have hadd := domSteinOp.add_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY
          hConcave hDiff hyGradDiff hH_meas hf hg
        have hae : (fg : X → ℝ) =ᵐ[modelMeasure μ (p θ)] fun z ↦ f z + g z := by
          filter_upwards [(Classical.choose_spec hFG).2, (Classical.choose_spec hF).2,
            (Classical.choose_spec hG).2, Lp.coeFn_add (F : Lp ℝ 2 (modelMeasure μ (p θ)))
            (G : Lp ℝ 2 (modelMeasure μ (p θ)))] with x h1 h2 h3 h4
          dsimp only [fg, f, g]; rw [h1, h2, h3]; exact h4
        rw [toLp_steinOp_congr hp hθ hLCongr hLStarCongr fg (fun z ↦ f z + g z) hfg hadd hae]
        ext1
        filter_upwards [(memLp_steinOp hadd).coeFn_toLp,
          Lp.coeFn_add ((memLp_steinOp hf).toLp (steinOp L LStar h p θ f))
            ((memLp_steinOp hg).toLp (steinOp L LStar h p θ g)),
          (memLp_steinOp hf).coeFn_toLp, (memLp_steinOp hg).coeFn_toLp] with x h1 h2 h3 h4
        change (memLp_steinOp hadd).toLp (steinOp L LStar h p θ (fun z ↦ f z + g z)) x =
          (((memLp_steinOp hf).toLp (steinOp L LStar h p θ f) +
            (memLp_steinOp hg).toLp (steinOp L LStar h p θ g) : Lp ℝ 2 (modelMeasure μ (p θ)))) x
        rw [h1, h2, Pi.add_apply, h3, h4, steinOp_add hL hLStar hf.2.1 hg.2.1 hf.2.2.1 hg.2.2.1 x]
      map_smul' := fun c F ↦ by
        have hF : ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (F : Lp ℝ 2 (modelMeasure μ (p θ))) := F.2
        have hcF : ∃ cf ∈ domSteinOp μ p domL L domLStar LStar h θ,
            (cf : X → ℝ) =ᵐ[modelMeasure μ (p θ)]
              ((c • F : _) : Lp ℝ 2 (modelMeasure μ (p θ))) := (c • F).2
        let f := Classical.choose hF; have hf := (Classical.choose_spec hF).1
        let cf := Classical.choose hcF; have hcf := (Classical.choose_spec hcF).1
        have hsmul := domSteinOp.smul_mem hL hLStar c hf
        have hae : (cf : X → ℝ) =ᵐ[modelMeasure μ (p θ)] fun z ↦ c * f z := by
          filter_upwards [(Classical.choose_spec hcF).2, (Classical.choose_spec hF).2,
            Lp.coeFn_smul c (F : Lp ℝ 2 (modelMeasure μ (p θ)))] with x h1 h2 h3
          dsimp only [cf, f]; rw [h1, h2]; exact h3
        rw [toLp_steinOp_congr hp hθ hLCongr hLStarCongr cf (fun z ↦ c * f z) hcf hsmul hae]
        ext1
        filter_upwards [(memLp_steinOp hsmul).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_steinOp hf).toLp (steinOp L LStar h p θ f)),
          (memLp_steinOp hf).coeFn_toLp] with x h1 h2 h3
        change (memLp_steinOp hsmul).toLp (steinOp L LStar h p θ (fun z ↦ c * f z)) x =
          ((c • (memLp_steinOp hf).toLp (steinOp L LStar h p θ f) :
            Lp ℝ 2 (modelMeasure μ (p θ)))) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, steinOp_smul hL hLStar c hf.2.1 hf.2.2.1 x] }

theorem steinOpPMap_apply [MeasurableSpace X] (μ : Measure X)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) (domL : Set (X → ℝ))
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))) (domLStar : Set (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {F : (steinOpPMap μ p hp hθ hY domL L domLStar LStar h hL hLStar hLCongr hLStarCongr
      hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas).domain}
    {f : X → ℝ} (hf : f ∈ domSteinOp μ p domL L domLStar LStar h θ)
    (hF : (f : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (F : Lp ℝ 2 (modelMeasure μ (p θ)))) :
    steinOpPMap μ p hp hθ hY domL L domLStar LStar h hL hLStar hLCongr hLStarCongr
      hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas F =
      (memLp_steinOp hf).toLp (steinOp L LStar h p θ f) := by
  have hEx : ∃ g ∈ domSteinOp μ p domL L domLStar LStar h θ,
      (g : X → ℝ) =ᵐ[modelMeasure μ (p θ)] (F : Lp ℝ 2 (modelMeasure μ (p θ))) := F.2
  exact toLp_steinOp_congr hp hθ hLCongr hLStarCongr (Classical.choose hEx) f
    (Classical.choose_spec hEx).1 hf ((Classical.choose_spec hEx).2.trans hF.symm)

/-- **Existence Proposition (Appendix B.2).** Suppose `E_θ` satisfies a Poincaré inequality with
constant `α > 0` and `A_θ` is self-adjoint on `Lp ℝ 2 (modelMeasure μ (p θ))`. Then for every
`j : Fin d` such that `-∂_{θ_j} log p_θ ∈ L²(p_θ)` and `E_θ[-∂_{θ_j} log p_θ(X)] = 0`, a Stein
score function `ψ` for coordinate `j` at `θ` exists. -/
theorem exists_isSteinScore_of_isSelfAdjoint [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    (hSA : IsSelfAdjoint (steinOpPMap μ p hp hθ hY domL L domLStar LStar h hL hLStar
      hLCongr hLStarCongr hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas))
    {α : ℝ} (hPoincare : HasPoincareInequality μ p domL L domLStar LStar h θ α) {j : Fin d}
    (hScoreLp : MemLp (fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) 2
      (modelMeasure μ (p θ)))
    (hScoreMean : densityExpect μ (p θ)
      (fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ) = 0) :
    ∃ ψ : X → ℝ, IsSteinScore μ p domL L domLStar LStar h θ j ψ := by
  let Pθ : Measure X := modelMeasure μ (p θ)
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθ
  let T := steinOpPMap μ p hp hθ hY domL L domLStar LStar h hL hLStar
    hLCongr hLStarCongr hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas
  let oneFun : X → ℝ := fun _ ↦ 1
  have hOneMem : MemLp oneFun 2 Pθ := memLp_const 1
  let oneLp : Lp ℝ 2 Pθ := hOneMem.toLp oneFun
  let V : Submodule ℝ (Lp ℝ 2 Pθ) := (innerSL ℝ oneLp).ker
  have hinner_one : ∀ F : Lp ℝ 2 Pθ, ⟪oneLp, F⟫_ℝ = ∫ x, F x ∂Pθ := fun F ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hOneMem.coeFn_toLp] with x hx
    simp only [oneLp, hx, oneFun, RCLike.inner_apply, conj_trivial, mul_one]
  have hTV : PaperLib.LinearPMap.range T ≤ V := by
    rintro y hy; obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
    change innerSL ℝ oneLp (T x) = 0; rw [innerSL_apply_apply, hinner_one]
    have hxEx : ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
        (f : X → ℝ) =ᵐ[Pθ] (x : Lp ℝ 2 Pθ) := x.2
    let f := Classical.choose hxEx; have hf := (Classical.choose_spec hxEx).1
    rw [steinOpPMap_apply μ p hp hθ hY domL L domLStar LStar h hL hLStar hLCongr hLStarCongr
        hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hf (Classical.choose_spec hxEx).2,
      integral_congr_ae (memLp_steinOp hf).coeFn_toLp,
      integral_modelMeasure_eq_densityExpect (hp.measurable hθ) (hp.pos hθ),
      densityExpect_steinOp_eq_zero hp hAdj hθ hpθ hf]
  have hAdjEq : T† = T := LinearPMap.isSelfAdjoint_def.mp hSA
  have hdom_eq : T†.domain = T.domain := congrArg LinearPMap.domain hAdjEq
  have hbound : ∀ g : T†.domain, (g : Lp ℝ 2 Pθ) ∈ V → ‖(g : Lp ℝ 2 Pθ)‖ ≤ α * ‖T† g‖ := by
    intro g hgV
    have hg_dom : (g : Lp ℝ 2 Pθ) ∈ T.domain := hdom_eq ▸ g.2
    have hTg_eq : T† g = T ⟨(g : Lp ℝ 2 Pθ), hg_dom⟩ := by
      revert g; rw [hAdjEq]; intro g _ _; rfl
    have hgEx : ∃ f ∈ domSteinOp μ p domL L domLStar LStar h θ,
        (f : X → ℝ) =ᵐ[Pθ] (g : Lp ℝ 2 Pθ) := hg_dom
    let f := Classical.choose hgEx; have hf := (Classical.choose_spec hgEx).1
    have hfg := (Classical.choose_spec hgEx).2
    have hmean_f : Pθ[f] = 0 := (integral_congr_ae hfg).trans ((hinner_one g).symm.trans hgV)
    have hVar_f : Var[f; Pθ] = ‖(g : Lp ℝ 2 Pθ)‖ ^ 2 := by
      rw [variance_of_integral_eq_zero hf.1.aemeasurable hmean_f]
      have hsq_eq : (fun x ↦ f x ^ 2) =ᵐ[Pθ] fun x ↦ ⟪(g : Lp ℝ 2 Pθ) x, (g : Lp ℝ 2 Pθ) x⟫_ℝ :=
        hfg.mono fun x hx ↦ by
          dsimp only [f]; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hsq_eq, ← L2.inner_def, real_inner_self_eq_norm_sq]
    have hTx : T ⟨(g : Lp ℝ 2 Pθ), hg_dom⟩ = (memLp_steinOp hf).toLp (steinOp L LStar h p θ f) :=
      steinOpPMap_apply μ p hp hθ hY domL L domLStar LStar h hL hLStar hLCongr hLStarCongr
        hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hf hfg
    have hDF_eq : dirichletForm μ L h p θ f f = -⟪(g : Lp ℝ 2 Pθ), T† g⟫_ℝ := by
      rw [dirichletForm_eq_neg_densityExpect_steinOp hp hθ hY hL hLStar hAdj hL_meas hpθ huY
        hConcave hDiff hyGradDiff hH_meas hf hf, hTg_eq, hTx]
      congr 1
      rw [← integral_modelMeasure_eq_densityExpect (hp.measurable hθ) (hp.pos hθ), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfg, (memLp_steinOp hf).coeFn_toLp] with x hx1 hx2
      dsimp only [f]; rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hmul_le : (1 / α) * ‖(g : Lp ℝ 2 Pθ)‖ ^ 2 ≤ ‖(g : Lp ℝ 2 Pθ)‖ * ‖T† g‖ := by
      have hPI := hPoincare.2 f hf; rw [hVar_f, hDF_eq] at hPI
      exact hPI.trans ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))
    by_cases hg0 : ‖(g : Lp ℝ 2 Pθ)‖ = 0
    · rw [hg0]; exact mul_nonneg hPoincare.1.le (norm_nonneg _)
    · have hg_pos : 0 < ‖(g : Lp ℝ 2 Pθ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      have hdiv : (1 / α) * ‖(g : Lp ℝ 2 Pθ)‖ ≤ ‖T† g‖ := by nlinarith
      calc ‖(g : Lp ℝ 2 Pθ)‖ = α * ((1 / α) * ‖(g : Lp ℝ 2 Pθ)‖) := by
            rw [← mul_assoc, mul_one_div_cancel hPoincare.1.ne', one_mul]
        _ ≤ α * ‖T† g‖ := mul_le_mul_of_nonneg_left hdiv hPoincare.1.le
  let targetFun : X → ℝ := fun x ↦ -partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ
  let fTarget : Lp ℝ 2 Pθ := hScoreLp.toLp targetFun
  have hfTarget : fTarget ∈ V := by
    change innerSL ℝ oneLp fTarget = 0
    rw [innerSL_apply_apply, hinner_one, integral_congr_ae hScoreLp.coeFn_toLp,
      integral_modelMeasure_eq_densityExpect (hp.measurable hθ) (hp.pos hθ)]
    exact hScoreMean
  obtain ⟨x, hx_eq, _⟩ := LinearPMap.exists_apply_eq_and_norm_le_of_adjoint_bound
    hSA.isClosed hSA.dense_domain (innerSL ℝ oneLp).isClosed_ker hTV hPoincare.1.le hbound hfTarget
  have hxEx : ∃ ψ₀ ∈ domSteinOp μ p domL L domLStar LStar h θ,
      (ψ₀ : X → ℝ) =ᵐ[Pθ] (x : Lp ℝ 2 Pθ) := x.2
  let ψ₀ := Classical.choose hxEx; have hψ₀_dom := (Classical.choose_spec hxEx).1
  have hTx_eq := steinOpPMap_apply μ p hp hθ hY domL L domLStar LStar h hL hLStar
    hLCongr hLStarCongr hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hψ₀_dom
    (Classical.choose_spec hxEx).2
  have hAψ₀_μ : steinOp L LStar h p θ ψ₀ =ᵐ[μ] targetFun := by
    refine ae_eq_of_ae_eq_modelMeasure (hp.measurable hθ) (hp.pos hθ) ?_
    filter_upwards [(memLp_steinOp hψ₀_dom).coeFn_toLp, hScoreLp.coeFn_toLp] with z hz1 hz2
    dsimp only [ψ₀, targetFun]; rw [← hz1, ← hz2]
    exact congrArg (fun F : Lp ℝ 2 Pθ ↦ F z) (hTx_eq.symm.trans hx_eq)
  let c : ℝ := densityExpect μ (p θ) ψ₀
  have hc_dom := domSteinOp.const_mem hp hθ hL hLStar (h := h) hpθ c
  refine ⟨fun z ↦ ψ₀ z - c,
    domSteinOp.sub_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY hConcave
      hDiff hyGradDiff hH_meas hψ₀_dom hc_dom, ?_, ?_⟩
  · exact hAψ₀_μ.mono fun z hz ↦ by
      rw [steinOp_sub hL hLStar hψ₀_dom.2.1 hc_dom.2.1 hψ₀_dom.2.2.1 hc_dom.2.2.1 z,
        steinOp_const hL hLStar hpθ c z, sub_zero]; exact hz
  · rw [densityExpect_sub μ
      (integrable_mul_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ) hprob hψ₀_dom.1)
      (integrable_mul_of_memLp_modelMeasure (hp.measurable hθ) (hp.pos hθ) hprob (memLp_const c))]
    rw [show densityExpect μ (p θ) (fun _ ↦ c) = c by
      rw [densityExpect_def, integral_mul_const, hp.integral_eq_one hθ, one_mul], sub_self]

end ExistenceProposition

section NormalScaleKernelExample

/-- Rapidly decaying continuously differentiable domain on `ℝ` for the score-matching operator
`L q = single 0 (deriv q)`. -/
def normalDomL : Set (ℝ → ℝ) :=
  {q | ContDiff ℝ 1 q ∧ ∃ a > 0, ∃ C ≥ 0, ∀ x : ℝ,
    |q x| ≤ C * Real.exp (-a * x ^ 2) ∧ |deriv q x| ≤ C * Real.exp (-a * x ^ 2)}

/-- Polynomially bounded continuously differentiable domain on `ℝ` for `LStar V = -(V 0)'`. -/
def normalDomLStar : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
  {V | ContDiff ℝ 1 (fun w ↦ V w 0) ∧ ∃ k : ℕ, ∃ C ≥ 0, ∀ x : ℝ,
    |V x 0| ≤ C * (1 + |x|) ^ k ∧ |deriv (fun w ↦ V w 0) x| ≤ C * (1 + |x|) ^ k}

/-- Score-matching differential operator `L q x = e_0 q'(x)` on `ℝ`. -/
def normalL (q : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (deriv q x)

@[simp, grind =] theorem normalL_def (q : ℝ → ℝ) (x : ℝ) :
    normalL q x = EuclideanSpace.single (0 : Fin 1) (deriv q x) := rfl

/-- Formal adjoint `LStar V x = -(V_0)'(x)` on `ℝ`. -/
def normalLStar (V : ℝ → EuclideanSpace ℝ (Fin 1)) (x : ℝ) : ℝ :=
  -deriv (fun w ↦ V w 0) x

@[simp, grind =] theorem normalLStar_def (V : ℝ → EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    normalLStar V x = -deriv (fun w ↦ V w 0) x := rfl

/-- Score-matching concave potential `h(x, y) = -‖y‖² / 2`. -/
def normalH (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * ‖y‖ ^ 2

@[simp, grind =] theorem normalH_def (x : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    normalH x y = -(1 / 2 : ℝ) * ‖y‖ ^ 2 := rfl

theorem integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ m * Real.exp (-b * x ^ 2)) volume := by
  let fPos : ℝ → ℝ := (Ioi 0).indicator fun x : ℝ ↦ x ^ (m : ℝ) * Real.exp (-b * x ^ 2)
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfPos : Integrable fPos volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hb hm).integrableOn.integrable_indicator measurableSet_Ioi
  have hfNeg : Integrable (fun x : ℝ ↦ fPos (-x)) volume :=
    ((Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hfPos
  refine (hfPos.add hfNeg).congr ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
    ae_iff.mpr (by rw [show {a : ℝ | ¬a ≠ 0} = {0} from by ext; simp, measure_singleton])
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h1 : fPos x = 0 := indicator_of_notMem (notMem_Ioi.mpr hlt.le) _
    have h2 : fPos (-x) = (-x) ^ (m : ℝ) * Real.exp (-b * (-x) ^ 2) :=
      indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr hlt)) _
    simp only [Pi.add_apply, h1, h2, zero_add, abs_of_neg hlt, Real.rpow_natCast, neg_sq]
  · have h1 : fPos x = x ^ (m : ℝ) * Real.exp (-b * x ^ 2) :=
      indicator_of_mem (mem_Ioi.mpr hgt) _
    have h2 : fPos (-x) = 0 := indicator_of_notMem (notMem_Ioi.mpr (neg_nonpos.mpr hgt.le)) _
    simp only [Pi.add_apply, h1, h2, add_zero, abs_of_pos hgt, Real.rpow_natCast]

theorem integrable_one_add_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ k * Real.exp (-b * x ^ 2)) volume := by
  have hsum : (fun x : ℝ ↦ (1 + |x|) ^ k * Real.exp (-b * x ^ 2)) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℝ) * (|x| ^ m * Real.exp (-b * x ^ 2)) := by
    ext x; rw [add_comm 1 |x|, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by simp only [one_pow, mul_one]; ring
  rw [hsum]
  exact integrable_finsetSum _ fun m _ ↦ (integrable_abs_pow_mul_exp_neg_mul_sq hb m).const_mul _

theorem normalScale_isLinearOp_L : IsLinearOp normalDomL normalL := by
  refine ⟨⟨contDiff_const, 1, zero_lt_one, 0, le_rfl, fun x ↦ by simp⟩,
    fun {q₁ q₂} hq₁ hq₂ ↦ ?_, fun c {q} hq ↦ ?_, fun {q₁ q₂} hq₁ hq₂ ↦ ?_, fun c {q} hq ↦ ?_⟩
  · obtain ⟨hcd₁, a₁, ha₁, C₁, hC₁, hb₁⟩ := hq₁
    obtain ⟨hcd₂, a₂, ha₂, C₂, hC₂, hb₂⟩ := hq₂
    refine ⟨hcd₁.add hcd₂, min a₁ a₂, lt_min ha₁ ha₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    have hexp₁ : Real.exp (-a₁ * x ^ 2) ≤ Real.exp (-min a₁ a₂ * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left a₁ a₂, sq_nonneg x])
    have hexp₂ : Real.exp (-a₂ * x ^ 2) ≤ Real.exp (-min a₁ a₂ * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right a₁ a₂, sq_nonneg x])
    refine ⟨(abs_add_le _ _).trans ?_, ?_⟩
    · calc |q₁ x| + |q₂ x|
          ≤ C₁ * Real.exp (-a₁ * x ^ 2) + C₂ * Real.exp (-a₂ * x ^ 2) :=
            add_le_add (hb₁ x).1 (hb₂ x).1
        _ ≤ C₁ * Real.exp (-min a₁ a₂ * x ^ 2) + C₂ * Real.exp (-min a₁ a₂ * x ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp₁ hC₁) (mul_le_mul_of_nonneg_left hexp₂ hC₂)
        _ = (C₁ + C₂) * Real.exp (-min a₁ a₂ * x ^ 2) := by ring
    · rw [deriv_add (hcd₁.differentiable one_ne_zero).differentiableAt
        (hcd₂.differentiable one_ne_zero).differentiableAt]
      calc |deriv q₁ x + deriv q₂ x| ≤ |deriv q₁ x| + |deriv q₂ x| := abs_add_le _ _
        _ ≤ C₁ * Real.exp (-a₁ * x ^ 2) + C₂ * Real.exp (-a₂ * x ^ 2) :=
            add_le_add (hb₁ x).2 (hb₂ x).2
        _ ≤ C₁ * Real.exp (-min a₁ a₂ * x ^ 2) + C₂ * Real.exp (-min a₁ a₂ * x ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp₁ hC₁) (mul_le_mul_of_nonneg_left hexp₂ hC₂)
        _ = (C₁ + C₂) * Real.exp (-min a₁ a₂ * x ^ 2) := by ring
  · obtain ⟨hcd, a, ha, C, hC, hb⟩ := hq
    refine ⟨contDiff_const.mul hcd, a, ha, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · change |c * q x| ≤ (|c| * C) * Real.exp (-a * x ^ 2)
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg c)
    · rw [deriv_const_smul _ (hcd.differentiable one_ne_zero).differentiableAt, smul_eq_mul,
        abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb x).2 (abs_nonneg c)
  · ext x i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [normalL, Pi.add_apply, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply,
      ↓reduceIte, deriv_add (hq₁.1.differentiable one_ne_zero).differentiableAt
        (hq₂.1.differentiable one_ne_zero).differentiableAt]
  · ext x i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [normalL, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte,
      deriv_const_smul _ (hq.1.differentiable one_ne_zero).differentiableAt]

theorem normalScale_isLinearOp_LStar : IsLinearOp normalDomLStar normalLStar := by
  refine ⟨⟨contDiff_const, 0, 0, le_rfl, fun x ↦ by simp⟩,
    fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} hV ↦ ?_, fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} hV ↦ ?_⟩
  · obtain ⟨hcd₁, k₁, C₁, hC₁, hb₁⟩ := hV₁
    obtain ⟨hcd₂, k₂, C₂, hC₂, hb₂⟩ := hV₂
    refine ⟨hcd₁.add hcd₂, max k₁ k₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    have hp₁ : (1 + |x|) ^ k₁ ≤ (1 + |x|) ^ max k₁ k₂ := pow_le_pow_right₀ h1x (le_max_left k₁ k₂)
    have hp₂ : (1 + |x|) ^ k₂ ≤ (1 + |x|) ^ max k₁ k₂ := pow_le_pow_right₀ h1x (le_max_right k₁ k₂)
    refine ⟨(abs_add_le _ _).trans ?_, ?_⟩
    · calc |V₁ x 0| + |V₂ x 0|
          ≤ C₁ * (1 + |x|) ^ k₁ + C₂ * (1 + |x|) ^ k₂ := add_le_add (hb₁ x).1 (hb₂ x).1
        _ ≤ C₁ * (1 + |x|) ^ max k₁ k₂ + C₂ * (1 + |x|) ^ max k₁ k₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hp₁ hC₁) (mul_le_mul_of_nonneg_left hp₂ hC₂)
        _ = (C₁ + C₂) * (1 + |x|) ^ max k₁ k₂ := by ring
    · rw [show (fun w ↦ (V₁ + V₂) w 0) = (fun w ↦ V₁ w 0) + (fun w ↦ V₂ w 0) from rfl,
        deriv_add (hcd₁.differentiable one_ne_zero).differentiableAt
          (hcd₂.differentiable one_ne_zero).differentiableAt]
      calc |deriv (fun w ↦ V₁ w 0) x + deriv (fun w ↦ V₂ w 0) x|
          ≤ |deriv (fun w ↦ V₁ w 0) x| + |deriv (fun w ↦ V₂ w 0) x| := abs_add_le _ _
        _ ≤ C₁ * (1 + |x|) ^ k₁ + C₂ * (1 + |x|) ^ k₂ := add_le_add (hb₁ x).2 (hb₂ x).2
        _ ≤ C₁ * (1 + |x|) ^ max k₁ k₂ + C₂ * (1 + |x|) ^ max k₁ k₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hp₁ hC₁) (mul_le_mul_of_nonneg_left hp₂ hC₂)
        _ = (C₁ + C₂) * (1 + |x|) ^ max k₁ k₂ := by ring
  · obtain ⟨hcd, k, C, hC, hb⟩ := hV
    refine ⟨contDiff_const.mul hcd, k, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · change |c * V x 0| ≤ (|c| * C) * (1 + |x|) ^ k
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg c)
    · rw [show (fun w ↦ (c • V) w 0) = fun w ↦ c * V w 0 from rfl,
        deriv_const_mul _ (hcd.differentiable one_ne_zero).differentiableAt, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb x).2 (abs_nonneg c)
  · ext x; simp only [normalLStar, Pi.add_apply]
    rw [show (fun w ↦ (V₁ w + V₂ w) 0) = (fun w ↦ V₁ w 0) + (fun w ↦ V₂ w 0) from rfl,
      deriv_add (hV₁.1.differentiable one_ne_zero).differentiableAt
        (hV₂.1.differentiable one_ne_zero).differentiableAt]; ring
  · ext x; simp only [normalLStar, Pi.smul_apply]
    rw [show (fun w ↦ (c • V w) 0) = fun w ↦ c * V w 0 from rfl,
      deriv_const_mul _ (hV.1.differentiable one_ne_zero).differentiableAt]; ring

theorem normalScale_isAdjointPair :
    IsAdjointPair volume normalDomL normalL normalDomLStar normalLStar := by
  intro q hq V hV _ _
  obtain ⟨hcdq, a, ha, C₁, hC₁, hbq⟩ := hq
  obtain ⟨hcdV, k, C₂, hC₂, hbV⟩ := hV
  have hdom : Integrable (fun x : ℝ ↦ (C₁ * C₂) * ((1 + |x|) ^ k * Real.exp (-a * x ^ 2))) volume :=
    (integrable_one_add_abs_pow_mul_exp_neg_mul_sq ha k).const_mul (C₁ * C₂)
  have huv' : Integrable (fun x : ℝ ↦ q x * deriv (fun w ↦ V w 0) x) volume :=
    hdom.mono' (hcdq.continuous.aestronglyMeasurable.mul
      (hcdV.continuous_deriv le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |q x| * |deriv (fun w ↦ V w 0) x|
            ≤ (C₁ * Real.exp (-a * x ^ 2)) * (C₂ * (1 + |x|) ^ k) :=
              mul_le_mul (hbq x).1 (hbV x).2 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
          _ = (C₁ * C₂) * ((1 + |x|) ^ k * Real.exp (-a * x ^ 2)) := by ring)
  have hu'v : Integrable (fun x : ℝ ↦ deriv q x * V x 0) volume :=
    hdom.mono' ((hcdq.continuous_deriv le_rfl).aestronglyMeasurable.mul
      hcdV.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |deriv q x| * |V x 0|
            ≤ (C₁ * Real.exp (-a * x ^ 2)) * (C₂ * (1 + |x|) ^ k) :=
              mul_le_mul (hbq x).2 (hbV x).1 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
          _ = (C₁ * C₂) * ((1 + |x|) ^ k * Real.exp (-a * x ^ 2)) := by ring)
  have huv : Integrable (fun x : ℝ ↦ q x * V x 0) volume :=
    hdom.mono' (hcdq.continuous.aestronglyMeasurable.mul hcdV.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |q x| * |V x 0|
            ≤ (C₁ * Real.exp (-a * x ^ 2)) * (C₂ * (1 + |x|) ^ k) :=
              mul_le_mul (hbq x).1 (hbV x).1 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
          _ = (C₁ * C₂) * ((1 + |x|) ^ k * Real.exp (-a * x ^ 2)) := by ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hcdq.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    (fun x _ ↦ (hcdV.differentiable one_ne_zero).differentiableAt.hasDerivAt) huv' hu'v huv
  have hLHS : (∫ x : ℝ, ⟪V x, normalL q x⟫_ℝ) = ∫ x : ℝ, deriv q x * V x 0 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [normalL, EuclideanSpace.inner_single_right, conj_trivial]
  have hRHS : (∫ x : ℝ, q x * normalLStar V x) = -∫ x : ℝ, q x * deriv (fun w ↦ V w 0) x := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [normalLStar, mul_neg]
  rw [hLHS, hRHS, hibp, neg_neg]

theorem poly_mul_normalDensity_mem_normalDomL {θ : ℝ} (hθ : 0 < θ) (c₀ c₂ : ℝ) :
    (fun x : ℝ ↦ (c₀ + c₂ * x ^ 2) * normalDensity θ x) ∈ normalDomL := by
  let f : ℝ → ℝ := fun x ↦ (c₀ + c₂ * x ^ 2) * normalDensity θ x
  have hcd : ContDiff ℝ 1 f := by
    change ContDiff ℝ 1 fun x : ℝ ↦
      (c₀ + c₂ * x ^ 2) * (Real.exp (-x ^ 2 / (2 * θ ^ 2)) / Real.sqrt (2 * Real.pi * θ ^ 2))
    fun_prop
  have hderiv : ∀ x : ℝ, deriv f x =
      (-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x) * normalDensity θ x := fun x ↦ by
    have hp' : HasDerivAt (normalDensity θ) ((-x / θ ^ 2) * normalDensity θ x) x := by
      have hq : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * θ ^ 2)) (-x / θ ^ 2) x :=
        ((hasDerivAt_pow 2 x).neg.div_const (2 * θ ^ 2)).congr_deriv
          (by field_simp [hθ.ne']; ring)
      refine (hq.exp.div_const (Real.sqrt (2 * Real.pi * θ ^ 2))).congr_deriv ?_
      rw [normalDensity_def]; ring
    have hpoly : HasDerivAt (fun z : ℝ ↦ c₀ + c₂ * z ^ 2) (2 * c₂ * x) x :=
      (((hasDerivAt_pow 2 x).const_mul c₂).const_add c₀).congr_deriv (by ring)
    rw [show f = (fun z ↦ c₀ + c₂ * z ^ 2) * normalDensity θ from rfl, (hpoly.mul hp').deriv]; ring
  let a : ℝ := 1 / (4 * θ ^ 2)
  have ha : 0 < a := by positivity
  have hbound_pow : ∀ m : ℕ, ∃ M ≥ 0, ∀ x : ℝ,
      |x| ^ m * Real.exp (-a * x ^ 2) ≤ M := fun m ↦ by
    let R : ℝ := max 1 ((m + 1 : ℝ) / a)
    have hR : 0 ≤ R := le_trans zero_le_one (le_max_left 1 _)
    refine ⟨R ^ m, pow_nonneg hR m, fun x ↦ ?_⟩
    have hy : 0 ≤ (a / (m + 1 : ℝ)) * x ^ 2 := by positivity
    have hexp_ge : 1 + (a / (m + 1 : ℝ)) * x ^ 2 ≤ Real.exp ((a / (m + 1 : ℝ)) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / (m + 1 : ℝ)) * x ^ 2)]
    have hpow_le : (1 + (a / (m + 1 : ℝ)) * x ^ 2) ^ m ≤ Real.exp (a * x ^ 2) := by
      calc (1 + (a / (m + 1 : ℝ)) * x ^ 2) ^ m
          ≤ Real.exp ((a / (m + 1 : ℝ)) * x ^ 2) ^ m := pow_le_pow_left₀ (by linarith) hexp_ge m
        _ = Real.exp ((m : ℝ) * ((a / (m + 1 : ℝ)) * x ^ 2)) := (Real.exp_nat_mul _ m).symm
        _ ≤ Real.exp (a * x ^ 2) := Real.exp_le_exp.mpr (by
            have hm1 : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
            have hle1 : (m : ℝ) / (m + 1 : ℝ) ≤ 1 :=
              (div_le_one (by positivity : (0 : ℝ) < m + 1)).mpr hm1
            calc (m : ℝ) * ((a / (m + 1 : ℝ)) * x ^ 2)
                = ((m : ℝ) / (m + 1 : ℝ)) * (a * x ^ 2) := by ring
              _ ≤ 1 * (a * x ^ 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
              _ = a * x ^ 2 := one_mul _)
    have hx_le : |x| ≤ R * (1 + (a / (m + 1 : ℝ)) * x ^ 2) := by
      have h1x : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have hR1 : (1 : ℝ) ≤ R := le_max_left 1 _
      have hRa : (m + 1 : ℝ) / a ≤ R := le_max_right 1 _
      have hterm2 : x ^ 2 ≤ R * ((a / (m + 1 : ℝ)) * x ^ 2) := by
        calc x ^ 2 = ((m + 1 : ℝ) / a) * ((a / (m + 1 : ℝ)) * x ^ 2) := by
              field_simp [ha.ne']
          _ ≤ R * ((a / (m + 1 : ℝ)) * x ^ 2) := mul_le_mul_of_nonneg_right hRa hy
      calc |x| ≤ 1 + x ^ 2 := h1x
        _ ≤ R * 1 + R * ((a / (m + 1 : ℝ)) * x ^ 2) := add_le_add (by linarith) hterm2
        _ = R * (1 + (a / (m + 1 : ℝ)) * x ^ 2) := by ring
    calc |x| ^ m * Real.exp (-a * x ^ 2)
        ≤ (R * (1 + (a / (m + 1 : ℝ)) * x ^ 2)) ^ m * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx_le m)
            (Real.exp_pos _).le
      _ = R ^ m * ((1 + (a / (m + 1 : ℝ)) * x ^ 2) ^ m * Real.exp (-a * x ^ 2)) := by
          rw [mul_pow, mul_assoc]
      _ ≤ R ^ m * (Real.exp (a * x ^ 2) * Real.exp (-a * x ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (pow_nonneg hR m)
      _ = R ^ m := by
          rw [← Real.exp_add, show a * x ^ 2 + -a * x ^ 2 = 0 from by ring, Real.exp_zero, mul_one]
  obtain ⟨M₀, hM₀, hm₀⟩ := hbound_pow 0
  obtain ⟨M₁, hM₁, hm₁⟩ := hbound_pow 1
  obtain ⟨M₂, hM₂, hm₂⟩ := hbound_pow 2
  obtain ⟨M₃, hM₃, hm₃⟩ := hbound_pow 3
  let S : ℝ := Real.sqrt (2 * Real.pi * θ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let N₁ : ℝ := |c₀| * M₀ + |c₂| * M₂
  let N₂ : ℝ := (|c₀| / θ ^ 2 + 2 * |c₂|) * M₁ + (|c₂| / θ ^ 2) * M₃
  let C : ℝ := (N₁ + N₂) / S
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  have hC : 0 ≤ C := by positivity
  refine ⟨hcd, a, ha, C, hC, fun x ↦ ?_⟩
  have hexp_split : Real.exp (-x ^ 2 / (2 * θ ^ 2)) =
      Real.exp (-a * x ^ 2) * Real.exp (-a * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; simp only [a]; ring
  have hp_bound : normalDensity θ x ≤ (Real.exp (-a * x ^ 2) * Real.exp (-a * x ^ 2)) / S := by
    rw [normalDensity_def, hexp_split]
  have hp_pos : 0 < normalDensity θ x := normalDensity_pos hθ x
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos hp_pos]
    have h1 : |c₀ + c₂ * x ^ 2| * Real.exp (-a * x ^ 2) ≤ N₁ := by
      calc |c₀ + c₂ * x ^ 2| * Real.exp (-a * x ^ 2)
          ≤ (|c₀| + |c₂| * |x| ^ 2) * Real.exp (-a * x ^ 2) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_pow])
        _ = |c₀| * (|x| ^ 0 * Real.exp (-a * x ^ 2)) +
            |c₂| * (|x| ^ 2 * Real.exp (-a * x ^ 2)) := by simp; ring
        _ ≤ N₁ := add_le_add (mul_le_mul_of_nonneg_left (hm₀ x) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hm₂ x) (abs_nonneg _))
    calc |c₀ + c₂ * x ^ 2| * normalDensity θ x
        ≤ |c₀ + c₂ * x ^ 2| * ((Real.exp (-a * x ^ 2) * Real.exp (-a * x ^ 2)) / S) :=
          mul_le_mul_of_nonneg_left hp_bound (abs_nonneg _)
      _ = ((|c₀ + c₂ * x ^ 2| * Real.exp (-a * x ^ 2)) / S) * Real.exp (-a * x ^ 2) := by ring
      _ ≤ (N₁ / S) * Real.exp (-a * x ^ 2) := by gcongr
      _ ≤ C * Real.exp (-a * x ^ 2) := by
          gcongr; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hN₂) hS_pos.le
  · rw [hderiv x, abs_mul, abs_of_pos hp_pos]
    have h2 : |-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| * Real.exp (-a * x ^ 2) ≤
        N₂ := by
      have hpoly_abs : |-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| ≤
          (|c₀| / θ ^ 2 + 2 * |c₂|) * |x| ^ 1 + (|c₂| / θ ^ 2) * |x| ^ 3 := by
        have hid : -c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x =
            (-(c₀ / θ ^ 2) + 2 * c₂) * x + (-(c₂ / θ ^ 2)) * x ^ 3 := by ring
        rw [hid]
        calc |(-(c₀ / θ ^ 2) + 2 * c₂) * x + (-(c₂ / θ ^ 2)) * x ^ 3|
            ≤ |(-(c₀ / θ ^ 2) + 2 * c₂) * x| + |(-(c₂ / θ ^ 2)) * x ^ 3| := abs_add_le _ _
          _ = |-(c₀ / θ ^ 2) + 2 * c₂| * |x| ^ 1 + |-(c₂ / θ ^ 2)| * |x| ^ 3 := by
              rw [abs_mul, abs_mul, pow_one, abs_pow]
          _ ≤ (|c₀| / θ ^ 2 + 2 * |c₂|) * |x| ^ 1 + (|c₂| / θ ^ 2) * |x| ^ 3 := by
              gcongr
              · exact (abs_add_le _ _).trans (by
                  rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hθ), abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 2)])
              · rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hθ)]
      calc |-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| * Real.exp (-a * x ^ 2)
          ≤ ((|c₀| / θ ^ 2 + 2 * |c₂|) * |x| ^ 1 + (|c₂| / θ ^ 2) * |x| ^ 3) *
              Real.exp (-a * x ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly_abs (Real.exp_pos _).le
        _ = (|c₀| / θ ^ 2 + 2 * |c₂|) * (|x| ^ 1 * Real.exp (-a * x ^ 2)) +
            (|c₂| / θ ^ 2) * (|x| ^ 3 * Real.exp (-a * x ^ 2)) := by ring
        _ ≤ N₂ := add_le_add (mul_le_mul_of_nonneg_left (hm₁ x) (by positivity))
            (mul_le_mul_of_nonneg_left (hm₃ x) (by positivity))
    calc |-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| * normalDensity θ x
        ≤ |-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| *
            ((Real.exp (-a * x ^ 2) * Real.exp (-a * x ^ 2)) / S) :=
          mul_le_mul_of_nonneg_left hp_bound (abs_nonneg _)
      _ = ((|-c₀ / θ ^ 2 * x + (2 * c₂ - c₂ / θ ^ 2 * x ^ 2) * x| * Real.exp (-a * x ^ 2)) / S) *
            Real.exp (-a * x ^ 2) := by ring
      _ ≤ (N₂ / S) * Real.exp (-a * x ^ 2) := by gcongr
      _ ≤ C * Real.exp (-a * x ^ 2) := by
          gcongr; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hN₁) hS_pos.le

theorem linear_single_mem_normalDomLStar (α : ℝ) :
    (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (α * x)) ∈ normalDomLStar := by
  have h0 : (fun w : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) (α * w)) 0) = fun w ↦ α * w := by
    ext w; simp [EuclideanSpace.single]
  rw [normalDomLStar, Set.mem_ofPred_eq, h0]
  refine ⟨contDiff_const.mul contDiff_id, 1, |α|, abs_nonneg α, fun x ↦ ?_⟩
  rw [pow_one, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
  rw [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg α),
    le_mul_of_one_le_right (abs_nonneg α) (le_add_of_nonneg_right (abs_nonneg x))⟩

theorem poly_memLp_normal {θ : ℝ} (hθ : 0 < θ) (a₀ a₁ a₂ : ℝ) :
    MemLp (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2) 2 (modelMeasure volume (normalDensity θ)) := by
  have hp_meas : Measurable (normalDensity θ) := by
    rw [show normalDensity θ = fun x : ℝ ↦
      Real.exp (-x ^ 2 / (2 * θ ^ 2)) / Real.sqrt (2 * Real.pi * θ ^ 2) from rfl]
    fun_prop
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2)
      (modelMeasure volume (normalDensity θ)) := by fun_prop
  rw [memLp_two_iff_integrable_sq haes, modelMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hp_meas.aemeasurable
      (Eventually.of_forall fun x ↦ (normalDensity_pos hθ x).le)]
  let b : ℝ := 1 / (2 * θ ^ 2)
  have hb : 0 < b := by positivity
  let S : ℝ := Real.sqrt (2 * Real.pi * θ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let C : ℝ := (|a₀| + |a₁| + |a₂|) ^ 2 / S
  refine ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb 4).const_mul C).mono'
    (hp_meas.aestronglyMeasurable.smul (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
  have h1x : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  have hsq1 : (1 : ℝ) ≤ (1 + |x|) ^ 2 := one_le_pow₀ h1x
  have hsq2 : |x| ≤ (1 + |x|) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ h1x (by decide))
  have hsq3 : |x| ^ 2 ≤ (1 + |x|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) 2
  have hpoly : |a₀ + a₁ * x + a₂ * x ^ 2| ≤ (|a₀| + |a₁| + |a₂|) * (1 + |x|) ^ 2 := by
    calc |a₀ + a₁ * x + a₂ * x ^ 2|
        ≤ |a₀| + |a₁| * |x| + |a₂| * |x| ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul]
          · rw [abs_mul, abs_pow]
      _ ≤ |a₀| * (1 + |x|) ^ 2 + |a₁| * (1 + |x|) ^ 2 + |a₂| * (1 + |x|) ^ 2 :=
          add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hsq1)
            (mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hsq3 (abs_nonneg _))
      _ = (|a₀| + |a₁| + |a₂|) * (1 + |x|) ^ 2 := by ring
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (normalDensity_pos hθ x),
    abs_of_nonneg (sq_nonneg _), normalDensity_def,
    show -x ^ 2 / (2 * θ ^ 2) = -b * x ^ 2 from by simp only [b]; ring]
  calc (Real.exp (-b * x ^ 2) / S) * (a₀ + a₁ * x + a₂ * x ^ 2) ^ 2
      = (Real.exp (-b * x ^ 2) / S) * |a₀ + a₁ * x + a₂ * x ^ 2| ^ 2 := by rw [sq_abs]
    _ ≤ (Real.exp (-b * x ^ 2) / S) * ((|a₀| + |a₁| + |a₂|) * (1 + |x|) ^ 2) ^ 2 := by gcongr
    _ = C * ((1 + |x|) ^ 4 * Real.exp (-b * x ^ 2)) := by simp only [C]; ring

/-- Concrete instantiation of Assumption `\label{assumption:DKernel}` on `(ℝ, volume)` for the
zero-mean normal scale family `p_θ(x) = exp(-x²/(2θ²)) / √(2πθ²)`. -/
theorem normalScale_hasDKernel :
    HasDKernel volume {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ 0}
      (fun θ x ↦ normalDensity (θ 0) x) normalDomL normalL := by
  intro θ (hθ : 0 < θ 0) f _ hfDom
  let pθ : ℝ → ℝ := fun z ↦ normalDensity (θ 0) z
  have hp_cd : ContDiff ℝ 1 pθ := by
    change ContDiff ℝ 1 fun z : ℝ ↦
      Real.exp (-z ^ 2 / (2 * (θ 0) ^ 2)) / Real.sqrt (2 * Real.pi * (θ 0) ^ 2)
    fun_prop
  have hf_eq : f = fun z ↦ (f z * pθ z) / pθ z :=
    funext fun z ↦ (mul_div_cancel_right₀ (f z) (normalDensity_pos hθ z).ne').symm
  have hf_cd : ContDiff ℝ 1 f := by
    rw [hf_eq]; exact hfDom.1.div hp_cd fun z ↦ (normalDensity_pos hθ z).ne'
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable one_ne_zero
  have hD_eq : ∀ z, steinDiff normalL (fun ϑ x ↦ normalDensity (ϑ 0) x) θ f z =
      EuclideanSpace.single (0 : Fin 1) (deriv f z) := fun z ↦ by
    have hpz : pθ z ≠ 0 := (normalDensity_pos hθ z).ne'
    have hmul : HasDerivAt (fun w ↦ f w * pθ w) (deriv f z * pθ z + f z * deriv pθ z) z :=
      (hf_diff z).hasDerivAt.mul (hp_cd.differentiable one_ne_zero z).hasDerivAt
    have hdm : deriv (fun w ↦ f w * pθ w) z = deriv f z * pθ z + f z * deriv pθ z := hmul.deriv
    rw [steinDiff_def]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [normalL, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte]
    change (pθ z)⁻¹ * (deriv (fun w ↦ f w * pθ w) z - f z * deriv pθ z) = deriv f z
    rw [hdm]; field_simp [hpz]; ring
  constructor
  · intro hD0
    have hderiv_ae : deriv f =ᵐ[volume] 0 := hD0.mono fun z hz ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
      simpa [hD_eq z, EuclideanSpace.single] using this
    have hderiv_eq : deriv f = 0 :=
      (Continuous.ae_eq_iff_eq volume (hf_cd.continuous_deriv le_rfl)
        continuous_zero).mp hderiv_ae
    exact ⟨f 0, Eventually.of_forall fun z ↦
      is_const_of_deriv_eq_zero hf_diff (congrFun hderiv_eq) z 0⟩
  · rintro ⟨c, hfc⟩
    have hf_const : f = fun _ ↦ c :=
      (Continuous.ae_eq_iff_eq volume hf_cd.continuous continuous_const).mp hfc
    refine Eventually.of_forall fun z ↦ ?_
    rw [hD_eq z, hf_const, deriv_const]; simp

/-- Concrete instantiation of `HasLIdentifiability` on the zero-mean normal scale family. -/
theorem normalScale_hasLIdentifiability :
    HasLIdentifiability volume {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ 0}
      (fun θ x ↦ normalDensity (θ 0) x) normalL :=
  hasLIdentifiability_of_hasDKernel isParametricDensityModel_normal
    (fun θ hθ ↦ by simpa using poly_mul_normalDensity_mem_normalDomL hθ 1 0)
    normalScale_hasDKernel

/-- Concrete instantiation of Assumption `\label{assumption:SteinFormKernel}` on the zero-mean
normal scale family. -/
theorem normalScale_hasSteinFormKernel :
    HasSteinFormKernel volume {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ 0}
      (fun θ x ↦ normalDensity (θ 0) x) normalDomL normalL normalDomLStar normalLStar
      normalH :=
  hasSteinFormKernel_of_hasDKernel isParametricDensityModel_normal (fun _ _ _ ↦ Set.mem_univ _)
    (isNegDef_neg_norm_sq Set.univ) normalScale_hasDKernel

end NormalScaleKernelExample

end Papers.arxiv_2610_29510

end

