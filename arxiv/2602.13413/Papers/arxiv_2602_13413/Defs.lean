module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Definitions, Algorithms, and Standing Assumptions for Stochastically Preconditioned SGD

This module formalizes the algorithms, standing assumptions, hyperparameter schedules, and
step-clipping operators for `arXiv:2602.13413v1` (*Why is Normalization Preferred? A Worst-Case
Complexity Theory for Stochastically Preconditioned SGD under Heavy-Tailed Noise*, Yuchen Fang,
James Demmel, and Javad Lavaei), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_13413.objInf`, `Papers.arxiv_2602_13413.initGap`: objective infimum
  `f_* = inf_x f(x)` and initial suboptimality gap `Δ = f(x₁) - f_*`.
* `Papers.arxiv_2602_13413.spsgdMomentum`, `Papers.arxiv_2602_13413.spsgdNormStep`,
  `Papers.arxiv_2602_13413.spsgdIterates`, `Papers.arxiv_2602_13413.spsgdMomentumErr`:
  Algorithm 1 (SPSGD with step normalization and momentum) and momentum error
  `ε_k = m_k - ∇f(x_k)`.
* `Papers.arxiv_2602_13413.knownParamMomentum`, `Papers.arxiv_2602_13413.knownParamStepsize`,
  `Papers.arxiv_2602_13413.unknownParamMomentum`,
  `Papers.arxiv_2602_13413.unknownParamStepsize`: parameter-known and parameter-unknown
  hyperparameter schedules.
* `Papers.arxiv_2602_13413.IsFilteredPBCM`, `Papers.arxiv_2602_13413.IsStepPBCM`,
  `Papers.arxiv_2602_13413.IsBoundedCondPrecond`,
  `Papers.arxiv_2602_13413.IsStepUniformPrecond`,
  `Papers.arxiv_2602_13413.IsUniformBoundedPrecond`: standing `p`-BCM gradient-noise and
  stochastic-preconditioner assumptions.
* `Papers.arxiv_2602_13413.clipThenPrecondGrad`, `Papers.arxiv_2602_13413.precondThenClipGrad`,
  `Papers.arxiv_2602_13413.clipThenPrecondStep`, `Papers.arxiv_2602_13413.precondThenClipStep`,
  `Papers.arxiv_2602_13413.clipUnbiasedErr`, `Papers.arxiv_2602_13413.clipBiasErr`,
  `Papers.arxiv_2602_13413.upsilon1`, `Papers.arxiv_2602_13413.upsilon2`,
  `Papers.arxiv_2602_13413.clipThenPrecondThreshold`,
  `Papers.arxiv_2602_13413.precondThenClipThreshold`: Clipping-Then-Preconditioning and
  Preconditioning-Then-Clipping updates, bias-variance decompositions, and thresholds.

## Source correspondence

* `sec/3_algo_design.tex` (`arXiv:2602.13413v1`): `\label{alg:nsgdm}`,
  `\label{thm:none-main}`.
* `sec/4_analysis.tex` (`arXiv:2602.13413v1`): `\label{assumption5}`, `\label{lemma:large_clip}`.
* `sec/appendix_C.tex` (`arXiv:2602.13413v1`): `\label{append_D}`, `\label{lemmac8}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for statement repairs in Section 4
and Appendix C).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Objective infimum, suboptimality gap, and `L`-smoothness bridge -/

section ObjectiveGap

variable {ι : Type*}

/-- Greatest lower bound `f_* = inf_x f(x)` of an objective `f : EuclideanSpace ℝ ι → ℝ`. -/
def objInf (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  sInf (Set.range f)

theorem objInf_def (f : EuclideanSpace ℝ ι → ℝ) :
    objInf f = sInf (Set.range f) := by rfl

@[simp, grind =]
theorem objInf_apply (f : EuclideanSpace ℝ ι → ℝ) :
    objInf f = sInf (Set.range f) := by rfl

/-- Initial suboptimality gap `Δ = f(x₁) - f_*` at initial iterate `x₁`. -/
def initGap (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) : ℝ :=
  f x₁ - objInf f

theorem initGap_def (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) :
    initGap f x₁ = f x₁ - objInf f := by rfl

@[simp, grind =]
theorem initGap_apply (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) :
    initGap f x₁ = f x₁ - sInf (Set.range f) := by rfl

/-- Under lower boundedness `BddBelow (Set.range f)`, `objInf f ≤ f x` for every `x`. -/
theorem objInf_le {f : EuclideanSpace ℝ ι → ℝ} (hbdd : BddBelow (Set.range f))
    (x : EuclideanSpace ℝ ι) : objInf f ≤ f x := by
  exact csInf_le hbdd ⟨x, rfl⟩

/-- Under lower boundedness `BddBelow (Set.range f)`, `f(x₁) - f(x) ≤ initGap f x₁` for all `x`. -/
theorem sub_le_initGap {f : EuclideanSpace ℝ ι → ℝ} (hbdd : BddBelow (Set.range f))
    (x₁ x : EuclideanSpace ℝ ι) : f x₁ - f x ≤ initGap f x₁ := by
  have h := objInf_le hbdd x
  rw [initGap_def]
  linarith

/-- Under lower boundedness `BddBelow (Set.range f)`, the initial gap `initGap f x₁` is
nonnegative. -/
theorem initGap_nonneg {f : EuclideanSpace ℝ ι → ℝ} (hbdd : BddBelow (Set.range f))
    (x₁ : EuclideanSpace ℝ ι) : 0 ≤ initGap f x₁ := by
  have h := objInf_le hbdd x₁
  rw [initGap_def]
  linarith

end ObjectiveGap

section ObjectiveSmoothness

variable {ι : Type*} [Fintype ι]

/-- If `initGap f x₁ = 0` for a lower-bounded `L`-smooth objective `f`, then `gradient f x₁ = 0`. -/
theorem gradient_eq_zero_of_initGap_eq_zero {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    (hbdd : BddBelow (Set.range f)) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {x₁ : EuclideanSpace ℝ ι} (hgap : initGap f x₁ = 0) :
    gradient f x₁ = 0 := by
  have hmin : IsMinOn f Set.univ x₁ := isMinOn_iff.mpr fun y _ ↦ by
    have hle := objInf_le hbdd y
    rw [initGap_def] at hgap
    linarith
  exact hsmooth.grad_eq_zero_of_isMin hmin

/-- Equivalence between `TauCeti.HasLipschitzGrad L f (gradient f)` (for `0 < L`) and global
differentiability with `L`-Lipschitz Euclidean gradient `gradient f`. -/
theorem hasLipschitzGrad_gradient_pos_iff {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hL : 0 < L) :
    TauCeti.HasLipschitzGrad L f (gradient f) ↔
      Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ ι, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  exact and_iff_right hL.le

end ObjectiveSmoothness

/-! ### Algorithm 1: SPSGD with step normalization and momentum -/

section MomentumRecursion

variable {Ω ι : Type*}

/-- Momentum sequence `m_k` of Algorithm 1 (1-indexed with `m_0 = gBar 1` and
`m_{k+1} = θ • m_k + (1 - θ) • gBar (k + 1)`). -/
def spsgdMomentum (θ : ℝ) (gBar : ℕ → Ω → EuclideanSpace ℝ ι) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0 => gBar 1
  | k + 1 => fun ω ↦ θ • spsgdMomentum θ gBar k ω + (1 - θ) • gBar (k + 1) ω

@[simp, grind =]
theorem spsgdMomentum_zero (θ : ℝ) (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    spsgdMomentum θ gBar 0 ω = gBar 1 ω := by rfl

@[simp, grind =]
theorem spsgdMomentum_succ (θ : ℝ) (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) (ω : Ω) :
    spsgdMomentum θ gBar (k + 1) ω =
      θ • spsgdMomentum θ gBar k ω + (1 - θ) • gBar (k + 1) ω := by rfl

/-- First momentum iterate `m_1` equals `gBar 1`. -/
theorem spsgdMomentum_one (θ : ℝ) (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    spsgdMomentum θ gBar 1 ω = gBar 1 ω := by
  rw [spsgdMomentum_succ, spsgdMomentum_zero, ← add_smul, add_sub_cancel, one_smul]

end MomentumRecursion

section NormalizedSPSGD

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single normalized preconditioned update `x - η * (D m / ‖D m‖)`. -/
def spsgdNormStep (η : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - (η / ‖D.toEuclideanLin m‖) • D.toEuclideanLin m

theorem spsgdNormStep_def (η : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) :
    spsgdNormStep η x D m = x - (η / ‖D.toEuclideanLin m‖) • D.toEuclideanLin m := by rfl

@[simp, grind =]
theorem spsgdNormStep_apply (η : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) :
    spsgdNormStep η x D m = x - (η / ‖D.toEuclideanLin m‖) • D.toEuclideanLin m := by rfl

/-- When `D m ≠ 0` and `0 ≤ η`, the normalized step has exact Euclidean norm `η`. -/
theorem norm_spsgdNormStep_sub_eq {η : ℝ} (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι)
    (D : Matrix ι ι ℝ) {m : EuclideanSpace ℝ ι} (hDm : D.toEuclideanLin m ≠ 0) :
    ‖spsgdNormStep η x D m - x‖ = η := by
  have hn : ‖D.toEuclideanLin m‖ ≠ 0 := norm_ne_zero_iff.mpr hDm
  rw [spsgdNormStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_nonneg hη, abs_norm, div_mul_cancel₀ _ hn]

/-- For every `m` (including `D m = 0`) and `0 ≤ η`, the normalized step satisfies
`‖spsgdNormStep η x D m - x‖ ≤ η`. -/
theorem norm_spsgdNormStep_sub_le {η : ℝ} (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι)
    (D : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ‖spsgdNormStep η x D m - x‖ ≤ η := by
  by_cases hDm : D.toEuclideanLin m = 0
  · simp [hDm, hη]
  · exact (norm_spsgdNormStep_sub_eq hη x D hDm).le

/-- Iterate trajectory `x_k` of Algorithm 1 (1-indexed with convention `x_0 = x_1` and
`x_{k+1} = spsgdNormStep η x_k D_k m_k` for `k ≥ 1`). -/
def spsgdIterates (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0 => fun _ ↦ x₁
  | 1 => fun _ ↦ x₁
  | k + 2 => fun ω ↦
      spsgdNormStep η (spsgdIterates x₁ θ η gBar D (k + 1) ω)
        (D (k + 1) ω) (spsgdMomentum θ gBar (k + 1) ω)

@[simp, grind =]
theorem spsgdIterates_zero (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) :
    spsgdIterates x₁ θ η gBar D 0 ω = x₁ := by rfl

@[simp, grind =]
theorem spsgdIterates_one (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) :
    spsgdIterates x₁ θ η gBar D 1 ω = x₁ := by rfl

@[simp, grind =]
theorem spsgdIterates_succ_of_pos (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) :
    spsgdIterates x₁ θ η gBar D (k + 1) ω =
      spsgdNormStep η (spsgdIterates x₁ θ η gBar D k ω)
        (D k ω) (spsgdMomentum θ gBar k ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Momentum estimation error `ε_k = m_k - ∇f(x_k)` along Algorithm 1. -/
def spsgdMomentumErr (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  spsgdMomentum θ gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω)

theorem spsgdMomentumErr_def (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    spsgdMomentumErr f x₁ θ η gBar D k ω =
      spsgdMomentum θ gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω) := by rfl

@[simp, grind =]
theorem spsgdMomentumErr_apply (f : EuclideanSpace ℝ ι → ℝ) (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ)
    (gBar : ℕ → Ω → EuclideanSpace ℝ ι) (D : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    spsgdMomentumErr f x₁ θ η gBar D k ω =
      spsgdMomentum θ gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω) := by rfl

end NormalizedSPSGD

section HyperparameterSchedules

/-- Parameter-known momentum schedule
`θ = 1 - min(1, max((Δ L / (σ^2 T))^(p / (3p - 2)), T^(-p / (2p - 1))))` (taking the `σ → 0⁺`
limit `0` at `σ = 0` so division by `σ ^ 2` never evaluates to `0`). -/
def knownParamMomentum (Δ L σ p : ℝ) (T : ℕ) : ℝ :=
  if σ = 0 then 0
  else
    1 - min 1 (max ((Δ * L / (σ ^ 2 * (T : ℝ))) ^ (p / (3 * p - 2)))
      ((T : ℝ) ^ (-p / (2 * p - 1))))

theorem knownParamMomentum_def (Δ L σ p : ℝ) (T : ℕ) :
    knownParamMomentum Δ L σ p T =
      if σ = 0 then 0
      else
        1 - min 1 (max ((Δ * L / (σ ^ 2 * (T : ℝ))) ^ (p / (3 * p - 2)))
          ((T : ℝ) ^ (-p / (2 * p - 1)))) := by rfl

@[simp, grind =]
theorem knownParamMomentum_zero_sigma (Δ L p : ℝ) (T : ℕ) :
    knownParamMomentum Δ L 0 p T = 0 := by
  simp [knownParamMomentum_def]

@[simp]
theorem knownParamMomentum_of_pos (Δ L : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) (T : ℕ) :
    knownParamMomentum Δ L σ p T =
      1 - min 1 (max ((Δ * L / (σ ^ 2 * (T : ℝ))) ^ (p / (3 * p - 2)))
        ((T : ℝ) ^ (-p / (2 * p - 1)))) := by
  rw [knownParamMomentum_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ.ne'

/-- Parameter-known stepsize schedule `η = √((1 - θ) Δ / (L T))`. -/
def knownParamStepsize (Δ L θ : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt ((1 - θ) * Δ / (L * (T : ℝ)))

theorem knownParamStepsize_def (Δ L θ : ℝ) (T : ℕ) :
    knownParamStepsize Δ L θ T = Real.sqrt ((1 - θ) * Δ / (L * (T : ℝ))) := by rfl

@[simp, grind =]
theorem knownParamStepsize_apply (Δ L θ : ℝ) (T : ℕ) :
    knownParamStepsize Δ L θ T = Real.sqrt ((1 - θ) * Δ / (L * (T : ℝ))) := by rfl

/-- Parameter-unknown momentum schedule `θ = 1 - T^(-1/2)`. -/
def unknownParamMomentum (T : ℕ) : ℝ :=
  1 - (T : ℝ) ^ (-(1 / 2 : ℝ))

theorem unknownParamMomentum_def (T : ℕ) :
    unknownParamMomentum T = 1 - (T : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem unknownParamMomentum_apply (T : ℕ) :
    unknownParamMomentum T = 1 - (T : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Parameter-unknown stepsize schedule `η = T^(-3/4)`. -/
def unknownParamStepsize (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(3 / 4 : ℝ))

theorem unknownParamStepsize_def (T : ℕ) :
    unknownParamStepsize T = (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rfl

@[simp, grind =]
theorem unknownParamStepsize_apply (T : ℕ) :
    unknownParamStepsize T = (T : ℝ) ^ (-(3 / 4 : ℝ)) := by rfl

end HyperparameterSchedules

/-! ### Standing stochastic-gradient and preconditioner assumptions -/

section PBCMAssumptions

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- Filtered `p`-bounded central moment (`p`-BCM) assumption across iterations `1 ≤ k ≤ T`:
`1 < p ≤ 2`, `0 ≤ σ`, and at step `k`, `gBar k` is `ℱ k`-measurable, integrable with integrable
`p`-th central moment, conditionally unbiased `𝔼[gBar_k | ℱ_{k-1}] = ∇f(x_k)`, and satisfies
`𝔼[‖gBar_k - ∇f(x_k)‖^p | ℱ_{k-1}] ≤ σ^p` a.s. -/
def IsFilteredPBCM (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ ι) (gBar : ℕ → Ω → EuclideanSpace ℝ ι)
    (p σ : ℝ) (T : ℕ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
    ∀ k ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ k] (gBar k) ∧
      Integrable (gBar k) μ ∧
      Integrable (fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p) μ ∧
      (μ[gBar k | ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradient f (x k ω)) ∧
      (μ[fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ ^ p)

theorem isFilteredPBCM_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ ι) (gBar : ℕ → Ω → EuclideanSpace ℝ ι)
    (p σ : ℝ) (T : ℕ) :
    IsFilteredPBCM μ ℱ f x gBar p σ T =
      (1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
        ∀ k ∈ Finset.Icc 1 T,
          StronglyMeasurable[ℱ k] (gBar k) ∧
          Integrable (gBar k) μ ∧
          Integrable (fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p) μ ∧
          (μ[gBar k | ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradient f (x k ω)) ∧
          (μ[fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ ^ p)) := by
  rfl

@[simp, grind =]
theorem isFilteredPBCM_iff {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {gBar : ℕ → Ω → EuclideanSpace ℝ ι}
    {p σ : ℝ} {T : ℕ} :
    IsFilteredPBCM μ ℱ f x gBar p σ T ↔
      1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
        ∀ k ∈ Finset.Icc 1 T,
          StronglyMeasurable[ℱ k] (gBar k) ∧
          Integrable (gBar k) μ ∧
          Integrable (fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p) μ ∧
          (μ[gBar k | ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradient f (x k ω)) ∧
          (μ[fun ω ↦ ‖gBar k ω - gradient f (x k ω)‖ ^ p | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ ^ p) := by
  rfl

/-- Single-step `p`-BCM condition at fixed iterate `x` under conditional distribution `μ`:
`1 < p ≤ 2`, `0 ≤ σ`, `𝔼[gBar] = ∇f(x)`, and `𝔼[‖gBar - ∇f(x)‖^p] ≤ σ^p`. -/
def IsStepPBCM (μ : Measure Ω) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (gBar : Ω → EuclideanSpace ℝ ι) (p σ : ℝ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
    Integrable gBar μ ∧
    Integrable (fun ω ↦ ‖gBar ω - gradient f x‖ ^ p) μ ∧
    ∫ ω, gBar ω ∂μ = gradient f x ∧
    ∫ ω, ‖gBar ω - gradient f x‖ ^ p ∂μ ≤ σ ^ p

theorem isStepPBCM_def (μ : Measure Ω) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (gBar : Ω → EuclideanSpace ℝ ι) (p σ : ℝ) :
    IsStepPBCM μ f x gBar p σ =
      (1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
        Integrable gBar μ ∧
        Integrable (fun ω ↦ ‖gBar ω - gradient f x‖ ^ p) μ ∧
        ∫ ω, gBar ω ∂μ = gradient f x ∧
        ∫ ω, ‖gBar ω - gradient f x‖ ^ p ∂μ ≤ σ ^ p) := by rfl

@[simp, grind =]
theorem isStepPBCM_iff {μ : Measure Ω} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {p σ : ℝ} :
    IsStepPBCM μ f x gBar p σ ↔
      1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧
        Integrable gBar μ ∧
        Integrable (fun ω ↦ ‖gBar ω - gradient f x‖ ^ p) μ ∧
        ∫ ω, gBar ω ∂μ = gradient f x ∧
        ∫ ω, ‖gBar ω - gradient f x‖ ^ p ∂μ ≤ σ ^ p := by rfl

end PBCMAssumptions

section UniformPreconditionerAssumptions

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]

/-- Single-step uniform spectral-sandwich assumption `m_D • I ≼ D_k ≼ M_D • I` with
`0 < m_D` and `0 < M_D` (Assumption 5 at iteration `k`, in Euclidean operator norm topology). -/
def IsStepUniformPrecond (μ : Measure Ω) (D : Ω → Matrix ι ι ℝ) (m_D M_D : ℝ) : Prop :=
  0 < m_D ∧ 0 < M_D ∧ AEStronglyMeasurable D μ ∧
    ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D ω ∧ D ω ≤ M_D • (1 : Matrix ι ι ℝ)

theorem isStepUniformPrecond_def (μ : Measure Ω) (D : Ω → Matrix ι ι ℝ) (m_D M_D : ℝ) :
    IsStepUniformPrecond μ D m_D M_D =
      (0 < m_D ∧ 0 < M_D ∧ AEStronglyMeasurable D μ ∧
        ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D ω ∧ D ω ≤ M_D • (1 : Matrix ι ι ℝ)) := by rfl

@[simp, grind =]
theorem isStepUniformPrecond_iff {μ : Measure Ω} {D : Ω → Matrix ι ι ℝ} {m_D M_D : ℝ} :
    IsStepUniformPrecond μ D m_D M_D ↔
      0 < m_D ∧ 0 < M_D ∧ AEStronglyMeasurable D μ ∧
        ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D ω ∧ D ω ≤ M_D • (1 : Matrix ι ι ℝ) := by rfl

/-- Multi-step uniform boundedness assumption `m_D • I ≼ D_k ≼ M_D • I` across `1 ≤ k ≤ T`. -/
def IsUniformBoundedPrecond (ℱ : Filtration ℕ mΩ) (D : ℕ → Ω → Matrix ι ι ℝ)
    (m_D M_D : ℝ) (T : ℕ) : Prop :=
  0 < m_D ∧ 0 < M_D ∧
    ∀ k ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ k] (D k) ∧
      ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D k ω ∧ D k ω ≤ M_D • (1 : Matrix ι ι ℝ)

theorem isUniformBoundedPrecond_def (ℱ : Filtration ℕ mΩ) (D : ℕ → Ω → Matrix ι ι ℝ)
    (m_D M_D : ℝ) (T : ℕ) :
    IsUniformBoundedPrecond ℱ D m_D M_D T =
      (0 < m_D ∧ 0 < M_D ∧
        ∀ k ∈ Finset.Icc 1 T,
          StronglyMeasurable[ℱ k] (D k) ∧
          ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D k ω ∧ D k ω ≤ M_D • (1 : Matrix ι ι ℝ)) := by rfl

@[simp, grind =]
theorem isUniformBoundedPrecond_iff {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → Matrix ι ι ℝ}
    {m_D M_D : ℝ} {T : ℕ} :
    IsUniformBoundedPrecond ℱ D m_D M_D T ↔
      0 < m_D ∧ 0 < M_D ∧
        ∀ k ∈ Finset.Icc 1 T,
          StronglyMeasurable[ℱ k] (D k) ∧
          ∀ ω, m_D • (1 : Matrix ι ι ℝ) ≤ D k ω ∧ D k ω ≤ M_D • (1 : Matrix ι ι ℝ) := by rfl

end UniformPreconditionerAssumptions

section BoundedCondAssumption

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-- Bounded condition-number assumption on the stochastic preconditioners `D_k` (`1 ≤ k ≤ T`):
each `D k` is `ℱ k`-measurable, symmetric positive definite pointwise, and satisfies
`κ(D_k) = (D k ω).l2CondNumber ≤ κ_D`. -/
def IsBoundedCondPrecond (ℱ : Filtration ℕ mΩ) (D : ℕ → Ω → Matrix ι ι ℝ)
    (κ_D : ℝ) (T : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 T,
    StronglyMeasurable[ℱ k] (D k) ∧
    ∀ ω, (D k ω).PosDef ∧ (D k ω).l2CondNumber ≤ κ_D

theorem isBoundedCondPrecond_def (ℱ : Filtration ℕ mΩ) (D : ℕ → Ω → Matrix ι ι ℝ)
    (κ_D : ℝ) (T : ℕ) :
    IsBoundedCondPrecond ℱ D κ_D T =
      ∀ k ∈ Finset.Icc 1 T,
        StronglyMeasurable[ℱ k] (D k) ∧
        ∀ ω, (D k ω).PosDef ∧ (D k ω).l2CondNumber ≤ κ_D := by rfl

@[simp, grind =]
theorem isBoundedCondPrecond_iff {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → Matrix ι ι ℝ}
    {κ_D : ℝ} {T : ℕ} :
    IsBoundedCondPrecond ℱ D κ_D T ↔
      ∀ k ∈ Finset.Icc 1 T,
        StronglyMeasurable[ℱ k] (D k) ∧
        ∀ ω, (D k ω).PosDef ∧ (D k ω).l2CondNumber ≤ κ_D := by rfl

end BoundedCondAssumption

/-! ### Section 4: Step clipping variants, bias-variance decomposition, and thresholds -/

section BasicClipping

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- Clipped gradient vector `min(1, τ / ‖g‖) • g` for Clipping-Then-Preconditioning. -/
def clipThenPrecondGrad (τ : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  min 1 (τ / ‖g‖) • g

theorem clipThenPrecondGrad_def (τ : ℝ) (g : EuclideanSpace ℝ ι) :
    clipThenPrecondGrad τ g = min 1 (τ / ‖g‖) • g := by rfl

@[simp, grind =]
theorem clipThenPrecondGrad_apply (τ : ℝ) (g : EuclideanSpace ℝ ι) :
    clipThenPrecondGrad τ g = min 1 (τ / ‖g‖) • g := by rfl

/-- When `0 ≤ τ`, `clipThenPrecondGrad τ g` coincides with Euclidean projection onto the closed
ball `Metric.closedBall 0 τ`. -/
theorem clipThenPrecondGrad_eq_projClosedBall {τ : ℝ} (hτ : 0 ≤ τ) (g : EuclideanSpace ℝ ι) :
    clipThenPrecondGrad τ g = TauCeti.projClosedBall 0 τ g := by
  rw [clipThenPrecondGrad_def, TauCeti.projClosedBall_def]
  simp only [sub_zero, zero_add]
  by_cases hg0 : g = 0
  · subst hg0; simp [hτ]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    split_ifs with hle
    · have h1 : 1 ≤ τ / ‖g‖ := (one_le_div hpos).mpr hle
      rw [min_eq_left h1, one_smul]
    · push Not at hle
      have h1 : τ / ‖g‖ ≤ 1 := (div_le_one hpos).mpr hle.le
      rw [min_eq_right h1]

/-- For `0 ≤ τ`, `‖clipThenPrecondGrad τ g‖ ≤ τ`. -/
theorem norm_clipThenPrecondGrad_le {τ : ℝ} (hτ : 0 ≤ τ) (g : EuclideanSpace ℝ ι) :
    ‖clipThenPrecondGrad τ g‖ ≤ τ := by
  rw [clipThenPrecondGrad_eq_projClosedBall hτ g]
  simpa only [sub_zero] using
    TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ ι)) hτ g

/-- Zero-mean fluctuation `ε_k^u = gHat_k - 𝔼_k[gHat_k]` of a clipped gradient estimator. -/
def clipUnbiasedErr (μ : Measure Ω) (gHat : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  gHat ω - ∫ ω', gHat ω' ∂μ

theorem clipUnbiasedErr_def (μ : Measure Ω) (gHat : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    clipUnbiasedErr μ gHat ω = gHat ω - ∫ ω', gHat ω' ∂μ := by rfl

@[simp, grind =]
theorem clipUnbiasedErr_apply (μ : Measure Ω) (gHat : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    clipUnbiasedErr μ gHat ω = gHat ω - ∫ ω', gHat ω' ∂μ := by rfl

/-- Deterministic clipping bias `ε_k^b = 𝔼_k[gHat_k] - ∇f(x_k)`. -/
def clipBiasErr (μ : Measure Ω) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (gHat : Ω → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (∫ ω', gHat ω' ∂μ) - gradient f x

theorem clipBiasErr_def (μ : Measure Ω) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (gHat : Ω → EuclideanSpace ℝ ι) :
    clipBiasErr μ f x gHat = (∫ ω', gHat ω' ∂μ) - gradient f x := by rfl

@[simp, grind =]
theorem clipBiasErr_apply (μ : Measure Ω) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (gHat : Ω → EuclideanSpace ℝ ι) :
    clipBiasErr μ f x gHat = (∫ ω', gHat ω' ∂μ) - gradient f x := by rfl

end BasicClipping

section MatrixStepClipping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Clipped gradient vector `min(1, τ / ‖D g‖) • g` for Preconditioning-Then-Clipping. -/
def precondThenClipGrad (τ : ℝ) (D : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  min 1 (τ / ‖D.toEuclideanLin g‖) • g

theorem precondThenClipGrad_def (τ : ℝ) (D : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    precondThenClipGrad τ D g = min 1 (τ / ‖D.toEuclideanLin g‖) • g := by rfl

@[simp, grind =]
theorem precondThenClipGrad_apply (τ : ℝ) (D : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    precondThenClipGrad τ D g = min 1 (τ / ‖D.toEuclideanLin g‖) • g := by rfl

/-- Applying `D` to `precondThenClipGrad τ D g` equals `clipThenPrecondGrad τ (D g)`. -/
theorem toEuclideanLin_precondThenClipGrad (τ : ℝ) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    D.toEuclideanLin (precondThenClipGrad τ D g) = clipThenPrecondGrad τ (D.toEuclideanLin g) := by
  rw [precondThenClipGrad_def, clipThenPrecondGrad_def, map_smul]

/-- Single step of Clipping-Then-Preconditioning:
`x_{k+1} = x_k - η D_k (min(1, τ / ‖gBar_k‖) gBar_k)`. -/
def clipThenPrecondStep (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - η • D.toEuclideanLin (clipThenPrecondGrad τ g)

theorem clipThenPrecondStep_def (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    clipThenPrecondStep η τ x D g = x - η • D.toEuclideanLin (clipThenPrecondGrad τ g) := by rfl

@[simp, grind =]
theorem clipThenPrecondStep_apply (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    clipThenPrecondStep η τ x D g = x - η • D.toEuclideanLin (clipThenPrecondGrad τ g) := by rfl

/-- Single step of Preconditioning-Then-Clipping:
`x_{k+1} = x_k - η min(1, τ / ‖D_k gBar_k‖) D_k gBar_k`. -/
def precondThenClipStep (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - η • D.toEuclideanLin (precondThenClipGrad τ D g)

theorem precondThenClipStep_def (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    precondThenClipStep η τ x D g = x - η • D.toEuclideanLin (precondThenClipGrad τ D g) := by rfl

@[simp, grind =]
theorem precondThenClipStep_apply (η τ : ℝ) (x : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) :
    precondThenClipStep η τ x D g = x - η • D.toEuclideanLin (precondThenClipGrad τ D g) := by rfl

end MatrixStepClipping

section ClippingThresholds

/-- Bias constant `Υ₁ = M_D^p / (m_D * 2^(1 - p))` for Preconditioning-Then-Clipping. -/
def upsilon1 (m_D M_D p : ℝ) : ℝ :=
  M_D ^ p / (m_D * (2 : ℝ) ^ (1 - p))

theorem upsilon1_def (m_D M_D p : ℝ) :
    upsilon1 m_D M_D p = M_D ^ p / (m_D * (2 : ℝ) ^ (1 - p)) := by rfl

@[simp, grind =]
theorem upsilon1_apply (m_D M_D p : ℝ) :
    upsilon1 m_D M_D p = M_D ^ p / (m_D * (2 : ℝ) ^ (1 - p)) := by rfl

/-- Variance constant `Υ₂ = 9 M_D^p / m_D^2 + (3 / (2 m_D))^(2 - p)` for
Preconditioning-Then-Clipping. -/
def upsilon2 (m_D M_D p : ℝ) : ℝ :=
  9 * M_D ^ p / m_D ^ 2 + (3 / (2 * m_D)) ^ (2 - p)

theorem upsilon2_def (m_D M_D p : ℝ) :
    upsilon2 m_D M_D p = 9 * M_D ^ p / m_D ^ 2 + (3 / (2 * m_D)) ^ (2 - p) := by rfl

@[simp, grind =]
theorem upsilon2_apply (m_D M_D p : ℝ) :
    upsilon2 m_D M_D p = 9 * M_D ^ p / m_D ^ 2 + (3 / (2 * m_D)) ^ (2 - p) := by rfl

/-- Clipping threshold `τ = max(2, 4 * 3^(1/p) * σ * (M_D / m_D)^((p + 1) / (2p)), 64 σ M_D / m_D)`
for Clipping-Then-Preconditioning in the large-gradient regime. -/
def clipThenPrecondThreshold (m_D M_D p σ : ℝ) : ℝ :=
  max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)))
    (64 * σ * (M_D / m_D)))

theorem clipThenPrecondThreshold_def (m_D M_D p σ : ℝ) :
    clipThenPrecondThreshold m_D M_D p σ =
      max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)))
        (64 * σ * (M_D / m_D))) := by rfl

@[simp, grind =]
theorem clipThenPrecondThreshold_apply (m_D M_D p σ : ℝ) :
    clipThenPrecondThreshold m_D M_D p σ =
      max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)))
        (64 * σ * (M_D / m_D))) := by rfl

/-- Clipping threshold
`τ = max(2, 4 * 3^(1/p) * σ * (M_D^(1 + 3/(2p)) / m_D^((p+1)/(2p))), 64 σ M_D^(5/2) / m_D^(3/2))`
for Preconditioning-Then-Clipping in the large-gradient regime. -/
def precondThenClipThreshold (m_D M_D p σ : ℝ) : ℝ :=
  max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ *
      (M_D ^ (1 + 3 / (2 * p)) / m_D ^ ((p + 1) / (2 * p))))
    (64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ))))

theorem precondThenClipThreshold_def (m_D M_D p σ : ℝ) :
    precondThenClipThreshold m_D M_D p σ =
      max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ *
          (M_D ^ (1 + 3 / (2 * p)) / m_D ^ ((p + 1) / (2 * p))))
        (64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)))) := by rfl

@[simp, grind =]
theorem precondThenClipThreshold_apply (m_D M_D p σ : ℝ) :
    precondThenClipThreshold m_D M_D p σ =
      max 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ *
          (M_D ^ (1 + 3 / (2 * p)) / m_D ^ ((p + 1) / (2 * p))))
        (64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)))) := by rfl

end ClippingThresholds

end Papers.arxiv_2602_13413

end
