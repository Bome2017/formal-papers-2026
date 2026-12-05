module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Setup, Cyclic Update Schedule, and Rescaled ASGD Definitions

Core definitions, problem assumptions, harmonic computation-time identities, canonical cyclic
update schedule, Asynchronous SGD (`algo:asgd`) and its cyclic reformulation (`algo:asgd-iv`),
rescaled/equal stepsize schedules, and cycle quantities for Mahran–Maranjyan–Richtárik
(`arXiv:2605.13434v1`).

## Main declarations

* `Papers.arxiv_2605_13434.IsMinimalSmoothness`,
  `Papers.arxiv_2605_13434.exists_isMinimalSmoothness_of_hasLipschitzGrad`,
  `Papers.arxiv_2605_13434.weightedObj`, `Papers.arxiv_2605_13434.uniformObj`,
  `Papers.arxiv_2605_13434.maxSmooth`: smoothness convention, weighted/uniform objectives, and
  maximal local smoothness constant.
* `Papers.arxiv_2605_13434.UnbiasedStochGrad`,
  `Papers.arxiv_2605_13434.BoundedGradVariance`,
  `Papers.arxiv_2605_13434.BoundedHeterogeneity`,
  `Papers.arxiv_2605_13434.BoundedGradDiff`,
  `Papers.arxiv_2605_13434.optimalityGap`: stochastic oracle, variance, heterogeneity, and gap.
* `Papers.arxiv_2605_13434.IsHarmonicPeriods`,
  `Papers.arxiv_2605_13434.maxTime`, `Papers.arxiv_2605_13434.minTime`,
  `Papers.arxiv_2605_13434.arithMeanTime`, `Papers.arxiv_2605_13434.harmonicMeanTime`,
  `Papers.arxiv_2605_13434.workerCount`, `Papers.arxiv_2605_13434.cycleLen`,
  `Papers.arxiv_2605_13434.freqWeights`, `Papers.arxiv_2605_13434.freqWeightedObj`,
  `Papers.arxiv_2605_13434.IsCyclicSchedule`, `Papers.arxiv_2605_13434.canonicalSchedule`:
  harmonic period properties and deterministic cyclic schedule construction.
* `Papers.arxiv_2605_13434.asgdState`, `Papers.arxiv_2605_13434.asgdIterate`,
  `Papers.arxiv_2605_13434.asgdWorkerModel`, `Papers.arxiv_2605_13434.cyclicState`,
  `Papers.arxiv_2605_13434.cyclicIterate`, `Papers.arxiv_2605_13434.cyclicWorkerModel`,
  `Papers.arxiv_2605_13434.cycleIterate`, `Papers.arxiv_2605_13434.cyclicState_eq_asgdState`:
  Asynchronous SGD, its cyclic schedule form, and their exact iterate correspondence.
* `Papers.arxiv_2605_13434.rescaledStepsize`, `Papers.arxiv_2605_13434.vanillaStepsize`,
  `Papers.arxiv_2605_13434.cycleStepsize`, `Papers.arxiv_2605_13434.sumSqStepsize`,
  `Papers.arxiv_2605_13434.maxStepsize`, `Papers.arxiv_2605_13434.cycleStep`,
  `Papers.arxiv_2605_13434.cycleBias`, `Papers.arxiv_2605_13434.cycleNoise`: stepsize choices
  and cycle step/bias/noise decompositions.

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* `\label{eq:objective-intro}`, `\label{eq:objective-appendix}`: `uniformObj`, `weightedObj`.
* `\label{assumption:unbiasedness}`: `UnbiasedStochGrad`.
* `\label{assumption:bounded-gradient-variance}`: `BoundedGradVariance`.
* Definition (Smoothness, L376–383),
  `\label{assumption:local-f-smooth}`: `TauCeti.HasLipschitzGrad`, `IsMinimalSmoothness`,
  `optimalityGap`, `maxSmooth`.
* `\label{assumption:bounded-heterogeneity}`, `\label{eq:bounded-heterogeneity-simple}`:
  `BoundedHeterogeneity`, `BoundedGradDiff`.
* `\label{assumption:computation-times}`: `IsHarmonicPeriods`, `workerCount`, `cycleLen`,
  `canonicalSchedule`.
* `\label{algo:asgd}`, `\label{algo:asgd-iv}`: `asgdState`, `cyclicState`,
  `cyclicState_eq_asgdState`.
* `\label{eq:learning-rates-equal}`, `\label{eq:f-tilde}`: `rescaledStepsize`, `freqWeights`,
  `freqWeightedObj`, `vanillaStepsize`.
* `\label{eq:alpha-def}`, `\label{eq:bias-def}`:
  `cycleStepsize`, `sumSqStepsize`, `cycleNoise`, `cycleBias`.

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_13434

/-! ### Smoothness, Weighted Objectives, and Problem Setup -/

section SmoothnessCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Minimal smoothness constant convention: `L` is the smallest nonnegative constant for which
`F` has `L`-Lipschitz gradient (`TauCeti.HasLipschitzGrad L F (gradient F)`). -/
def IsMinimalSmoothness (L : ℝ) (F : E → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L F (gradient F) ∧
    ∀ L' : ℝ, TauCeti.HasLipschitzGrad L' F (gradient F) → L ≤ L'

/-- Defining equation for `IsMinimalSmoothness`. -/
theorem isMinimalSmoothness_def (L : ℝ) (F : E → ℝ) :
    IsMinimalSmoothness L F =
      (TauCeti.HasLipschitzGrad L F (gradient F) ∧
        ∀ L' : ℝ, TauCeti.HasLipschitzGrad L' F (gradient F) → L ≤ L') := by rfl

/-- Characterization of `IsMinimalSmoothness`. -/
@[simp, grind =]
theorem isMinimalSmoothness_iff {L : ℝ} {F : E → ℝ} :
    IsMinimalSmoothness L F ↔
      TauCeti.HasLipschitzGrad L F (gradient F) ∧
        ∀ L' : ℝ, TauCeti.HasLipschitzGrad L' F (gradient F) → L ≤ L' := by rfl

/-- A function with minimal smoothness constant `L` is `L`-smooth. -/
theorem IsMinimalSmoothness.hasLipschitzGrad {L : ℝ} {F : E → ℝ}
    (h : IsMinimalSmoothness L F) : TauCeti.HasLipschitzGrad L F (gradient F) := h.1

/-- Any smoothness constant `L'` for `F` is at least the minimal smoothness constant `L`. -/
theorem IsMinimalSmoothness.le_of_hasLipschitzGrad {L L' : ℝ} {F : E → ℝ}
    (h : IsMinimalSmoothness L F) (hL' : TauCeti.HasLipschitzGrad L' F (gradient F)) :
    L ≤ L' := h.2 L' hL'

/-- The minimal smoothness constant is nonnegative. -/
theorem IsMinimalSmoothness.nonneg {L : ℝ} {F : E → ℝ}
    (h : IsMinimalSmoothness L F) : 0 ≤ L := h.1.nonneg

/-- Every `L'`-smooth function admits a minimal smoothness constant `L ≤ L'`. -/
theorem exists_isMinimalSmoothness_of_hasLipschitzGrad {L' : ℝ} {F : E → ℝ}
    (hF : TauCeti.HasLipschitzGrad L' F (gradient F)) :
    ∃ L : ℝ, IsMinimalSmoothness L F ∧ L ≤ L' := by
  let S : Set ℝ := {M : ℝ | TauCeti.HasLipschitzGrad M F (gradient F)}
  have hS_ne : S.Nonempty := ⟨L', hF⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hM ↦ hM.nonneg⟩
  refine ⟨sInf S, ⟨⟨?_, fun x ↦ hF.hasFDerivAt x, fun x y ↦ ?_⟩,
    fun M hM ↦ csInf_le hS_bdd hM⟩, csInf_le hS_bdd hF⟩
  · exact le_csInf hS_ne fun M hM ↦ hM.nonneg
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hdiv : ‖gradient F x - gradient F y‖ / ‖x - y‖ ≤ sInf S := by
        refine le_csInf hS_ne fun M hM ↦ ?_
        exact (div_le_iff₀ hpos).mpr (hM.lipschitz x y)
      exact (div_le_iff₀ hpos).mp hdiv

end SmoothnessCore

section Objectives

/-- Weighted average objective `F(x) = ∑ i, w i * F_loc i x`. -/
def weightedObj {n : ℕ} {E : Type*} (w : Fin n → ℝ) (F_loc : Fin n → E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin n, w i * F_loc i x

/-- Defining equation for `weightedObj`. -/
theorem weightedObj_def {n : ℕ} {E : Type*} (w : Fin n → ℝ) (F_loc : Fin n → E → ℝ) :
    weightedObj w F_loc = fun x ↦ ∑ i : Fin n, w i * F_loc i x := by rfl

/-- Evaluation formula for `weightedObj`. -/
@[simp]
theorem weightedObj_apply {n : ℕ} {E : Type*} (w : Fin n → ℝ) (F_loc : Fin n → E → ℝ)
    (x : E) :
    weightedObj w F_loc x = ∑ i : Fin n, w i * F_loc i x := by rfl

/-- Equal-weighted average objective `F(x) = (1 / n) * ∑ i, F_loc i x`. -/
def uniformObj (n : ℕ) {E : Type*} (F_loc : Fin n → E → ℝ) (x : E) : ℝ :=
  weightedObj (fun _ ↦ (n : ℝ)⁻¹) F_loc x

/-- Defining equation for `uniformObj`. -/
theorem uniformObj_def (n : ℕ) {E : Type*} (F_loc : Fin n → E → ℝ) :
    uniformObj n F_loc = weightedObj (fun _ ↦ (n : ℝ)⁻¹) F_loc := by rfl

/-- Evaluation formula for `uniformObj`. -/
@[simp]
theorem uniformObj_apply (n : ℕ) {E : Type*} (F_loc : Fin n → E → ℝ) (x : E) :
    uniformObj n F_loc x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_loc i x := by
  simp [uniformObj, weightedObj, Finset.mul_sum]

/-- Maximum of local smoothness constants `L_max = max_i L_i` (`n ≥ 1`). -/
def maxSmooth {n : ℕ} [NeZero n] (L_loc : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L_loc

/-- Defining equation for `maxSmooth`. -/
theorem maxSmooth_def {n : ℕ} [NeZero n] (L_loc : Fin n → ℝ) :
    maxSmooth L_loc = Finset.univ.sup' Finset.univ_nonempty L_loc := by rfl

/-- Each local smoothness constant is bounded above by `maxSmooth L_loc`. -/
theorem le_maxSmooth {n : ℕ} [NeZero n] (L_loc : Fin n → ℝ) (i : Fin n) :
    L_loc i ≤ maxSmooth L_loc :=
  Finset.le_sup' L_loc (Finset.mem_univ i)

/-- `maxSmooth L_loc` is nonnegative when every `L_loc i` is nonnegative. -/
theorem maxSmooth_nonneg {n : ℕ} [NeZero n] {L_loc : Fin n → ℝ} (hL : ∀ i, 0 ≤ L_loc i) :
    0 ≤ maxSmooth L_loc :=
  (hL 0).trans (le_maxSmooth L_loc 0)

/-- Differentiability of `weightedObj w F_loc` when all local functions are differentiable. -/
theorem differentiable_weightedObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : Fin n → ℝ) {F_loc : Fin n → E → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (F_loc i)) :
    Differentiable ℝ (weightedObj w F_loc) := by
  intro x
  rw [weightedObj_def]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hdiff i x).const_mul (w i)

/-- Gradient of `weightedObj w F_loc` equals `∑ i, w i • gradient (F_loc i) x`. -/
theorem gradient_weightedObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : Fin n → ℝ) {F_loc : Fin n → E → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (F_loc i)) (x : E) :
    gradient (weightedObj w F_loc) x = ∑ i : Fin n, w i • gradient (F_loc i) x := by
  rw [weightedObj_def, PaperLib.Optimization.gradient_sum Finset.univ (fun i y ↦ w i * F_loc i y)
    (fun i _ ↦ (hdiff i x).const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : (fun y ↦ w i * F_loc i y) = w i • F_loc i := funext fun y ↦ rfl
  rw [hsmul, TauCeti.gradient_const_smul]
  simp only [starRingEnd_apply, star_trivial]

/-- A convex combination of `L_i`-smooth local functions is `maxSmooth L_loc`-smooth. -/
theorem hasLipschitzGrad_weightedObj_max {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w L_loc : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {F_loc : Fin n → E → ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i))) :
    TauCeti.HasLipschitzGrad (maxSmooth L_loc) (weightedObj w F_loc)
      (gradient (weightedObj w F_loc)) := by
  have hdiff : ∀ i, Differentiable ℝ (F_loc i) := fun i ↦
    fun x ↦ ((hsmooth i).hasFDerivAt x).differentiableAt
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨maxSmooth_nonneg fun i ↦ (hsmooth i).nonneg,
    differentiable_weightedObj w hdiff, fun x y ↦ ?_⟩
  rw [gradient_weightedObj w hdiff x, gradient_weightedObj w hdiff y, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin n, (w i • gradient (F_loc i) x - w i • gradient (F_loc i) y)‖
      ≤ ∑ i : Fin n, ‖w i • gradient (F_loc i) x - w i • gradient (F_loc i) y‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin n, w i * ‖gradient (F_loc i) x - gradient (F_loc i) y‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_nn i)]
    _ ≤ ∑ i : Fin n, w i * (maxSmooth L_loc * ‖x - y‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
        exact ((hsmooth i).lipschitz x y).trans
          (mul_le_mul_of_nonneg_right (le_maxSmooth L_loc i) (norm_nonneg _))
    _ = maxSmooth L_loc * ‖x - y‖ := by
        rw [← Finset.sum_mul, hw_sum, one_mul]

/-- The minimal smoothness constant `L` of a convex combination `weightedObj w F_loc` satisfies
`L ≤ maxSmooth L_loc`. -/
theorem IsMinimalSmoothness.le_maxSmooth_of_weightedObj {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w L_loc : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1)
    {F_loc : Fin n → E → ℝ} {L : ℝ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (hmin : IsMinimalSmoothness L (weightedObj w F_loc)) :
    L ≤ maxSmooth L_loc :=
  hmin.le_of_hasLipschitzGrad (hasLipschitzGrad_weightedObj_max hw_nn hw_sum hsmooth)

/-- Initial optimality gap `Δ = F(x₀) - inf_x F(x)`. -/
def optimalityGap {E : Type*} (F : E → ℝ) (x₀ : E) : ℝ :=
  F x₀ - sInf (Set.range F)

/-- Defining equation for `optimalityGap`. -/
theorem optimalityGap_def {E : Type*} (F : E → ℝ) (x₀ : E) :
    optimalityGap F x₀ = F x₀ - sInf (Set.range F) := by rfl

/-- The initial optimality gap is nonnegative whenever `F` is bounded below. -/
theorem optimalityGap_nonneg {E : Type*} {F : E → ℝ} (hbdd : BddBelow (Set.range F))
    (x₀ : E) :
    0 ≤ optimalityGap F x₀ :=
  sub_nonneg.mpr (csInf_le hbdd ⟨x₀, rfl⟩)

/-- Every point `x` satisfies `F x₀ - F x ≤ optimalityGap F x₀` when `F` is bounded below. -/
theorem sub_le_optimalityGap {E : Type*} {F : E → ℝ} (hbdd : BddBelow (Set.range F))
    (x₀ x : E) :
    F x₀ - F x ≤ optimalityGap F x₀ :=
  sub_le_sub_left (csInf_le hbdd ⟨x, rfl⟩) (F x₀)

end Objectives

section Assumptions

variable {n : ℕ} {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace Ξ]

/-- Assumption 1 (Unbiased Gradients): for every worker `i` and point `x`, the stochastic
gradient `g i x ·` is `D i`-integrable with mean equal to `gradient (F i) x`. -/
def UnbiasedStochGrad (F : Fin n → E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) : Prop :=
  ∀ (i : Fin n) (x : E),
    Integrable (g i x) (D i) ∧ ∫ ξ, g i x ξ ∂(D i) = gradient (F i) x

/-- Defining equation for `UnbiasedStochGrad`. -/
theorem unbiasedStochGrad_def (F : Fin n → E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) :
    UnbiasedStochGrad F g D =
      (∀ (i : Fin n) (x : E),
        Integrable (g i x) (D i) ∧ ∫ ξ, g i x ξ ∂(D i) = gradient (F i) x) := by rfl

/-- Characterization of `UnbiasedStochGrad`. -/
@[simp, grind =]
theorem unbiasedStochGrad_iff {F : Fin n → E → ℝ} {g : Fin n → E → Ξ → E}
    {D : Fin n → Measure Ξ} :
    UnbiasedStochGrad F g D ↔
      ∀ (i : Fin n) (x : E),
        Integrable (g i x) (D i) ∧ ∫ ξ, g i x ξ ∂(D i) = gradient (F i) x := by rfl

/-- Assumption 2 (Bounded Variance): for every worker `i` and point `x`, the stochastic
gradient error lies in `L^2(D i)` with second moment bounded by `σ ^ 2` (`0 ≤ σ`). -/
def BoundedGradVariance (F : Fin n → E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ (i : Fin n) (x : E),
    MemLp (fun ξ ↦ g i x ξ - gradient (F i) x) 2 (D i) ∧
      ∫ ξ, ‖g i x ξ - gradient (F i) x‖ ^ 2 ∂(D i) ≤ σ ^ 2

/-- Defining equation for `BoundedGradVariance`. -/
theorem boundedGradVariance_def (F : Fin n → E → ℝ) (g : Fin n → E → Ξ → E)
    (D : Fin n → Measure Ξ) (σ : ℝ) :
    BoundedGradVariance F g D σ =
      (0 ≤ σ ∧ ∀ (i : Fin n) (x : E),
        MemLp (fun ξ ↦ g i x ξ - gradient (F i) x) 2 (D i) ∧
          ∫ ξ, ‖g i x ξ - gradient (F i) x‖ ^ 2 ∂(D i) ≤ σ ^ 2) := by rfl

/-- Characterization of `BoundedGradVariance`. -/
@[simp, grind =]
theorem boundedGradVariance_iff {F : Fin n → E → ℝ} {g : Fin n → E → Ξ → E}
    {D : Fin n → Measure Ξ} {σ : ℝ} :
    BoundedGradVariance F g D σ ↔
      0 ≤ σ ∧ ∀ (i : Fin n) (x : E),
        MemLp (fun ξ ↦ g i x ξ - gradient (F i) x) 2 (D i) ∧
          ∫ ξ, ‖g i x ξ - gradient (F i) x‖ ^ 2 ∂(D i) ≤ σ ^ 2 := by rfl

/-- Assumption 5 (Bounded Heterogeneity): there exist `ζ, ρ ≥ 0` such that
`‖∇ F_i(x)‖^2 ≤ ζ^2 + ρ^2 ‖∇ F(x)‖^2` for all `i` and `x`. -/
def BoundedHeterogeneity (F_loc : Fin n → E → ℝ) (F : E → ℝ) (ζ ρ : ℝ) : Prop :=
  0 ≤ ζ ∧ 0 ≤ ρ ∧ ∀ (i : Fin n) (x : E),
    ‖gradient (F_loc i) x‖ ^ 2 ≤ ζ ^ 2 + ρ ^ 2 * ‖gradient F x‖ ^ 2

/-- Defining equation for `BoundedHeterogeneity`. -/
theorem boundedHeterogeneity_def (F_loc : Fin n → E → ℝ) (F : E → ℝ) (ζ ρ : ℝ) :
    BoundedHeterogeneity F_loc F ζ ρ =
      (0 ≤ ζ ∧ 0 ≤ ρ ∧ ∀ (i : Fin n) (x : E),
        ‖gradient (F_loc i) x‖ ^ 2 ≤ ζ ^ 2 + ρ ^ 2 * ‖gradient F x‖ ^ 2) := by rfl

/-- Characterization of `BoundedHeterogeneity`. -/
@[simp, grind =]
theorem boundedHeterogeneity_iff {F_loc : Fin n → E → ℝ} {F : E → ℝ} {ζ ρ : ℝ} :
    BoundedHeterogeneity F_loc F ζ ρ ↔
      0 ≤ ζ ∧ 0 ≤ ρ ∧ ∀ (i : Fin n) (x : E),
        ‖gradient (F_loc i) x‖ ^ 2 ≤ ζ ^ 2 + ρ ^ 2 * ‖gradient F x‖ ^ 2 := by rfl

/-- Stronger bounded gradient-difference condition `‖∇ F_i(x) - ∇ F(x)‖^2 ≤ ξ^2`. -/
def BoundedGradDiff (F_loc : Fin n → E → ℝ) (F : E → ℝ) (ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ ∀ (i : Fin n) (x : E),
    ‖gradient (F_loc i) x - gradient F x‖ ^ 2 ≤ ξ ^ 2

/-- Defining equation for `BoundedGradDiff`. -/
theorem boundedGradDiff_def (F_loc : Fin n → E → ℝ) (F : E → ℝ) (ξ : ℝ) :
    BoundedGradDiff F_loc F ξ =
      (0 ≤ ξ ∧ ∀ (i : Fin n) (x : E),
        ‖gradient (F_loc i) x - gradient F x‖ ^ 2 ≤ ξ ^ 2) := by rfl

/-- Characterization of `BoundedGradDiff`. -/
@[simp, grind =]
theorem boundedGradDiff_iff {F_loc : Fin n → E → ℝ} {F : E → ℝ} {ξ : ℝ} :
    BoundedGradDiff F_loc F ξ ↔
      0 ≤ ξ ∧ ∀ (i : Fin n) (x : E),
        ‖gradient (F_loc i) x - gradient F x‖ ^ 2 ≤ ξ ^ 2 := by rfl

end Assumptions

/-! ### Harmonic Computation Times and Cyclic Update Schedule -/

section HarmonicPredicate

/-- Assumption 6 (Harmonic Periods): worker computation times `τ_i > 0` satisfy
`τ_i / τ_j ∈ ℕ_{≥ 1}` or `τ_j / τ_i ∈ ℕ_{≥ 1}` for all `i, j`. -/
def IsHarmonicPeriods {n : ℕ} (τ : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < τ i) ∧
    ∀ i j : Fin n,
      (∃ q : ℕ, 0 < q ∧ τ i = (q : ℝ) * τ j) ∨
      (∃ q : ℕ, 0 < q ∧ τ j = (q : ℝ) * τ i)

/-- Defining equation for `IsHarmonicPeriods`. -/
theorem isHarmonicPeriods_def {n : ℕ} (τ : Fin n → ℝ) :
    IsHarmonicPeriods τ =
      ((∀ i : Fin n, 0 < τ i) ∧
        ∀ i j : Fin n,
          (∃ q : ℕ, 0 < q ∧ τ i = (q : ℝ) * τ j) ∨
          (∃ q : ℕ, 0 < q ∧ τ j = (q : ℝ) * τ i)) := by rfl

/-- Characterization of `IsHarmonicPeriods`. -/
@[simp, grind =]
theorem isHarmonicPeriods_iff {n : ℕ} {τ : Fin n → ℝ} :
    IsHarmonicPeriods τ ↔
      (∀ i : Fin n, 0 < τ i) ∧
        ∀ i j : Fin n,
          (∃ q : ℕ, 0 < q ∧ τ i = (q : ℝ) * τ j) ∨
          (∃ q : ℕ, 0 < q ∧ τ j = (q : ℝ) * τ i) := by rfl

/-- Division characterization of `IsHarmonicPeriods`: `τ_i / τ_j ∈ ℕ_{≥ 1}` or
`τ_j / τ_i ∈ ℕ_{≥ 1}`. -/
theorem isHarmonicPeriods_iff_div {n : ℕ} {τ : Fin n → ℝ} :
    IsHarmonicPeriods τ ↔
      (∀ i : Fin n, 0 < τ i) ∧
        ∀ i j : Fin n,
          (∃ q : ℕ, 0 < q ∧ τ i / τ j = (q : ℝ)) ∨
          (∃ q : ℕ, 0 < q ∧ τ j / τ i = (q : ℝ)) := by
  rw [isHarmonicPeriods_iff]
  refine and_congr_right fun hpos ↦ forall₂_congr fun i j ↦ ?_
  have hi := (hpos i).ne'
  have hj := (hpos j).ne'
  simp [div_eq_iff hj, div_eq_iff hi]

end HarmonicPredicate

section MeansAndWeights

variable {n : ℕ}

/-- Arithmetic mean computation time `τ_A = (1 / n) ∑_i τ_i`. -/
def arithMeanTime (τ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, τ i

/-- Harmonic mean computation time `τ_H = n / ∑_i τ_i⁻¹`. -/
def harmonicMeanTime (τ : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, (τ i)⁻¹

/-- Defining equation for `arithMeanTime`. -/
theorem arithMeanTime_def (τ : Fin n → ℝ) :
    arithMeanTime τ = (n : ℝ)⁻¹ * ∑ i : Fin n, τ i := by rfl

/-- Defining equation for `harmonicMeanTime`. -/
theorem harmonicMeanTime_def (τ : Fin n → ℝ) :
    harmonicMeanTime τ = (n : ℝ) / ∑ i : Fin n, (τ i)⁻¹ := by rfl

/-- Frequency weights `w̃_i = τ_i⁻¹ / ∑_j τ_j⁻¹` targeted by Vanilla ASGD (`eq:f-tilde`). -/
def freqWeights (τ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (τ i)⁻¹ / ∑ j : Fin n, (τ j)⁻¹

/-- Defining equation for `freqWeights`. -/
theorem freqWeights_def (τ : Fin n → ℝ) :
    freqWeights τ = fun i ↦ (τ i)⁻¹ / ∑ j : Fin n, (τ j)⁻¹ := by rfl

/-- Evaluation formula for `freqWeights`. -/
@[simp]
theorem freqWeights_apply (τ : Fin n → ℝ) (i : Fin n) :
    freqWeights τ i = (τ i)⁻¹ / ∑ j : Fin n, (τ j)⁻¹ := by rfl

/-- Frequency-weighted average objective `F̃(x) = ∑_i w̃_i F_i(x)` (`eq:f-tilde`). -/
def freqWeightedObj {E : Type*} (τ : Fin n → ℝ) (F_loc : Fin n → E → ℝ) (x : E) : ℝ :=
  weightedObj (freqWeights τ) F_loc x

/-- Defining equation for `freqWeightedObj`. -/
theorem freqWeightedObj_def {E : Type*} (τ : Fin n → ℝ) (F_loc : Fin n → E → ℝ) :
    freqWeightedObj τ F_loc = weightedObj (freqWeights τ) F_loc := by rfl

/-- Evaluation formula for `freqWeightedObj`. -/
@[simp]
theorem freqWeightedObj_apply {E : Type*} (τ : Fin n → ℝ) (F_loc : Fin n → E → ℝ) (x : E) :
    freqWeightedObj τ F_loc x = ∑ i : Fin n, freqWeights τ i * F_loc i x := by rfl

end MeansAndWeights

section ComputationTimes

variable {n : ℕ} [NeZero n]

/-- Maximum computation time `τ_max = max_i τ_i`. -/
def maxTime (τ : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty τ

/-- Minimum computation time `τ_min = min_i τ_i`. -/
def minTime (τ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty τ

/-- Defining equation for `maxTime`. -/
theorem maxTime_def (τ : Fin n → ℝ) :
    maxTime τ = Finset.univ.sup' Finset.univ_nonempty τ := by rfl

/-- Defining equation for `minTime`. -/
theorem minTime_def (τ : Fin n → ℝ) :
    minTime τ = Finset.univ.inf' Finset.univ_nonempty τ := by rfl

/-- Each worker time is at most `maxTime τ`. -/
theorem le_maxTime (τ : Fin n → ℝ) (i : Fin n) : τ i ≤ maxTime τ := by
  rw [maxTime_def]
  exact Finset.le_sup' τ (Finset.mem_univ i)

/-- `minTime τ` is at most each worker time. -/
theorem minTime_le (τ : Fin n → ℝ) (i : Fin n) : minTime τ ≤ τ i := by
  rw [minTime_def]
  exact Finset.inf'_le τ (Finset.mem_univ i)

/-- `maxTime τ` is attained by some worker. -/
theorem exists_eq_maxTime (τ : Fin n → ℝ) : ∃ i : Fin n, τ i = maxTime τ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty τ
  exact ⟨i, hi.symm⟩

/-- `maxTime τ > 0` whenever all computation times are positive. -/
theorem maxTime_pos {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) : 0 < maxTime τ :=
  (hτ 0).trans_le (le_maxTime τ 0)

/-- `minTime τ > 0` whenever all computation times are positive. -/
theorem minTime_pos {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) : 0 < minTime τ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
  rw [minTime_def, hi]
  exact hτ i

/-- `arithMeanTime τ > 0` whenever all computation times are positive. -/
theorem arithMeanTime_pos {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) : 0 < arithMeanTime τ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : 0 < ∑ i : Fin n, τ i :=
    Finset.sum_pos (fun i _ ↦ hτ i) Finset.univ_nonempty
  rw [arithMeanTime_def]
  exact mul_pos (inv_pos.mpr hn) hsum

/-- `harmonicMeanTime τ > 0` whenever all computation times are positive. -/
theorem harmonicMeanTime_pos {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) : 0 < harmonicMeanTime τ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : 0 < ∑ i : Fin n, (τ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) Finset.univ_nonempty
  rw [harmonicMeanTime_def]
  exact div_pos hn hsum

/-- Sum of inverse computation times equals `n / harmonicMeanTime τ`. -/
theorem sum_inv_time_eq_div_harmonicMeanTime {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∑ i : Fin n, (τ i)⁻¹ = (n : ℝ) / harmonicMeanTime τ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ i : Fin n, (τ i)⁻¹ ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) Finset.univ_nonempty).ne'
  rw [harmonicMeanTime_def]
  field_simp [hn, hsum]

/-- Harmonic mean is at most arithmetic mean (`τ_H ≤ τ_A`) for positive computation times. -/
theorem harmonicMeanTime_le_arithMeanTime {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    harmonicMeanTime τ ≤ arithMeanTime τ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_pos : 0 < ∑ i : Fin n, (τ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) Finset.univ_nonempty
  have hcs : ((n : ℝ)) ^ 2 ≤ (∑ i : Fin n, τ i) * (∑ i : Fin n, (τ i)⁻¹) := by
    have h1 : ∑ i : Fin n, (Real.sqrt (τ i) * (Real.sqrt (τ i))⁻¹) = (n : ℝ) := by
      simp_rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hτ _)), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ Real.sqrt (τ i)) (fun i : Fin n ↦ (Real.sqrt (τ i))⁻¹)
    rw [h1] at h2
    refine h2.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hτ i).le
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inv_pow, Real.sq_sqrt (hτ i).le]
  rw [harmonicMeanTime_def, arithMeanTime_def, div_le_iff₀ hinv_pos]
  calc
    (n : ℝ) = (n : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
    _ ≤ ((∑ i : Fin n, τ i) * (∑ i : Fin n, (τ i)⁻¹)) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcs (inv_nonneg.mpr hn.le)
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, τ i) * ∑ i : Fin n, (τ i)⁻¹ := by ring

/-- Number of updates `K_i = ⌊τ_max / τ_i⌋` delivered by worker `i` in one cycle. -/
def workerCount (τ : Fin n → ℝ) (i : Fin n) : ℕ :=
  Nat.floor (maxTime τ / τ i)

/-- Defining equation for `workerCount`. -/
theorem workerCount_def (τ : Fin n → ℝ) (i : Fin n) :
    workerCount τ i = Nat.floor (maxTime τ / τ i) := by rfl

/-- Total number of updates `K = ∑_i K_i` in one cycle. -/
def cycleLen (τ : Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, workerCount τ i

/-- Defining equation for `cycleLen`. -/
theorem cycleLen_def (τ : Fin n → ℝ) :
    cycleLen τ = ∑ i : Fin n, workerCount τ i := by rfl

/-- Under `IsHarmonicPeriods τ`, `(workerCount τ i : ℝ) * τ i = maxTime τ` and
`1 ≤ workerCount τ i`. -/
theorem workerCount_mul_time_eq_maxTime {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    (i : Fin n) :
    (workerCount τ i : ℝ) * τ i = maxTime τ ∧ 1 ≤ workerCount τ i := by
  obtain ⟨hpos, hdiv⟩ := hτ
  obtain ⟨j, hj⟩ := exists_eq_maxTime τ
  have hji := hdiv j i
  have hj_le : τ i ≤ τ j := hj ▸ le_maxTime τ i
  have hq : ∃ q : ℕ, 0 < q ∧ τ j = (q : ℝ) * τ i := by
    rcases hji with ⟨q, hq0, hqeq⟩ | ⟨q, hq0, hqeq⟩
    · exact ⟨q, hq0, hqeq⟩
    · have hq1 : (q : ℝ) ≤ (1 : ℕ) := by
        rw [Nat.cast_one]
        nlinarith [hpos j]
      have hq_le : q ≤ 1 := Nat.cast_le.mp hq1
      have hq_eq : q = 1 := Nat.le_antisymm hq_le hq0
      subst hq_eq
      exact ⟨1, Nat.one_pos, by simp only [Nat.cast_one, one_mul] at hqeq ⊢; exact hqeq.symm⟩
  obtain ⟨q, hq0, hqeq⟩ := hq
  have hdiv_eq : maxTime τ / τ i = (q : ℝ) := by
    rw [← hj, hqeq, mul_div_cancel_right₀ _ (hpos i).ne']
  have hwc : workerCount τ i = q := by
    rw [workerCount_def, hdiv_eq, Nat.floor_natCast]
  rw [hwc]
  refine ⟨?_, hq0⟩
  rw [← hj, hqeq]

/-- Under `IsHarmonicPeriods τ`, `(workerCount τ i : ℝ) = maxTime τ / τ i`. -/
theorem workerCount_cast_eq_div {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) (i : Fin n) :
    (workerCount τ i : ℝ) = maxTime τ / τ i := by
  have hpos := hτ.1 i
  exact eq_div_of_mul_eq hpos.ne' (workerCount_mul_time_eq_maxTime hτ i).1

/-- Under `IsHarmonicPeriods τ`, every worker delivers at least one update per cycle. -/
theorem workerCount_pos {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) (i : Fin n) :
    0 < workerCount τ i :=
  (workerCount_mul_time_eq_maxTime hτ i).2

/-- Under `IsHarmonicPeriods τ`, the cycle length `K` is positive. -/
theorem cycleLen_pos {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) : 0 < cycleLen τ := by
  rw [cycleLen_def]
  exact Finset.sum_pos (fun i _ ↦ workerCount_pos hτ i) Finset.univ_nonempty

/-- Under `IsHarmonicPeriods τ`, `K = n * τ_max / τ_H`. -/
theorem cycleLen_eq_mul_div_harmonicMeanTime {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) :
    (cycleLen τ : ℝ) = (n : ℝ) * maxTime τ / harmonicMeanTime τ := by
  rw [cycleLen_def, Nat.cast_sum]
  simp_rw [workerCount_cast_eq_div hτ, div_eq_mul_inv, ← Finset.mul_sum]
  rw [sum_inv_time_eq_div_harmonicMeanTime hτ.1]
  ring

/-- Under `IsHarmonicPeriods τ`, `τ_max / K = τ_H / n`. -/
theorem maxTime_div_cycleLen_eq {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) :
    maxTime τ / (cycleLen τ : ℝ) = harmonicMeanTime τ / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmax : maxTime τ ≠ 0 := (maxTime_pos hτ.1).ne'
  have hH : harmonicMeanTime τ ≠ 0 := (harmonicMeanTime_pos hτ.1).ne'
  have hK : (cycleLen τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleLen_pos hτ).ne'
  rw [cycleLen_eq_mul_div_harmonicMeanTime hτ]
  field_simp [hn, hmax, hH, hK]

/-- Frequency weights are nonnegative for positive computation times. -/
theorem freqWeights_nonneg {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) (i : Fin n) :
    0 ≤ freqWeights τ i := by
  have hsum : 0 < ∑ j : Fin n, (τ j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hτ j)) Finset.univ_nonempty
  rw [freqWeights_apply]
  exact div_nonneg (inv_nonneg.mpr (hτ i).le) hsum.le

/-- Frequency weights sum to `1` for positive computation times. -/
theorem sum_freqWeights_eq_one {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∑ i : Fin n, freqWeights τ i = 1 := by
  have hsum : ∑ j : Fin n, (τ j)⁻¹ ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hτ j)) Finset.univ_nonempty).ne'
  simp_rw [freqWeights_apply, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hsum]

/-- Identity `w̃_i * τ_i = τ_H / n`. -/
theorem freqWeights_mul_time {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) (i : Fin n) :
    freqWeights τ i * τ i = harmonicMeanTime τ / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hi : τ i ≠ 0 := (hτ i).ne'
  rw [freqWeights_apply, sum_inv_time_eq_div_harmonicMeanTime hτ]
  have hH : harmonicMeanTime τ ≠ 0 := (harmonicMeanTime_pos hτ).ne'
  field_simp [hn, hi, hH]

/-- A cyclic schedule `sched : Fin (cycleLen τ) → Fin n` assigns each worker `i` exactly
`workerCount τ i` update slots per cycle. -/
def IsCyclicSchedule (τ : Fin n → ℝ) (sched : Fin (cycleLen τ) → Fin n) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun k ↦ sched k = i).card = workerCount τ i

/-- Defining equation for `IsCyclicSchedule`. -/
theorem isCyclicSchedule_def (τ : Fin n → ℝ) (sched : Fin (cycleLen τ) → Fin n) :
    IsCyclicSchedule τ sched =
      (∀ i : Fin n, (Finset.univ.filter fun k ↦ sched k = i).card = workerCount τ i) := by rfl

/-- Characterization of `IsCyclicSchedule`. -/
@[simp, grind =]
theorem isCyclicSchedule_iff {τ : Fin n → ℝ} {sched : Fin (cycleLen τ) → Fin n} :
    IsCyclicSchedule τ sched ↔
      ∀ i : Fin n, (Finset.univ.filter fun k ↦ sched k = i).card = workerCount τ i := by rfl

/-- Lexicographic key `((r + 1) * τ_i, i, r)` for delivery event `(i, r)` in one cycle. -/
private def deliveryKey (τ : Fin n → ℝ) (p : Σ i : Fin n, Fin (workerCount τ i)) :
    ℝ ×ₗ ℕ ×ₗ ℕ :=
  toLex (((p.2 : ℕ) + 1 : ℝ) * τ p.1, toLex (p.1.val, p.2.val))

private lemma deliveryKey_injective (τ : Fin n → ℝ) : Function.Injective (deliveryKey τ) := by
  rintro ⟨wa, ra⟩ ⟨wb, rb⟩ h
  have h2 := congrArg (fun x : ℝ ×ₗ ℕ ×ₗ ℕ ↦ (ofLex x).2) h
  have hw : wa = wb := Fin.ext (congrArg (fun y : ℕ ×ₗ ℕ ↦ (ofLex y).1) h2)
  have hr : ra.val = rb.val := congrArg (fun y : ℕ ×ₗ ℕ ↦ (ofLex y).2) h2
  subst hw
  congr 1
  exact Fin.ext hr

private lemma card_sigma_workerCount (τ : Fin n → ℝ) :
    (Finset.univ : Finset (Σ i : Fin n, Fin (workerCount τ i))).card = cycleLen τ := by
  rw [Finset.card_univ, Fintype.card_sigma]
  simp [cycleLen_def]

/-- Canonical deterministic cyclic update schedule obtained by ordering delivery events
`(r + 1) * τ_i` in nondecreasing arrival time with ascending worker-index tie-breaking. -/
def canonicalSchedule (τ : Fin n → ℝ) : Fin (cycleLen τ) → Fin n :=
  let _ := LinearOrder.lift' (deliveryKey τ) (deliveryKey_injective τ)
  fun k ↦ ((Finset.univ : Finset (Σ i : Fin n, Fin (workerCount τ i))).orderIsoOfFin
    (card_sigma_workerCount τ) k).1.1

/-- Canonical order bijection between `Fin (cycleLen τ)` and delivery events `(i, r)` sorted by
`(r + 1) * τ_i` and worker index `i`. -/
def canonicalScheduleEquiv (τ : Fin n → ℝ) :
    Fin (cycleLen τ) ≃ Σ i : Fin n, Fin (workerCount τ i) :=
  let _ := LinearOrder.lift' (deliveryKey τ) (deliveryKey_injective τ)
  ((Finset.univ : Finset (Σ i : Fin n, Fin (workerCount τ i))).orderIsoOfFin
    (card_sigma_workerCount τ)).toEquiv.trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)

/-- Every slot `k` of `canonicalSchedule τ` is the worker coordinate of
`canonicalScheduleEquiv τ k`. -/
theorem canonicalSchedule_eq_fst (τ : Fin n → ℝ) (k : Fin (cycleLen τ)) :
    canonicalSchedule τ k = (canonicalScheduleEquiv τ k).1 := by rfl

/-- The canonical delivery-ordered schedule satisfies `IsCyclicSchedule τ`. -/
theorem isCyclicSchedule_canonicalSchedule (τ : Fin n → ℝ) :
    IsCyclicSchedule τ (canonicalSchedule τ) := by
  intro i
  have hcard := Finset.card_equiv (canonicalScheduleEquiv τ)
    (s := Finset.univ.filter fun k ↦ canonicalSchedule τ k = i)
    (t := Finset.univ.filter fun p : (Σ j : Fin n, Fin (workerCount τ j)) ↦ p.1 = i)
    fun k ↦ by simp [canonicalSchedule_eq_fst]
  rw [hcard]
  let eWorker : {p : (Σ j : Fin n, Fin (workerCount τ j)) // p.1 = i} ≃
      Fin (workerCount τ i) :=
    { toFun := fun ⟨p, hp⟩ ↦ hp ▸ p.2
      invFun := fun r ↦ ⟨⟨i, r⟩, rfl⟩
      left_inv := fun ⟨⟨w, r⟩, hw⟩ ↦ by subst hw; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe
    (Finset.univ.filter fun p : (Σ j : Fin n, Fin (workerCount τ j)) ↦ p.1 = i)]
  have hcoe : {p : (Σ j : Fin n, Fin (workerCount τ j)) //
      p ∈ Finset.univ.filter fun p ↦ p.1 = i} ≃
      {p : (Σ j : Fin n, Fin (workerCount τ j)) // p.1 = i} :=
    Equiv.subtypeEquivRight fun p ↦ by simp
  rw [Fintype.card_congr (hcoe.trans eWorker), Fintype.card_fin]

/-- Summing a worker-indexed vector along any cyclic schedule counts each worker `K_i` times. -/
theorem sum_comp_cyclicSchedule {M : Type*} [AddCommMonoid M] {τ : Fin n → ℝ}
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) (v : Fin n → M) :
    ∑ k : Fin (cycleLen τ), v (sched k) = ∑ i : Fin n, workerCount τ i • v i := by
  rw [← Finset.sum_fiberwise Finset.univ sched (fun k ↦ v (sched k))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ k ∈ Finset.univ.filter (fun k ↦ sched k = i), v (sched k)
      = ∑ _k ∈ Finset.univ.filter (fun k ↦ sched k = i), v i :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ = (Finset.univ.filter fun k ↦ sched k = i).card • v i := by
        rw [Finset.sum_const]
    _ = workerCount τ i • v i := by rw [hsched i]

end ComputationTimes

/-! ### Asynchronous SGD, Cyclic Reformulation, and Cycle Quantities -/

section AlgorithmAndStepsizes

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single update step of Asynchronous SGD (`algo:asgd`): server updates `x` using worker `w`'s
stale model `y w` and updates `y w` to the new server iterate. -/
def asgdStep (w : Fin n) (η : ℝ) (g_eval : E → E) (st : E × (Fin n → E)) :
    E × (Fin n → E) :=
  let x_next := st.1 - η • g_eval (st.2 w)
  (x_next, Function.update st.2 w x_next)

/-- Defining equation for `asgdStep`. -/
theorem asgdStep_def (w : Fin n) (η : ℝ) (g_eval : E → E) (st : E × (Fin n → E)) :
    asgdStep w η g_eval st =
      (st.1 - η • g_eval (st.2 w), Function.update st.2 w (st.1 - η • g_eval (st.2 w))) := by
  rfl

/-- Evaluation of the first component of `asgdStep`. -/
@[simp]
theorem asgdStep_fst (w : Fin n) (η : ℝ) (g_eval : E → E) (st : E × (Fin n → E)) :
    (asgdStep w η g_eval st).1 = st.1 - η • g_eval (st.2 w) := by rfl

/-- Evaluation of the second component of `asgdStep`. -/
@[simp]
theorem asgdStep_snd (w : Fin n) (η : ℝ) (g_eval : E → E) (st : E × (Fin n → E)) :
    (asgdStep w η g_eval st).2 =
      Function.update st.2 w (st.1 - η • g_eval (st.2 w)) := by rfl

/-- Full state trajectory `(x_t, y_t)` of Asynchronous SGD (`algo:asgd`). -/
def asgdState (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) :
    ℕ → E × (Fin n → E)
  | 0 => (x₀, fun _ ↦ x₀)
  | t + 1 => asgdStep (w t) (η t) (g_seq t) (asgdState x₀ w η g_seq t)

/-- Base case for `asgdState`. -/
@[simp]
theorem asgdState_zero (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) :
    asgdState x₀ w η g_seq 0 = (x₀, fun _ ↦ x₀) := by rfl

/-- Inductive step for `asgdState`. -/
@[simp]
theorem asgdState_succ (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) (t : ℕ) :
    asgdState x₀ w η g_seq (t + 1) =
      asgdStep (w t) (η t) (g_seq t) (asgdState x₀ w η g_seq t) := by rfl

/-- Server iterate `x_t` of Asynchronous SGD (`algo:asgd`). -/
def asgdIterate (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) (t : ℕ) : E :=
  (asgdState x₀ w η g_seq t).1

/-- Worker model `y_{t, i}` held by worker `i` before update `t` (`algo:asgd`). -/
def asgdWorkerModel (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E)
    (t : ℕ) (i : Fin n) : E :=
  (asgdState x₀ w η g_seq t).2 i

/-- Defining equation for `asgdIterate`. -/
theorem asgdIterate_def (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) (t : ℕ) :
    asgdIterate x₀ w η g_seq t = (asgdState x₀ w η g_seq t).1 := by rfl

/-- Defining equation for `asgdWorkerModel`. -/
theorem asgdWorkerModel_def (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E)
    (t : ℕ) (i : Fin n) :
    asgdWorkerModel x₀ w η g_seq t i = (asgdState x₀ w η g_seq t).2 i := by rfl

/-- Initial server iterate `x_0`. -/
@[simp]
theorem asgdIterate_zero (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) :
    asgdIterate x₀ w η g_seq 0 = x₀ := by rfl

/-- Server update equation `x_{t+1} = x_t - η_t g_t(y_{t, w_t})`. -/
theorem asgdIterate_succ (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E) (t : ℕ) :
    asgdIterate x₀ w η g_seq (t + 1) =
      asgdIterate x₀ w η g_seq t -
        η t • g_seq t (asgdWorkerModel x₀ w η g_seq t (w t)) := by rfl

/-- Initial worker model `y_{0, i} = x_0`. -/
@[simp]
theorem asgdWorkerModel_zero (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E)
    (i : Fin n) :
    asgdWorkerModel x₀ w η g_seq 0 i = x₀ := by rfl

/-- Worker model update when worker `i = w t` delivers a gradient. -/
@[simp]
theorem asgdWorkerModel_succ_self (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E)
    (t : ℕ) :
    asgdWorkerModel x₀ w η g_seq (t + 1) (w t) = asgdIterate x₀ w η g_seq (t + 1) := by
  simp [asgdWorkerModel_def, asgdIterate_def]

/-- Worker model invariance when worker `j ≠ w t`. -/
theorem asgdWorkerModel_succ_ne (x₀ : E) (w : ℕ → Fin n) (η : ℕ → ℝ) (g_seq : ℕ → E → E)
    (t : ℕ) {j : Fin n} (hj : j ≠ w t) :
    asgdWorkerModel x₀ w η g_seq (t + 1) j = asgdWorkerModel x₀ w η g_seq t j := by
  simp [asgdWorkerModel_def, Function.update_of_ne hj]

/-- Periodic worker index `t ↦ sched (t % K)` induced by cyclic schedule `sched : Fin K → Fin n`. -/
def periodicWorker {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (t : ℕ) : Fin n :=
  sched ⟨t % K, Nat.mod_lt t hK⟩

/-- Defining equation for `periodicWorker`. -/
theorem periodicWorker_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (t : ℕ) :
    periodicWorker hK sched t = sched ⟨t % K, Nat.mod_lt t hK⟩ := by rfl

/-- Periodic worker index at cycle `m` and inner step `k < K` equals `sched ⟨k, hk⟩`. -/
@[simp]
theorem periodicWorker_mul_add {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (m : ℕ)
    {k : ℕ} (hk : k < K) :
    periodicWorker hK sched (m * K + k) = sched ⟨k, hk⟩ := by
  simp [periodicWorker_def, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hk]

/-- Stepsize at global step `t` under worker-specific stepsizes `γ_w : Fin n → ℝ`. -/
def workerStepsize {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (t : ℕ) : ℝ :=
  γ_w (periodicWorker hK sched t)

/-- Defining equation for `workerStepsize`. -/
theorem workerStepsize_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) :
    workerStepsize hK sched γ_w = fun t ↦ γ_w (periodicWorker hK sched t) := by rfl

/-- Evaluation of `workerStepsize`. -/
@[simp]
theorem workerStepsize_apply {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (t : ℕ) :
    workerStepsize hK sched γ_w t = γ_w (periodicWorker hK sched t) := by rfl

/-- Inner loop of Algorithm 2 (`algo:asgd-iv`) starting from cycle-start state `st`. -/
def cyclicInnerState {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (m : ℕ) (st : E × (Fin n → E)) : ℕ → E × (Fin n → E)
  | 0 => st
  | k + 1 =>
    if hk : k < K then
      let w_k := sched ⟨k, hk⟩
      asgdStep w_k (γ_w w_k) (g_seq (m * K + k))
        (cyclicInnerState hK sched γ_w g_seq m st k)
    else
      cyclicInnerState hK sched γ_w g_seq m st k

/-- State `(x_k^m, y_k^m)` of Algorithm 2 (`algo:asgd-iv`) at cycle `m` and inner step `k`. -/
def cyclicState {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) : ℕ → ℕ → E × (Fin n → E)
  | 0, k => cyclicInnerState hK sched γ_w g_seq 0 (x₀, fun _ ↦ x₀) k
  | m + 1, k =>
    cyclicInnerState hK sched γ_w g_seq (m + 1)
      (cyclicState hK sched γ_w g_seq x₀ m K) k

/-- Server inner iterate `x_k^m` of Algorithm 2 (`algo:asgd-iv`). -/
def cyclicIterate {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m k : ℕ) : E :=
  (cyclicState hK sched γ_w g_seq x₀ m k).1

/-- Worker model `y_{k, i}^m` of Algorithm 2 (`algo:asgd-iv`). -/
def cyclicWorkerModel {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m k : ℕ) (i : Fin n) : E :=
  (cyclicState hK sched γ_w g_seq x₀ m k).2 i

/-- Outer cycle iterate `x^m = x_0^m` of Algorithm 2 (`algo:asgd-iv`). -/
def cycleIterate {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) : E :=
  cyclicIterate hK sched γ_w g_seq x₀ m 0

/-- Defining equation for `cyclicIterate`. -/
theorem cyclicIterate_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m k : ℕ) :
    cyclicIterate hK sched γ_w g_seq x₀ m k =
      (cyclicState hK sched γ_w g_seq x₀ m k).1 := by rfl

/-- Defining equation for `cyclicWorkerModel`. -/
theorem cyclicWorkerModel_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m k : ℕ) (i : Fin n) :
    cyclicWorkerModel hK sched γ_w g_seq x₀ m k i =
      (cyclicState hK sched γ_w g_seq x₀ m k).2 i := by rfl

/-- Defining equation for `cycleIterate`. -/
theorem cycleIterate_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    cycleIterate hK sched γ_w g_seq x₀ m =
      cyclicIterate hK sched γ_w g_seq x₀ m 0 := by rfl

/-- Exact correspondence between Algorithm 2 (`cyclicState`) and Algorithm 1 (`asgdState`). -/
theorem cyclicState_eq_asgdState {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    ∀ k ≤ K, cyclicState hK sched γ_w g_seq x₀ m k =
      asgdState x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
        (m * K + k) := by
  induction m with
  | zero =>
    intro k hk
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      rfl
    | succ k ih =>
      have hk' : k < K := hk
      have ihk := ih (Nat.le_of_lt hk')
      simp only [cyclicState, cyclicInnerState, hk', ↓reduceDIte, zero_mul, zero_add] at ihk ⊢
      rw [ihk, asgdState_succ]
      simp [workerStepsize_apply, periodicWorker_def, Nat.mod_eq_of_lt hk']
  | succ m ihm =>
    intro k hk
    induction k with
    | zero =>
      have ihK := ihm K le_rfl
      simpa only [cyclicState, cyclicInnerState, Nat.add_zero, Nat.succ_mul] using ihK
    | succ k ih =>
      have hk' : k < K := hk
      have ihk := ih (Nat.le_of_lt hk')
      simp only [cyclicState] at ihk ⊢
      simp only [cyclicInnerState, hk', ↓reduceDIte, ihk]
      rw [show (m + 1) * K + (k + 1) = ((m + 1) * K + k) + 1 by ring, asgdState_succ]
      simp [workerStepsize_apply, periodicWorker_mul_add hK sched (m + 1) hk']

/-- Server inner iterate `cyclicIterate` equals `asgdIterate` at `m * K + k`. -/
theorem cyclicIterate_eq_asgdIterate {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) {m k : ℕ} (hk : k ≤ K) :
    cyclicIterate hK sched γ_w g_seq x₀ m k =
      asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
        (m * K + k) := by
  rw [cyclicIterate_def, asgdIterate_def, cyclicState_eq_asgdState hK sched γ_w g_seq x₀ m k hk]

/-- Worker model `cyclicWorkerModel` equals `asgdWorkerModel` at `m * K + k`. -/
theorem cyclicWorkerModel_eq_asgdWorkerModel {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) {m k : ℕ} (hk : k ≤ K) (i : Fin n) :
    cyclicWorkerModel hK sched γ_w g_seq x₀ m k i =
      asgdWorkerModel x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
        (m * K + k) i := by
  rw [cyclicWorkerModel_def, asgdWorkerModel_def,
    cyclicState_eq_asgdState hK sched γ_w g_seq x₀ m k hk]

/-- Outer cycle iterate `cycleIterate` equals `asgdIterate` at `m * K`. -/
theorem cycleIterate_eq_asgdIterate {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    cycleIterate hK sched γ_w g_seq x₀ m =
      asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq (m * K) := by
  rw [cycleIterate_def, cyclicIterate_eq_asgdIterate hK sched γ_w g_seq x₀ (Nat.zero_le K),
    Nat.add_zero]

/-- Rescaled ASGD worker-specific stepsize `γ_i = γ * τ_i * (τ_H / (n * τ_max))`
(`eq:learning-rates-equal`). -/
def rescaledStepsize [NeZero n] (τ : Fin n → ℝ) (γ : ℝ) (i : Fin n) : ℝ :=
  γ * τ i * (harmonicMeanTime τ / ((n : ℝ) * maxTime τ))

/-- Defining equation for `rescaledStepsize`. -/
theorem rescaledStepsize_def [NeZero n] (τ : Fin n → ℝ) (γ : ℝ) :
    rescaledStepsize τ γ =
      fun i ↦ γ * τ i * (harmonicMeanTime τ / ((n : ℝ) * maxTime τ)) := by rfl

/-- Evaluation formula for `rescaledStepsize`. -/
@[simp]
theorem rescaledStepsize_apply [NeZero n] (τ : Fin n → ℝ) (γ : ℝ) (i : Fin n) :
    rescaledStepsize τ γ i =
      γ * τ i * (harmonicMeanTime τ / ((n : ℝ) * maxTime τ)) := by rfl

/-- Vanilla ASGD equal worker stepsize `γ_i = γ / K`. -/
def vanillaStepsize (K : ℕ) (γ : ℝ) (_ : Fin n) : ℝ :=
  γ / (K : ℝ)

/-- Defining equation for `vanillaStepsize`. -/
theorem vanillaStepsize_def (K : ℕ) (γ : ℝ) :
    vanillaStepsize (n := n) K γ = fun _ ↦ γ / (K : ℝ) := by rfl

/-- Evaluation formula for `vanillaStepsize`. -/
@[simp]
theorem vanillaStepsize_apply (K : ℕ) (γ : ℝ) (i : Fin n) :
    vanillaStepsize K γ i = γ / (K : ℝ) := by rfl

/-- Cycle stepsize `α = ∑_{k=0}^{K-1} γ_{i_k}` (`eq:alpha-def`). -/
def cycleStepsize {K : ℕ} (γ_w : Fin n → ℝ) (sched : Fin K → Fin n) : ℝ :=
  ∑ k : Fin K, γ_w (sched k)

/-- Sum of squared stepsizes over a cycle `A = ∑_{k=0}^{K-1} γ_{i_k}^2` (`eq:A-def`). -/
def sumSqStepsize {K : ℕ} (γ_w : Fin n → ℝ) (sched : Fin K → Fin n) : ℝ :=
  ∑ k : Fin K, (γ_w (sched k)) ^ 2

/-- Maximum worker stepsize `γ_max = max_i γ_i`. -/
def maxStepsize [NeZero n] (γ_w : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty γ_w

/-- Defining equation for `cycleStepsize`. -/
theorem cycleStepsize_def {K : ℕ} (γ_w : Fin n → ℝ) (sched : Fin K → Fin n) :
    cycleStepsize γ_w sched = ∑ k : Fin K, γ_w (sched k) := by rfl

/-- Defining equation for `sumSqStepsize`. -/
theorem sumSqStepsize_def {K : ℕ} (γ_w : Fin n → ℝ) (sched : Fin K → Fin n) :
    sumSqStepsize γ_w sched = ∑ k : Fin K, (γ_w (sched k)) ^ 2 := by rfl

/-- Defining equation for `maxStepsize`. -/
theorem maxStepsize_def [NeZero n] (γ_w : Fin n → ℝ) :
    maxStepsize γ_w = Finset.univ.sup' Finset.univ_nonempty γ_w := by rfl

/-- Every worker stepsize is bounded by `maxStepsize γ_w`. -/
theorem le_maxStepsize [NeZero n] (γ_w : Fin n → ℝ) (i : Fin n) :
    γ_w i ≤ maxStepsize γ_w := by
  rw [maxStepsize_def]
  exact Finset.le_sup' γ_w (Finset.mem_univ i)

/-- Relation `A ≤ γ_max * α` for nonnegative stepsizes. -/
theorem sumSqStepsize_le_maxStepsize_mul_cycleStepsize [NeZero n] {K : ℕ} {γ_w : Fin n → ℝ}
    (hγ : ∀ i, 0 ≤ γ_w i) (sched : Fin K → Fin n) :
    sumSqStepsize γ_w sched ≤ maxStepsize γ_w * cycleStepsize γ_w sched := by
  rw [sumSqStepsize_def, cycleStepsize_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_maxStepsize γ_w (sched k)) (hγ (sched k))

/-- Relation `α ≤ K * γ_max`. -/
theorem cycleStepsize_le_mul_maxStepsize [NeZero n] {K : ℕ} (γ_w : Fin n → ℝ)
    (sched : Fin K → Fin n) :
    cycleStepsize γ_w sched ≤ (K : ℝ) * maxStepsize γ_w := by
  rw [cycleStepsize_def]
  calc
    ∑ k : Fin K, γ_w (sched k) ≤ ∑ _k : Fin K, maxStepsize γ_w :=
      Finset.sum_le_sum fun k _ ↦ le_maxStepsize γ_w (sched k)
    _ = (K : ℝ) * maxStepsize γ_w := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Relation `A ≤ K * γ_max^2` for nonnegative stepsizes. -/
theorem sumSqStepsize_le_mul_maxStepsize_sq [NeZero n] {K : ℕ} {γ_w : Fin n → ℝ}
    (hγ : ∀ i, 0 ≤ γ_w i) (sched : Fin K → Fin n) :
    sumSqStepsize γ_w sched ≤ (K : ℝ) * maxStepsize γ_w ^ 2 := by
  have h1 := sumSqStepsize_le_maxStepsize_mul_cycleStepsize hγ sched
  have h2 := cycleStepsize_le_mul_maxStepsize γ_w sched
  have hmax : 0 ≤ maxStepsize γ_w := (hγ 0).trans (le_maxStepsize γ_w 0)
  calc
    sumSqStepsize γ_w sched ≤ maxStepsize γ_w * cycleStepsize γ_w sched := h1
    _ ≤ maxStepsize γ_w * ((K : ℝ) * maxStepsize γ_w) :=
      mul_le_mul_of_nonneg_left h2 hmax
    _ = (K : ℝ) * maxStepsize γ_w ^ 2 := by ring

/-- Cycle stepsize for proportional stepsizes `γ_i = c * w_i * τ_i` with `∑ w_i = 1` equals
`c * τ_max`. -/
theorem cycleStepsize_prop_weights [NeZero n] {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (hw_sum : ∑ i : Fin n, w i = 1) (c : ℝ) :
    cycleStepsize (fun i ↦ c * w i * τ i) sched = c * maxTime τ := by
  rw [cycleStepsize_def, sum_comp_cyclicSchedule hsched (fun i ↦ c * w i * τ i)]
  simp only [nsmul_eq_mul]
  calc
    ∑ i : Fin n, (workerCount τ i : ℝ) * (c * w i * τ i)
      = ∑ i : Fin n, c * w i * ((workerCount τ i : ℝ) * τ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, c * w i * maxTime τ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(workerCount_mul_time_eq_maxTime hτ i).1]
    _ = c * (∑ i : Fin n, w i) * maxTime τ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ = c * maxTime τ := by rw [hw_sum, mul_one]

/-- Rescaled ASGD stepsizes are positive when `γ > 0` and computation times are positive. -/
theorem rescaledStepsize_pos [NeZero n] {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i)
    {γ : ℝ} (hγ : 0 < γ) (i : Fin n) :
    0 < rescaledStepsize τ γ i := by
  rw [rescaledStepsize_apply]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact mul_pos (mul_pos hγ (hτ i))
    (div_pos (harmonicMeanTime_pos hτ) (mul_pos hn (maxTime_pos hτ)))

/-- Cycle stepsize for Rescaled ASGD equals `γ * τ_H`. -/
theorem cycleStepsize_rescaled [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) (γ : ℝ) :
    cycleStepsize (rescaledStepsize τ γ) sched = γ * harmonicMeanTime τ := by
  have h1 := cycleStepsize_prop_weights hτ hsched
    (w := fun _ ↦ (n : ℝ)⁻¹) (by simp [NeZero.ne n])
    (γ * harmonicMeanTime τ / maxTime τ)
  have hmax : maxTime τ ≠ 0 := (maxTime_pos hτ.1).ne'
  have hfun : (fun i : Fin n ↦ (γ * harmonicMeanTime τ / maxTime τ) * (n : ℝ)⁻¹ * τ i) =
      rescaledStepsize τ γ := by
    ext i
    rw [rescaledStepsize_apply]
    ring
  rw [hfun] at h1
  rw [h1, div_mul_cancel₀ _ hmax]

/-- Sum of squared stepsizes for Rescaled ASGD equals `γ^2 * τ_H * τ_A / K`. -/
theorem sumSqStepsize_rescaled [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) (γ : ℝ) :
    sumSqStepsize (rescaledStepsize τ γ) sched =
      γ ^ 2 * harmonicMeanTime τ * arithMeanTime τ / (cycleLen τ : ℝ) := by
  rw [sumSqStepsize_def, sum_comp_cyclicSchedule hsched (fun i ↦ (rescaledStepsize τ γ i) ^ 2)]
  simp only [nsmul_eq_mul, rescaledStepsize_apply]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmax : maxTime τ ≠ 0 := (maxTime_pos hτ.1).ne'
  have hH : harmonicMeanTime τ ≠ 0 := (harmonicMeanTime_pos hτ.1).ne'
  calc
    ∑ i : Fin n, (workerCount τ i : ℝ) *
        (γ * τ i * (harmonicMeanTime τ / ((n : ℝ) * maxTime τ))) ^ 2
      = ∑ i : Fin n, γ ^ 2 * (harmonicMeanTime τ) ^ 2 / ((n : ℝ) ^ 2 * (maxTime τ) ^ 2) *
          (((workerCount τ i : ℝ) * τ i) * τ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, γ ^ 2 * (harmonicMeanTime τ) ^ 2 / ((n : ℝ) ^ 2 * (maxTime τ) ^ 2) *
          (maxTime τ * τ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(workerCount_mul_time_eq_maxTime hτ i).1]
    _ = γ ^ 2 * (harmonicMeanTime τ) ^ 2 / ((n : ℝ) ^ 2 * maxTime τ) * ∑ i : Fin n, τ i := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        field_simp [hn, hmax]
    _ = γ ^ 2 * (harmonicMeanTime τ) ^ 2 * arithMeanTime τ / ((n : ℝ) * maxTime τ) := by
        rw [arithMeanTime_def]
        field_simp [hn, hmax]
    _ = γ ^ 2 * harmonicMeanTime τ * arithMeanTime τ / (cycleLen τ : ℝ) := by
        rw [cycleLen_eq_mul_div_harmonicMeanTime hτ]
        field_simp [hn, hmax, hH]

/-- Maximum worker stepsize for Rescaled ASGD equals `γ * τ_max / K`. -/
theorem maxStepsize_rescaled [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    maxStepsize (rescaledStepsize τ γ) = γ * maxTime τ / (cycleLen τ : ℝ) := by
  have hmax_pos : 0 < maxTime τ := maxTime_pos hτ.1
  have hH_div : harmonicMeanTime τ / (n : ℝ) = maxTime τ / (cycleLen τ : ℝ) :=
    (maxTime_div_cycleLen_eq hτ).symm
  have hfac_eq : harmonicMeanTime τ / ((n : ℝ) * maxTime τ) = (cycleLen τ : ℝ)⁻¹ := by
    rw [← div_div, hH_div, div_div, mul_comm (cycleLen τ : ℝ), ← div_div,
      div_self hmax_pos.ne', one_div]
  rw [maxStepsize_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [rescaledStepsize_apply, hfac_eq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_maxTime τ i) hγ) (Nat.cast_nonneg _)
  · obtain ⟨i₀, hi₀⟩ := exists_eq_maxTime τ
    have hle := Finset.le_sup' (rescaledStepsize τ γ) (Finset.mem_univ i₀)
    refine le_trans ?_ hle
    rw [rescaledStepsize_apply, hi₀, hfac_eq, div_eq_mul_inv]

/-- Cycle stepsize for Vanilla ASGD equals `γ`. -/
theorem cycleStepsize_vanilla [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    (sched : Fin (cycleLen τ) → Fin n) (γ : ℝ) :
    cycleStepsize (vanillaStepsize (cycleLen τ) γ) sched = γ := by
  have hK : (cycleLen τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleLen_pos hτ).ne'
  rw [cycleStepsize_def]
  simp only [vanillaStepsize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel₀ γ hK

/-- Sum of squared stepsizes for Vanilla ASGD equals `γ^2 / K`. -/
theorem sumSqStepsize_vanilla [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    (sched : Fin (cycleLen τ) → Fin n) (γ : ℝ) :
    sumSqStepsize (vanillaStepsize (cycleLen τ) γ) sched = γ ^ 2 / (cycleLen τ : ℝ) := by
  have hK : (cycleLen τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleLen_pos hτ).ne'
  rw [sumSqStepsize_def]
  simp only [vanillaStepsize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hK]

/-- Maximum stepsize for Vanilla ASGD equals `γ / K`. -/
theorem maxStepsize_vanilla [NeZero n] (K : ℕ) (γ : ℝ) :
    maxStepsize (vanillaStepsize (n := n) K γ) = γ / (K : ℝ) := by
  rw [maxStepsize_def]
  simp [vanillaStepsize_apply]

/-- Proportional weight representation of Vanilla ASGD stepsizes:
`vanillaStepsize (cycleLen τ) γ i = (γ / maxTime τ) * freqWeights τ i * τ i`. -/
theorem vanillaStepsize_eq_prop_freqWeights [NeZero n] {τ : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) (γ : ℝ) (i : Fin n) :
    vanillaStepsize (cycleLen τ) γ i =
      (γ / maxTime τ) * freqWeights τ i * τ i := by
  have hmax : maxTime τ ≠ 0 := (maxTime_pos hτ.1).ne'
  have hK : (cycleLen τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleLen_pos hτ).ne'
  rw [vanillaStepsize_apply, mul_assoc, freqWeights_mul_time hτ.1 i,
    ← maxTime_div_cycleLen_eq hτ]
  field_simp [hmax, hK]

/-- Accumulated gradient step over cycle `m`:
`S_m = ∑_{k=0}^{K-1} γ_{i_k} • g_{mK + k}(y_{k, i_k}^m)`. -/
def cycleStep {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) : E :=
  ∑ k : Fin K, γ_w (sched k) •
    g_seq (m * K + k) (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k))

/-- Defining equation for `cycleStep`. -/
theorem cycleStep_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    cycleStep hK sched γ_w g_seq x₀ m =
      ∑ k : Fin K, γ_w (sched k) •
        g_seq (m * K + k) (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)) := by rfl

section NormedCycleDefs

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- Cycle bias `b_m = ∑_{k=0}^{K-1} γ_{i_k} • (∇ F_{i_k}(y_{k, i_k}^m) - ∇ F_{i_k}(x^m))`
(`eq:bias-def`). -/
def cycleBias {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E' → ℝ) (g_seq : ℕ → E' → E') (x₀ : E') (m : ℕ) : E' :=
  ∑ k : Fin K, γ_w (sched k) •
    (gradient (F_loc (sched k))
        (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)) -
      gradient (F_loc (sched k)) (cycleIterate hK sched γ_w g_seq x₀ m))

/-- Cycle noise `ν_m = ∑_{k=0}^{K-1} γ_{i_k} • (g_{mK + k}(y_{k, i_k}^m) - ∇ F_{i_k}(y_{k, i_k}^m))`
(`eq:noise-def`). -/
def cycleNoise {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E' → ℝ) (g_seq : ℕ → E' → E') (x₀ : E') (m : ℕ) : E' :=
  ∑ k : Fin K, γ_w (sched k) •
    (g_seq (m * K + k) (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)) -
      gradient (F_loc (sched k))
        (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)))

/-- Defining equation for `cycleBias`. -/
theorem cycleBias_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E' → ℝ) (g_seq : ℕ → E' → E') (x₀ : E') (m : ℕ) :
    cycleBias hK sched γ_w F_loc g_seq x₀ m =
      ∑ k : Fin K, γ_w (sched k) •
        (gradient (F_loc (sched k))
            (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)) -
          gradient (F_loc (sched k)) (cycleIterate hK sched γ_w g_seq x₀ m)) := by rfl

/-- Defining equation for `cycleNoise`. -/
theorem cycleNoise_def {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E' → ℝ) (g_seq : ℕ → E' → E') (x₀ : E') (m : ℕ) :
    cycleNoise hK sched γ_w F_loc g_seq x₀ m =
      ∑ k : Fin K, γ_w (sched k) •
        (g_seq (m * K + k) (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k)) -
          gradient (F_loc (sched k))
            (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched k))) := by rfl

end NormedCycleDefs

/-- The cycle step equals the difference between consecutive cycle iterates:
`S_m = x^m - x^{m+1}`. -/
theorem cycleIterate_sub_succ_eq_cycleStep {K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    cycleIterate hK sched γ_w g_seq x₀ m -
        cycleIterate hK sched γ_w g_seq x₀ (m + 1) =
      cycleStep hK sched γ_w g_seq x₀ m := by
  have hprefix : ∀ j ≤ K,
      asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq (m * K) -
          asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
            (m * K + j) =
        ∑ k ∈ Finset.range j,
          (if hk : k < K then
            γ_w (sched ⟨k, hk⟩) •
              g_seq (m * K + k)
                (cyclicWorkerModel hK sched γ_w g_seq x₀ m k (sched ⟨k, hk⟩))
          else 0) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < K := hj
      have ihj := ih (Nat.le_of_lt hj')
      rw [Finset.sum_range_succ, ← ihj, show m * K + (j + 1) = (m * K + j) + 1 by ring,
        asgdIterate_succ, workerStepsize_apply, periodicWorker_mul_add hK sched m hj',
        ← cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w g_seq x₀ (Nat.le_of_lt hj')
          (sched ⟨j, hj'⟩)]
      simp only [hj', ↓reduceDIte]
      abel
  have hK_eq := hprefix K le_rfl
  rw [cycleIterate_eq_asgdIterate, cycleIterate_eq_asgdIterate, Nat.succ_mul, hK_eq,
    cycleStep_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [k.isLt, ↓reduceDIte]

end AlgorithmAndStepsizes

end Papers.arxiv_2605_13434

end
