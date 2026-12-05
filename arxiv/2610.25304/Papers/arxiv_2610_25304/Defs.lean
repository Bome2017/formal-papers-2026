module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Lodhi, "Variance Reduction Note 2:
   The Convergence of SPIDER", arXiv:2610.25304, https://arxiv.org/abs/2610.25304v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# SPIDER-SFO Oracle Setup, Clipped Normalized Update, and Trajectory Recursion

This module formalizes the stochastic first-order oracle assumptions, finite-sum specialization,
discrete path identity, clipped normalized step size, and recursive SPIDER-SFO trajectory from
Sections 1 and 2 of Alina Lodhi, *"Variance Reduction Note 2: The Convergence of SPIDER"*
(`arXiv:2610.25304v1`).

## Main declarations

* `Papers.arxiv_2610_25304.IsStochasticGradientOracle`,
  `Papers.arxiv_2610_25304.HasBoundedGradientVariance`: unbiasedness, mean-square smoothness,
  and online variance bounds (`ass:oracle`, `eq:oracle`, `eq:variance`).
* `Papers.arxiv_2610_25304.IsStochasticGradientOracle.hasLipschitzGrad`: `L`-smoothness of the
  expected objective via Hilbert-space Jensen's inequality.
* `Papers.arxiv_2610_25304.finiteSumObj`, `Papers.arxiv_2610_25304.finiteSumGrad`,
  `Papers.arxiv_2610_25304.isStochasticGradientOracle_finiteSum`: finite-sum objective and
  uniform-sampling stochastic gradient oracle (`eq:problem`).
* `Papers.arxiv_2610_25304.grad_eq_grad_refresh_add_sum_Ioc`: discrete path telescoping identity
  for the gradient along an epoch.
* `Papers.arxiv_2610_25304.spiderStepsize`, `Papers.arxiv_2610_25304.spiderNextIterate`,
  `Papers.arxiv_2610_25304.spiderStepsize_pos`,
  `Papers.arxiv_2610_25304.spiderStepsize_le_inv_two_mul`,
  `Papers.arxiv_2610_25304.norm_spiderNextIterate_sub_le`: clipped normalized step size and
  pointwise movement bounds (`eq:update`, `eq:step-properties`).
* `Papers.arxiv_2610_25304.spiderIterate`, `Papers.arxiv_2610_25304.spiderEstimator`,
  `Papers.arxiv_2610_25304.spiderError`: recursive SPIDER-SFO iterates, gradient estimators,
  and estimation errors (`eq:estimator`, `eq:update`).

## Source correspondence

From `main.tex` (`arXiv:2610.25304v1`):

* Section 1 (`eq:problem`, lines 47–61): `finiteSumObj`, `finiteSumGrad`,
  `grad_eq_grad_refresh_add_sum_Ioc`.
* Section 2 (`ass:oracle`, `eq:oracle`, `eq:variance`, lines 74–95):
  `IsStochasticGradientOracle`, `HasBoundedGradientVariance`,
  `IsStochasticGradientOracle.hasLipschitzGrad`, `isStochasticGradientOracle_finiteSum`.
* Section 2 (`eq:estimator`, `eq:update`, `eq:step-properties`, lines 99–122):
  `spiderStepsize`, `spiderNextIterate`, `spiderStepsize_pos`,
  `spiderStepsize_le_inv_two_mul`, `norm_spiderNextIterate_sub_le`,
  `spiderIterate`, `spiderEstimator`, `spiderError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2610_25304

/-! ### Stochastic gradient oracle and smoothness -/

section OracleDefs

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Ξ]

/-- Stochastic first-order oracle condition (`ass:oracle`, `eq:oracle`): `0 < L`, `gradF` is the
Fréchet gradient of `F`, `g` is jointly strongly measurable with finite second moments under `μ`,
unbiased (`∫ ξ, g x ξ ∂μ = gradF x`), and mean-square `L`-smooth
(`∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2`). -/
def IsStochasticGradientOracle (F : E → ℝ) (gradF : E → E) (g : E → Ξ → E)
    (μ : Measure Ξ) (L : ℝ) : Prop :=
  0 < L ∧
    (∀ x : E, HasFDerivAt F (innerSL ℝ (gradF x)) x) ∧
    StronglyMeasurable (Function.uncurry g) ∧
    (∀ x : E, MemLp (g x) 2 μ) ∧
    (∀ x : E, ∫ ξ, g x ξ ∂μ = gradF x) ∧
    ∀ x y : E, ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2

/-- Characterization of `IsStochasticGradientOracle`. -/
@[simp, grind =]
theorem isStochasticGradientOracle_iff {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E}
    {μ : Measure Ξ} {L : ℝ} :
    IsStochasticGradientOracle F gradF g μ L ↔
      0 < L ∧
        (∀ x : E, HasFDerivAt F (innerSL ℝ (gradF x)) x) ∧
        StronglyMeasurable (Function.uncurry g) ∧
        (∀ x : E, MemLp (g x) 2 μ) ∧
        (∀ x : E, ∫ ξ, g x ξ ∂μ = gradF x) ∧
        ∀ x y : E, ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2 :=
  Iff.rfl

end OracleDefs

section BoundedVarianceDefs

variable {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]

/-- Online bounded-variance condition (`eq:variance`): `0 ≤ σ` and
`∫ ξ, ‖g x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2` for every `x : E`. -/
def HasBoundedGradientVariance (gradF : E → E) (g : E → Ξ → E)
    (μ : Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x : E, ∫ ξ, ‖g x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2

/-- Characterization of `HasBoundedGradientVariance`. -/
@[simp, grind =]
theorem hasBoundedGradientVariance_iff {gradF : E → E} {g : E → Ξ → E}
    {μ : Measure Ξ} {σ : ℝ} :
    HasBoundedGradientVariance gradF g μ σ ↔
      0 ≤ σ ∧ ∀ x : E, ∫ ξ, ‖g x ξ - gradF x‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  Iff.rfl

end BoundedVarianceDefs

namespace IsStochasticGradientOracle

section Projections

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Ξ]

/-- Positive smoothness constant `0 < L`. -/
theorem pos {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) : 0 < L :=
  h.1

/-- Nonnegative smoothness constant `0 ≤ L`. -/
theorem nonneg {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) : 0 ≤ L :=
  h.1.le

/-- Fréchet differentiability of `F` with gradient `gradF x`. -/
theorem hasFDerivAt {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) (x : E) :
    HasFDerivAt F (innerSL ℝ (gradF x)) x :=
  h.2.1 x

/-- Joint strong measurability of `Function.uncurry g`. -/
theorem stronglyMeasurable_uncurry {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E}
    {μ : Measure Ξ} {L : ℝ} (h : IsStochasticGradientOracle F gradF g μ L) :
    StronglyMeasurable (Function.uncurry g) :=
  h.2.2.1

/-- Square-integrability of `g x` under `μ`. -/
theorem memLp {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) (x : E) :
    MemLp (g x) 2 μ :=
  h.2.2.2.1 x

/-- Unbiasedness `∫ ξ, g x ξ ∂μ = gradF x`. -/
theorem unbiased {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) (x : E) :
    ∫ ξ, g x ξ ∂μ = gradF x :=
  h.2.2.2.2.1 x

/-- Mean-square smoothness `∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2`. -/
theorem meanSquareSmooth {F : E → ℝ} {gradF : E → E} {g : E → Ξ → E} {μ : Measure Ξ} {L : ℝ}
    (h : IsStochasticGradientOracle F gradF g μ L) (x y : E) :
    ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ ≤ L ^ 2 * ‖x - y‖ ^ 2 :=
  h.2.2.2.2.2 x y

end Projections

section Jensen

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Ξ]

/-- **Jensen implication (`ass:oracle`)**: on a probability space, mean-square `L`-smoothness of
the unbiased stochastic gradient implies coordinate-free `L`-smoothness `TauCeti.HasLipschitzGrad`
of `(F, gradF)`. -/
theorem hasLipschitzGrad {μ : Measure Ξ} [IsProbabilityMeasure μ] {F : E → ℝ} {gradF : E → E}
    {g : E → Ξ → E} {L : ℝ} (h : IsStochasticGradientOracle F gradF g μ L) :
    TauCeti.HasLipschitzGrad L F gradF := by
  refine ⟨h.nonneg, h.hasFDerivAt, fun x y ↦ ?_⟩
  have hdiff_L2 : MemLp (fun ξ ↦ g x ξ - g y ξ) 2 μ := (h.memLp x).sub (h.memLp y)
  have hnorm_int : Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖) μ :=
    (hdiff_L2.integrable one_le_two).norm
  have hsq_int : Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖ ^ 2) μ :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hnorm_le : ‖gradF x - gradF y‖ ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ∂μ := by
    rw [← h.unbiased x, ← h.unbiased y, ← integral_sub ((h.memLp x).integrable one_le_two)
      ((h.memLp y).integrable one_le_two)]
    exact norm_integral_le_integral_norm _
  have hcs : (∫ ξ, ‖g x ξ - g y ξ‖ ∂μ) ^ 2 ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ := by
    set c : ℝ := ∫ ξ, ‖g x ξ - g y ξ‖ ∂μ
    have hvar_nn : 0 ≤ ∫ ξ, (‖g x ξ - g y ξ‖ - c) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp :
        (fun ξ ↦ (‖g x ξ - g y ξ‖ - c) ^ 2) =
          fun ξ ↦ (‖g x ξ - g y ξ‖ ^ 2 - 2 * c * ‖g x ξ - g y ξ‖) + c ^ 2 := by
      ext ξ; ring
    have hint1 : Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖ ^ 2 - 2 * c * ‖g x ξ - g y ξ‖) μ :=
      hsq_int.sub (hnorm_int.const_mul (2 * c))
    rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
      integral_sub hsq_int (hnorm_int.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar_nn
    dsimp only [c] at hvar_nn ⊢
    nlinarith
  have hsq_le : ‖gradF x - gradF y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    calc ‖gradF x - gradF y‖ ^ 2
        ≤ (∫ ξ, ‖g x ξ - g y ξ‖ ∂μ) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_norm, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            exact hnorm_le)
      _ ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂μ := hcs
      _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := h.meanSquareSmooth x y
      _ = (L * ‖x - y‖) ^ 2 := by ring
  have hR_nn : 0 ≤ L * ‖x - y‖ := mul_nonneg h.nonneg (norm_nonneg _)
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_norm, abs_of_nonneg hR_nn] at habs

end Jensen

end IsStochasticGradientOracle

/-! ### Finite-sum objective and discrete path identity -/

section FiniteSumDefs

variable {E : Type*}

/-- Finite-sum objective `F(x) = n⁻¹ ∑ i, f_i(x)` (`eq:problem`). -/
def finiteSumObj {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional expansion of `finiteSumObj`. -/
theorem finiteSumObj_def {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    finiteSumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x :=
  rfl

/-- Finite-sum gradient `∇F(x) = n⁻¹ ∑ i, gradf_i(x)` (`eq:problem`). -/
def finiteSumGrad [AddCommMonoid E] [Module ℝ E] {n : ℕ} (gradf : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i x

/-- Definitional expansion of `finiteSumGrad`. -/
theorem finiteSumGrad_def [AddCommMonoid E] [Module ℝ E] {n : ℕ} (gradf : Fin n → E → E) (x : E) :
    finiteSumGrad gradf x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i x :=
  rfl

end FiniteSumDefs

section FiniteSumCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet differentiability of `finiteSumObj f` with gradient `finiteSumGrad gradf`. -/
theorem hasFDerivAt_finiteSumObj {n : ℕ} {f : Fin n → E → ℝ} {gradf : Fin n → E → E}
    (hf : ∀ i : Fin n, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (gradf i x)) x) (x : E) :
    HasFDerivAt (finiteSumObj f) (innerSL ℝ (finiteSumGrad gradf x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
      (∑ i ∈ Finset.univ, innerSL ℝ (gradf i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hf i x
  have hsmul := hsum.const_mul (n : ℝ)⁻¹
  convert hsmul using 1
  · rfl
  · ext v
    rw [FunLike.coe_smul, Pi.smul_apply, sum_apply, finiteSumGrad_def, innerSL_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, sum_inner, smul_eq_mul]
    simp only [innerSL_apply_apply]

/-- Uniform index sampling on `Fin n` (`n ≥ 1`) turns a mean-square `L`-smooth finite-sum family
into a `IsStochasticGradientOracle`. -/
theorem isStochasticGradientOracle_finiteSum [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {n : ℕ} (hn : 1 ≤ n) {f : Fin n → E → ℝ} {gradf : Fin n → E → E} {L : ℝ} (hL : 0 < L)
    (hf : ∀ i : Fin n, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (gradf i x)) x)
    (hgrad_cont : ∀ i : Fin n, Continuous (gradf i))
    (hmss : ∀ x y : E,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradf i x - gradf i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    IsStochasticGradientOracle (finiteSumObj f) (finiteSumGrad gradf)
      (fun x (i : Fin n) ↦ gradf i x) (uniformFinMeasure n hn) L := by
  refine ⟨hL, hasFDerivAt_finiteSumObj hf, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsplit : (Function.uncurry fun x (i : Fin n) ↦ gradf i x) =
        ∑ i ∈ Finset.univ,
          fun p : E × Fin n ↦
            (Set.univ ×ˢ ({i} : Set (Fin n))).indicator (fun q ↦ gradf i q.1) p := by
      ext ⟨x, i⟩
      simp only [Function.uncurry_apply_pair, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsplit]
    refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    exact (((hgrad_cont i).comp continuous_fst).stronglyMeasurable).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton i))
  · have hsum_meas : (fun i : Fin n ↦ gradf i x) =
        ∑ i ∈ Finset.univ, fun j : Fin n ↦ ({i} : Set (Fin n)).indicator (fun _ ↦ gradf i x) j := by
      ext j
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsm : StronglyMeasurable (fun i : Fin n ↦ gradf i x) := by
      rw [hsum_meas]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        stronglyMeasurable_const.indicator (measurableSet_singleton i)
    refine MemLp.of_bound hsm.aestronglyMeasurable (∑ i : Fin n, ‖gradf i x‖)
      (ae_of_all _ fun i ↦ ?_)
    exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖gradf j x‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
  · rw [uniformFinMeasure_def, PMF.integral_eq_sum, finiteSumGrad_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [integral_uniformFinMeasure]
    exact hmss x y

end FiniteSumCalculus

section PathIdentity

variable {E : Type*} [AddCommGroup E]

/-- **Discrete path telescoping identity (Section 1)**: for `s ≤ t`,
`gradF (x t) = gradF (x s) + ∑ k ∈ Finset.Ioc s t, (gradF (x k) - gradF (x (k - 1)))`. -/
theorem grad_eq_grad_refresh_add_sum_Ioc (gradF : E → E) (x : ℕ → E) {s t : ℕ} (hst : s ≤ t) :
    gradF (x t) = gradF (x s) + ∑ k ∈ Finset.Ioc s t, (gradF (x k) - gradF (x (k - 1))) := by
  induction t, hst using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ← add_assoc, ← ih]
    simp

end PathIdentity

/-! ### Clipped normalized step and recursive SPIDER-SFO trajectory -/

section SpiderStepDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Clipped normalized SPIDER-SFO step size `α_t = δ / (L * max ‖v‖ (2 * δ))` (`eq:update`). -/
def spiderStepsize (L δ : ℝ) (v : E) : ℝ :=
  δ / (L * max ‖v‖ (2 * δ))

/-- Definitional expansion of `spiderStepsize`. -/
theorem spiderStepsize_def (L δ : ℝ) (v : E) :
    spiderStepsize L δ v = δ / (L * max ‖v‖ (2 * δ)) :=
  rfl

/-- SPIDER-SFO iterate update `x_{t+1} = x - spiderStepsize L δ v • v` (`eq:update`). -/
def spiderNextIterate [Module ℝ E] (L δ : ℝ) (x v : E) : E :=
  x - spiderStepsize L δ v • v

/-- Definitional expansion of `spiderNextIterate`. -/
theorem spiderNextIterate_def [Module ℝ E] (L δ : ℝ) (x v : E) :
    spiderNextIterate L δ x v = x - spiderStepsize L δ v • v :=
  rfl

/-- Positivity of the clipped normalized step size (`eq:step-properties`, first inequality). -/
theorem spiderStepsize_pos {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (v : E) :
    0 < spiderStepsize L δ v := by
  rw [spiderStepsize_def]
  have hmax : 0 < max ‖v‖ (2 * δ) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  exact div_pos hδ (mul_pos hL hmax)

/-- Upper bound `spiderStepsize L δ v ≤ 1 / (2 * L)` (`eq:step-properties`, first inequality). -/
theorem spiderStepsize_le_inv_two_mul {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (v : E) :
    spiderStepsize L δ v ≤ 1 / (2 * L) := by
  rw [spiderStepsize_def]
  have hmax_ge : 2 * δ ≤ max ‖v‖ (2 * δ) := le_max_right _ _
  have hden_ge : δ * (2 * L) ≤ 1 * (L * max ‖v‖ (2 * δ)) := by
    calc δ * (2 * L) = L * (2 * δ) := by ring
      _ ≤ L * max ‖v‖ (2 * δ) := mul_le_mul_of_nonneg_left hmax_ge hL.le
      _ = 1 * (L * max ‖v‖ (2 * δ)) := by ring
  exact (div_le_div_iff₀ (mul_pos hL (lt_of_lt_of_le (by positivity) hmax_ge))
    (by positivity)).mpr hden_ge

end SpiderStepDefs

section SpiderStepProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise movement bound `‖spiderNextIterate L δ x v - x‖ ≤ δ / L` (`eq:step-properties`). -/
theorem norm_spiderNextIterate_sub_le {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (x v : E) :
    ‖spiderNextIterate L δ x v - x‖ ≤ δ / L := by
  rw [spiderNextIterate_def, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (spiderStepsize_pos hL hδ v).le, spiderStepsize_def]
  have hmax_pos : 0 < max ‖v‖ (2 * δ) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hden_pos : 0 < L * max ‖v‖ (2 * δ) := mul_pos hL hmax_pos
  have hv_le : ‖v‖ ≤ max ‖v‖ (2 * δ) := le_max_left _ _
  calc δ / (L * max ‖v‖ (2 * δ)) * ‖v‖
      = (δ * ‖v‖) / (L * max ‖v‖ (2 * δ)) := div_mul_eq_mul_div _ _ _
    _ ≤ (δ * max ‖v‖ (2 * δ)) / (L * max ‖v‖ (2 * δ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le hδ.le) hden_pos.le
    _ = δ / L := mul_div_mul_right δ L hmax_pos.ne'

end SpiderStepProperties

section SpiderTrajectory

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint recursive state `(x_t, v_t)` of SPIDER-SFO (`eq:estimator`, `eq:update`). When
`exactRefresh = false`, periodic refreshes at `t % q = 0` use the `B`-sample average of `g`
with samples `ζ t`; when `exactRefresh = true`, refreshes evaluate `gradF` exactly. -/
def spiderState {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) :
    ℕ → Ω → E × E
  | 0, ω =>
    let v₀ := if exactRefresh then gradF x₀ else (B : ℝ)⁻¹ • ∑ i : Fin B, g x₀ (ζ 0 i ω)
    (x₀, v₀)
  | t + 1, ω =>
    let prev := spiderState exactRefresh gradF g L δ q B b x₀ ζ ξ t ω
    let xNext := spiderNextIterate L δ prev.1 prev.2
    let vNext :=
      if (t + 1) % q = 0 then
        if exactRefresh then gradF xNext
        else (B : ℝ)⁻¹ • ∑ i : Fin B, g xNext (ζ (t + 1) i ω)
      else
        prev.2 + (b : ℝ)⁻¹ • ∑ i : Fin b, (g xNext (ξ (t + 1) i ω) - g prev.1 (ξ (t + 1) i ω))
    (xNext, vNext)

/-- SPIDER-SFO iterate sequence `x_t` (`eq:update`). -/
def spiderIterate {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) (ω : Ω) : E :=
  (spiderState exactRefresh gradF g L δ q B b x₀ ζ ξ t ω).1

/-- SPIDER-SFO gradient estimator sequence `v_t` (`eq:estimator`). -/
def spiderEstimator {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) (ω : Ω) : E :=
  (spiderState exactRefresh gradF g L δ q B b x₀ ζ ξ t ω).2

/-- SPIDER-SFO gradient estimation error `e_t = v_t - gradF (x_t)` (Section 3). -/
def spiderError {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) (ω : Ω) : E :=
  spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω -
    gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)

/-- Definitional expansion of `spiderError`. -/
theorem spiderError_def {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) (ω : Ω) :
    spiderError exactRefresh gradF g L δ q B b x₀ ζ ξ t ω =
      spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω -
        gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) :=
  rfl

/-- Initial SPIDER-SFO iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem spiderIterate_zero {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) (ω : Ω) :
    spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ 0 ω = x₀ :=
  rfl

/-- SPIDER-SFO iterate recurrence `x_{t+1} = spiderNextIterate L δ x_t v_t`. -/
@[simp, grind =]
theorem spiderIterate_succ {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    (t : ℕ) (ω : Ω) :
    spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω =
      spiderNextIterate L δ
        (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)
        (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) :=
  rfl

/-- Online initial SPIDER-SFO gradient estimator `v_0` (`t = 0`). -/
theorem spiderEstimator_zero_online {Ω : Type*} (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) (ω : Ω) :
    spiderEstimator false gradF g L δ q B b x₀ ζ ξ 0 ω =
      (B : ℝ)⁻¹ • ∑ i : Fin B, g x₀ (ζ 0 i ω) :=
  rfl

/-- Exact-refresh initial SPIDER-SFO gradient estimator `v_0 = gradF x₀` (`t = 0`). -/
theorem spiderEstimator_zero_exact {Ω : Type*} (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) (ω : Ω) :
    spiderEstimator true gradF g L δ q B b x₀ ζ ξ 0 ω = gradF x₀ :=
  rfl

/-- SPIDER-SFO estimator at any refresh step `t % q = 0` (`eq:estimator`, first branch). -/
theorem spiderEstimator_of_dvd {Ω : Type*} (exactRefresh : Bool) (gradF : E → E) (g : E → Ξ → E)
    (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ)
    {t : ℕ} (ht : t % q = 0) (ω : Ω) :
    spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω =
      if exactRefresh then gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω)
      else (B : ℝ)⁻¹ • ∑ i : Fin B,
        g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) (ζ t i ω) := by
  cases t with
  | zero =>
    cases exactRefresh <;> rfl
  | succ m =>
    simp [spiderEstimator, spiderIterate, spiderState, ht]

/-- SPIDER-SFO estimator at any non-refresh step `(t + 1) % q ≠ 0` (`eq:estimator`, second
branch). -/
theorem spiderEstimator_succ_of_not_dvd {Ω : Type*} (exactRefresh : Bool) (gradF : E → E)
    (g : E → Ξ → E) (L δ : ℝ) (q B b : ℕ) (x₀ : E) (ζ : ℕ → Fin B → Ω → Ξ)
    (ξ : ℕ → Fin b → Ω → Ξ) {t : ℕ} (ht : (t + 1) % q ≠ 0) (ω : Ω) :
    spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω =
      spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t ω +
        (b : ℝ)⁻¹ • ∑ i : Fin b,
          (g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω) (ξ (t + 1) i ω) -
            g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω) (ξ (t + 1) i ω)) := by
  simp [spiderEstimator, spiderIterate, spiderState, ht]

/-- One-step iterate displacement bound `‖x_{t+1} ω - x_t ω‖ ≤ δ / L` (`eq:step-properties`). -/
theorem norm_spiderIterate_succ_sub_le {Ω : Type*} (exactRefresh : Bool) (gradF : E → E)
    (g : E → Ξ → E) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (q B b : ℕ) (x₀ : E)
    (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) (t : ℕ) (ω : Ω) :
    ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (t + 1) ω -
      spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω‖ ≤ δ / L :=
  norm_spiderNextIterate_sub_le hL hδ _ _

/-- Cumulative distance bound `‖x_t ω - x₀‖ ≤ t * (δ / L)` from the initial point `x₀`. -/
theorem norm_spiderIterate_sub_zero_le {Ω : Type*} (exactRefresh : Bool) (gradF : E → E)
    (g : E → Ξ → E) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (q B b : ℕ) (x₀ : E)
    (ζ : ℕ → Fin B → Ω → Ξ) (ξ : ℕ → Fin b → Ω → Ξ) (t : ℕ) (ω : Ω) :
    ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t ω - x₀‖ ≤ (t : ℝ) * (δ / L) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have htri :
        ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω - x₀‖ ≤
          ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω -
            spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ m ω‖ +
          ‖spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ m ω - x₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hstep := norm_spiderIterate_succ_sub_le exactRefresh gradF g hL hδ q B b x₀ ζ ξ m ω
    push_cast
    linarith

private lemma continuous_spiderNextIterate {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    Continuous (fun p : E × E ↦ spiderNextIterate L δ p.1 p.2) := by
  unfold spiderNextIterate spiderStepsize
  have hden : ∀ p : E × E, L * max ‖p.2‖ (2 * δ) ≠ 0 := fun p ↦
    mul_ne_zero hL.ne' (ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _)))
  exact continuous_fst.sub
    ((continuous_const.div (continuous_const.mul (continuous_norm.comp continuous_snd |>.max
      continuous_const)) hden).smul continuous_snd)

/-- Joint adaptedness: `spiderIterate ... t` is strongly `ℱ t`-measurable and
`spiderEstimator ... t` is strongly `ℱ (t + 1)`-measurable. -/
theorem stronglyMeasurable_spiderTrajectory {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {ℱ : Filtration ℕ mΩ} (exactRefresh : Bool) {gradF : E → E} (hgradF : Continuous gradF)
    {g : E → Ξ → E} (hg : StronglyMeasurable (Function.uncurry g))
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (q B b : ℕ) (x₀ : E)
    {ζ : ℕ → Fin B → Ω → Ξ} {ξ : ℕ → Fin b → Ω → Ξ}
    (hζ : ∀ t i, Measurable[ℱ (t + 1)] (ζ t i)) (hξ : ∀ t i, Measurable[ℱ (t + 1)] (ξ t i)) :
    ∀ t : ℕ,
      StronglyMeasurable[ℱ t] (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ t) ∧
      StronglyMeasurable[ℱ (t + 1)] (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ t) := by
  have hnext_cont : Continuous (fun p : E × E ↦ spiderNextIterate L δ p.1 p.2) :=
    continuous_spiderNextIterate hL hδ
  intro t
  induction t with
  | zero =>
    refine ⟨stronglyMeasurable_const, ?_⟩
    cases exactRefresh
    · have heq : spiderEstimator false gradF g L δ q B b x₀ ζ ξ 0 =
          (B : ℝ)⁻¹ • ∑ i ∈ Finset.univ, fun ω ↦ g x₀ (ζ 0 i ω) := by
        ext ω; simp [spiderEstimator_zero_online]
      rw [heq]
      refine (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_).const_smul (B : ℝ)⁻¹
      exact hg.comp_measurable (measurable_const.prodMk (hζ 0 i))
    · have heq : spiderEstimator true gradF g L δ q B b x₀ ζ ξ 0 = fun _ ↦ gradF x₀ := rfl
      rw [heq]
      exact stronglyMeasurable_const
  | succ m ih =>
    have hx_m1 : StronglyMeasurable[ℱ (m + 1)]
        (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1)) :=
      hnext_cont.comp_stronglyMeasurable ((ih.1.mono (ℱ.mono (Nat.le_succ m))).prodMk ih.2)
    refine ⟨hx_m1, ?_⟩
    by_cases hmod : (m + 1) % q = 0
    · have heq : spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) =
          fun ω ↦ if exactRefresh then
            gradF (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω)
          else (B : ℝ)⁻¹ • ∑ i : Fin B,
            g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ζ (m + 1) i ω) :=
        funext (spiderEstimator_of_dvd exactRefresh gradF g L δ q B b x₀ ζ ξ hmod)
      rw [heq]
      cases exactRefresh
      · have heq' :
            (fun ω ↦ if false = true then
              gradF (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω)
            else (B : ℝ)⁻¹ • ∑ i : Fin B,
              g (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ζ (m + 1) i ω)) =
            (B : ℝ)⁻¹ • ∑ i ∈ Finset.univ,
              fun ω ↦ g (spiderIterate false gradF g L δ q B b x₀ ζ ξ (m + 1) ω)
                (ζ (m + 1) i ω) := by
          ext ω; simp
        rw [heq']
        refine (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_).const_smul (B : ℝ)⁻¹
        exact hg.comp_measurable
          ((hx_m1.mono (ℱ.mono (Nat.le_succ (m + 1)))).measurable.prodMk (hζ (m + 1) i))
      · simp only [↓reduceIte]
        exact hgradF.comp_stronglyMeasurable (hx_m1.mono (ℱ.mono (Nat.le_succ (m + 1))))
    · have heq : spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) =
          spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ m +
            (b : ℝ)⁻¹ • ∑ i ∈ Finset.univ,
              fun ω ↦
                g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1) ω) (ξ (m + 1) i ω) -
                  g (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ m ω) (ξ (m + 1) i ω) := by
        ext ω
        simp [spiderEstimator_succ_of_not_dvd exactRefresh gradF g L δ q B b x₀ ζ ξ hmod]
      rw [heq]
      have hv_m : StronglyMeasurable[ℱ (m + 2)]
          (spiderEstimator exactRefresh gradF g L δ q B b x₀ ζ ξ m) :=
        ih.2.mono (ℱ.mono (Nat.le_succ (m + 1)))
      have hx_m : StronglyMeasurable[ℱ (m + 2)]
          (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ m) :=
        ih.1.mono (ℱ.mono (by omega))
      have hx_m1' : StronglyMeasurable[ℱ (m + 2)]
          (spiderIterate exactRefresh gradF g L δ q B b x₀ ζ ξ (m + 1)) :=
        hx_m1.mono (ℱ.mono (Nat.le_succ (m + 1)))
      refine hv_m.add ((Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_).const_smul
        (b : ℝ)⁻¹)
      exact (hg.comp_measurable (hx_m1'.measurable.prodMk (hξ (m + 1) i))).sub
        (hg.comp_measurable (hx_m.measurable.prodMk (hξ (m + 1) i)))

attribute [irreducible] spiderState

end SpiderTrajectory

end Papers.arxiv_2610_25304
