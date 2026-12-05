module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.CopulaCoupling
public import PaperLib.Probability.ConvexOrder.SupermodularComparison
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Copula Expectation Functional, Delta-Antitonicity, and Extremal Coupling Bounds

This module formalizes the copula expectation representation, bivariate finite-difference
antitonicity ($\Delta$-antitonicity), mixed partial derivative criterion, Fréchet--Hoeffding
concordance monotonicity, extremal quantile coupling bounds, independence corollaries, and
intended-domain witnesses on standard Gaussian and two-point laws.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `copulaExpectation`, `copulaExpectation_def`,
  `copulaExpectation_eq_integral_quantile`,
  `copulaExpectation_eq_setIntegral_quantile`,
  `eq_copulaCoupling_of_jointCdf_eq`,
  `eq_copulaCoupling_sklarCopula`,
  `integral_eq_copulaExpectation_sklarCopula`,
  `integral_eq_copulaExpectation_of_hasLaw`,
  `existsUnique_copulaExpectation_of_hasLaw`: copula expectation functional,
  quantile integral representations, and Sklar coupling bridges.
* `delta1`, `delta2`,
  `IsDeltaAntitonic`, `isDeltaAntitonic_iff`,
  `isDeltaAntitonic_iff_isSupermodular2D`: bivariate finite-difference operators,
  $\Delta$-antitonicity, and equivalence with bivariate supermodularity.
* `mixedDeriv_comm_of_contDiffAt`,
  `delta1_delta2_eq_intervalIntegral`,
  `delta1_delta2_nonneg_of_mixedDeriv_nonneg`,
  `isDeltaAntitonic_of_mixedDeriv_nonneg`: mixed second-derivative symmetry,
  rectangle integral identity, and positivity criteria for $C^2$ functions.
* `isDeltaAntitonic_neg_abs_sub_rpow`,
  `isDeltaAntitonic_mul_cdf`,
  `isDeltaAntitonic_copula_cdf`,
  `isDeltaAntitonic_cdf_mul`,
  `not_isDeltaAntitonic_gt_indicator`,
  `not_isDeltaAntitonic_ne_indicator`: $\Delta$-antitonic cost functions and
  negative indicator witnesses.
* `copulaExpectation_mono`,
  `copulaExpectation_mono_of_bounded`,
  `copulaExpectation_frechetLower_le`,
  `copulaExpectation_le_frechetUpper`,
  `copulaExpectation_anti_of_neg`: concordance monotonicity and
  Fréchet--Hoeffding extremal bounds for `copulaExpectation`.
* `integral_quantile_one_sub_le_and_le_integral_quantile`,
  `integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded`,
  `integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp`,
  `integral_quantile_le_and_le_quantile_one_sub_of_neg`,
  `integral_quantile_one_sub_le_and_le_quantile_of_hasLaw`,
  `integral_quantile_one_sub_le_and_le_quantile_prod`,
  `integral_quantile_one_sub_le_and_le_quantile_indepFun`,
  `integral_quantile_le_and_le_quantile_one_sub_indepFun_neg`: extremal quantile
  rearrangement inequalities for couplings, random variables, and independent product laws.
* `witness_gaussianReal_sklar_and_theorem2`,
  `witness_twoPointMeasure_copulaExpectation`: joint non-vacuity and strict
  separation witnesses on `gaussianReal 0 1` and `twoPointMeasure 0 1`.

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section `\label{Wasserstein distance formulas}` intro (L1110--1521):
  * Identity `\eqref{id-exp-cop}` (L1115--1144): `copulaExpectation`,
    `copulaExpectation_eq_integral_quantile`, `copulaExpectation_eq_setIntegral_quantile`,
    `eq_copulaCoupling_sklarCopula`, `integral_eq_copulaExpectation_of_hasLaw`.
  * Definition `\label{antitonic-def}` (L1145--1158): `delta1`, `delta2`, `IsDeltaAntitonic`,
    `isDeltaAntitonic_iff`, `isDeltaAntitonic_iff_isSupermodular2D`.
  * Remark `\label{rem-antitonic}` (L1181--1209): `delta1_delta2_eq_intervalIntegral`,
    `delta1_delta2_nonneg_of_mixedDeriv_nonneg`, `isDeltaAntitonic_of_mixedDeriv_nonneg`.
  * Proposition `\label{antitonic-function}` (L1230--1278): `isDeltaAntitonic_neg_abs_sub_rpow`.
  * Remark `\label{rem-imp}` (L1280--1291): `isDeltaAntitonic_mul_cdf`,
    `isDeltaAntitonic_copula_cdf`, `isDeltaAntitonic_cdf_mul`,
    `not_isDeltaAntitonic_gt_indicator`, `not_isDeltaAntitonic_ne_indicator`.
  * Proposition `\label{antitonic}` (L1308--1336): `copulaExpectation_mono`,
    `copulaExpectation_mono_of_bounded`, `copulaExpectation_frechetLower_le`,
    `copulaExpectation_le_frechetUpper`, `copulaExpectation_anti_of_neg`.
  * Theorem `\label{main-result}` (L1345--1466):
    `integral_quantile_one_sub_le_and_le_integral_quantile`,
    `integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded`,
    `integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp`,
    `integral_quantile_one_sub_le_and_le_quantile_of_hasLaw`.
  * Corollary 1 (L1469--1506): `integral_quantile_one_sub_le_and_le_quantile_prod`,
    `integral_quantile_one_sub_le_and_le_quantile_prod_bounded`,
    `integral_quantile_one_sub_le_and_le_quantile_prod_memLp`,
    `integral_quantile_one_sub_le_and_le_quantile_indepFun`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_06346

/-! ### 1. Copula Expectation Functional and Sklar Bridges -/

section CopulaExpectation

/-- The **copula expectation functional** `copulaExpectation μ ν f C`, integrating a bivariate
payoff `f` against the copula-induced coupling `copulaCoupling C μ ν`. -/
def copulaExpectation (μ ν : Measure ℝ) (f : ℝ → ℝ → ℝ) (C : Copula) : ℝ :=
  ∫ p, f p.1 p.2 ∂(copulaCoupling C μ ν)

/-- Definitional unfolding of `ProbabilityTheory.copulaExpectation`. -/
theorem copulaExpectation_def (μ ν : Measure ℝ) (f : ℝ → ℝ → ℝ) (C : Copula) :
    copulaExpectation μ ν f C = ∫ p, f p.1 p.2 ∂(copulaCoupling C μ ν) := (rfl)

/-- Evaluation of `copulaExpectation` at the lower Fréchet--Hoeffding copula. -/
@[simp]
theorem copulaExpectation_frechetLower (μ ν : Measure ℝ) (f : ℝ → ℝ → ℝ) :
    copulaExpectation μ ν f Copula.frechetLower = ∫ p, f p.1 p.2 ∂(μ.antitheticCoupling ν) := by
  rw [copulaExpectation_def, copulaCoupling_frechetLower]

/-- Evaluation of `copulaExpectation` at the upper Fréchet--Hoeffding copula. -/
@[simp]
theorem copulaExpectation_frechetUpper (μ ν : Measure ℝ) (f : ℝ → ℝ → ℝ) :
    copulaExpectation μ ν f Copula.frechetUpper = ∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν) := by
  rw [copulaExpectation_def, copulaCoupling_frechetUpper]

/-- Evaluation of `copulaExpectation` at the independence copula for probability measures. -/
@[simp]
theorem copulaExpectation_indep (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : ℝ → ℝ → ℝ) :
    copulaExpectation μ ν f Copula.indep = ∫ p, f p.1 p.2 ∂(μ.prod ν) := by
  rw [copulaExpectation_def, copulaCoupling_indep]

private lemma ae_mem_Ioo_prod_Ioo_copulaMeasure (C : Copula) :
    ∀ᵐ p : ℝ × ℝ ∂C.measure, p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ u ∂C.measure.fst, u ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ p : ℝ × ℝ ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ v ∂C.measure.snd, v ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  exact h1.and h2

/-- Quantile representation of `copulaExpectation` as an integral over `C.measure`. -/
theorem copulaExpectation_eq_integral_quantile (C : Copula) (μ ν : Measure ℝ)
    {f : ℝ → ℝ → ℝ} (hf : AEStronglyMeasurable (Function.uncurry f) (copulaCoupling C μ ν)) :
    copulaExpectation μ ν f C = ∫ p, f (μ.quantile p.1) (ν.quantile p.2) ∂C.measure := by
  rw [copulaExpectation_def]
  exact integral_copulaCoupling C μ ν hf

/-- Quantile representation of `copulaExpectation` restricted to `(0, 1)²`. -/
theorem copulaExpectation_eq_setIntegral_quantile (C : Copula) (μ ν : Measure ℝ)
    {f : ℝ → ℝ → ℝ} (hf : AEStronglyMeasurable (Function.uncurry f) (copulaCoupling C μ ν)) :
    copulaExpectation μ ν f C =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        f (μ.quantile p.1) (ν.quantile p.2) ∂C.measure := by
  rw [copulaExpectation_eq_integral_quantile C μ ν hf]
  have hnull : C.measure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Ioo_prod_Ioo_copulaMeasure C)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]

/-- A probability measure on `ℝ × ℝ` whose joint CDF factors through a copula `C` and the
marginal CDFs of `μ` and `ν` equals `copulaCoupling C μ ν`. -/
theorem eq_copulaCoupling_of_jointCdf_eq {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    {μ ν : Measure ℝ} {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf π x y = C (cdfUnit μ x) (cdfUnit ν y)) :
    π = copulaCoupling C μ ν := by
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  rw [hC x y, jointCdf_copulaCoupling]

/-- **Atomless Sklar coupling bridge**: every probability measure `π` on `ℝ × ℝ` with atomless
marginals coincides with `copulaCoupling (sklarCopula π) π.fst π.snd`. -/
theorem eq_copulaCoupling_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    π = copulaCoupling (sklarCopula π) π.fst π.snd :=
  eq_copulaCoupling_of_jointCdf_eq (jointCdf_eq_sklarCopula π)

/-- **Sklar expectation identity for atomless bivariate laws**: for any probability measure `π`
with atomless marginals, `∫ p, f p.1 p.2 ∂π = copulaExpectation π.fst π.snd f (sklarCopula π)`.
-/
theorem integral_eq_copulaExpectation_sklarCopula (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (f : ℝ → ℝ → ℝ) :
    (∫ p, f p.1 p.2 ∂π) = copulaExpectation π.fst π.snd f (sklarCopula π) := by
  conv_lhs => rw [eq_copulaCoupling_sklarCopula π]
  rfl

private lemma isCoupling_map_prodMk_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) μ ν where
  fst_eq := by
    rw [Measure.fst,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hX.map_eq
  snd_eq := by
    rw [Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hY.map_eq

/-- **Copula expectation identity for random variables**: if `(X, Y)` has marginals `μ, ν` under
a probability measure `P` and joint CDF `C (cdfUnit μ x) (cdfUnit ν y)`, then
`∫ ω, f (X ω) (Y ω) ∂P = copulaExpectation μ ν f C`. -/
theorem integral_eq_copulaExpectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {C : Copula}
    (hC : ∀ x y : ℝ,
      jointCdf (P.map fun ω ↦ (X ω, Y ω)) x y = C (cdfUnit μ x) (cdfUnit ν y))
    {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (copulaCoupling C μ ν)) :
    (∫ ω, f (X ω) (Y ω) ∂P) = copulaExpectation μ ν f C := by
  have hXY := hX.aemeasurable.prodMk hY.aemeasurable
  have instProbMap : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have heq : P.map (fun ω ↦ (X ω, Y ω)) = copulaCoupling C μ ν :=
    eq_copulaCoupling_of_jointCdf_eq hC
  have hf' : AEStronglyMeasurable (Function.uncurry f) (P.map fun ω ↦ (X ω, Y ω)) := by
    rwa [heq]
  have hint := integral_map hXY hf'
  rw [heq] at hint
  exact hint.symm

/-- **Unique Sklar representation of expectation for atomless random variables**: if `X, Y` have
atomless laws `μ, ν` under `P`, there is a unique copula `C` representing the joint CDF of `(X, Y)`
such that `∫ ω, f (X ω) (Y ω) ∂P = copulaExpectation μ ν f C`. -/
theorem existsUnique_copulaExpectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    [NullSingletonClass μ] [NullSingletonClass ν] {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (P.map fun ω ↦ (X ω, Y ω))) :
    ∃! C : Copula,
      (∀ x y : ℝ,
        jointCdf (P.map fun ω ↦ (X ω, Y ω)) x y = C (cdfUnit μ x) (cdfUnit ν y)) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) = copulaExpectation μ ν f C := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have instProbν : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  have hcoup := isCoupling_map_prodMk_of_hasLaw hX hY
  have instProbMap : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) := hcoup.isProbabilityMeasure
  have instNullFst : NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).fst := by
    rw [hcoup.fst_eq]; infer_instance
  have instNullSnd : NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).snd := by
    rw [hcoup.snd_eq]; infer_instance
  let C : Copula := sklarCopula (P.map fun ω ↦ (X ω, Y ω))
  have hC : ∀ x y : ℝ,
      jointCdf (P.map fun ω ↦ (X ω, Y ω)) x y = C (cdfUnit μ x) (cdfUnit ν y) := fun x y ↦ by
    simpa only [hcoup.fst_eq, hcoup.snd_eq] using
      jointCdf_eq_sklarCopula (P.map fun ω ↦ (X ω, Y ω)) x y
  have heq : P.map (fun ω ↦ (X ω, Y ω)) = copulaCoupling C μ ν :=
    eq_copulaCoupling_of_jointCdf_eq hC
  refine ⟨C, ⟨hC, integral_eq_copulaExpectation_of_hasLaw hX hY hC (heq ▸ hf)⟩,
    fun C' ⟨hC', _⟩ ↦ eq_sklarCopula_of_jointCdf_eq (P.map fun ω ↦ (X ω, Y ω)) fun x y ↦ by
      simpa only [hcoup.fst_eq, hcoup.snd_eq] using hC' x y⟩

end CopulaExpectation

/-! ### 2. Finite Differences, Delta-Antitonicity, and Mixed Partial Criterion -/

section DeltaAntitonic

/-- First-coordinate finite difference operator `Δ¹_{a, b} f(x, y) = f(b, y) - f(a, y)`. -/
def delta1 (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun _ y ↦ f b y - f a y

/-- Definitional unfolding of `ProbabilityTheory.delta1`. -/
theorem delta1_def (a b : ℝ) (f : ℝ → ℝ → ℝ) :
    delta1 a b f = fun _ y ↦ f b y - f a y := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.delta1`. -/
@[simp, grind =]
theorem delta1_apply (a b : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    delta1 a b f x y = f b y - f a y := (rfl)

/-- Second-coordinate finite difference operator `Δ²_{a, b} f(x, y) = f(x, b) - f(x, a)`. -/
def delta2 (a b : ℝ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x _ ↦ f x b - f x a

/-- Definitional unfolding of `ProbabilityTheory.delta2`. -/
theorem delta2_def (a b : ℝ) (f : ℝ → ℝ → ℝ) :
    delta2 a b f = fun x _ ↦ f x b - f x a := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.delta2`. -/
@[simp, grind =]
theorem delta2_apply (a b : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    delta2 a b f x y = f x b - f x a := (rfl)

/-- Pointwise evaluation of `(delta1 a₁ b₁ ∘ delta2 a₂ b₂) f`. -/
theorem delta1_comp_delta2_apply (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x y = (f b₁ b₂ - f b₁ a₂) - (f a₁ b₂ - f a₁ a₂) := (rfl)

/-- Commutativity of the bivariate finite difference operators `delta1` and `delta2`. -/
theorem delta1_comp_delta2_comm (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ → ℝ → ℝ) :
    delta1 a₁ b₁ (delta2 a₂ b₂ f) = delta2 a₂ b₂ (delta1 a₁ b₁ f) := by
  ext x y
  simp only [delta1_apply, delta2_apply]
  ring

/-- A bivariate function `f : ℝ → ℝ → ℝ` is **Δ-antitonic** (`IsDeltaAntitonic f`) if for every
non-degenerate rectangle `[a₁, b₁] × [a₂, b₂]` with `a₁ < b₁` and `a₂ < b₂`,
`0 ≤ (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x y` for all `(x, y)`. -/
def IsDeltaAntitonic (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a₁ b₁ a₂ b₂ : ℝ⦄, a₁ < b₁ → a₂ < b₂ → ∀ x y : ℝ, 0 ≤ (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x y

/-- Definitional unfolding of `ProbabilityTheory.IsDeltaAntitonic`. -/
theorem isDeltaAntitonic_def (f : ℝ → ℝ → ℝ) :
    IsDeltaAntitonic f =
      (∀ ⦃a₁ b₁ a₂ b₂ : ℝ⦄, a₁ < b₁ → a₂ < b₂ →
        ∀ x y : ℝ, 0 ≤ (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x y) := (rfl)

/-- Characterization of `ProbabilityTheory.IsDeltaAntitonic` by rectangle differences. -/
@[simp, grind =]
theorem isDeltaAntitonic_iff {f : ℝ → ℝ → ℝ} :
    IsDeltaAntitonic f ↔
      ∀ ⦃a₁ b₁ a₂ b₂ : ℝ⦄, a₁ < b₁ → a₂ < b₂ → 0 ≤ (f b₁ b₂ - f b₁ a₂) - (f a₁ b₂ - f a₁ a₂) :=
  ⟨fun h _ _ _ _ ha₁ ha₂ ↦ h ha₁ ha₂ 0 0, fun h _ _ _ _ ha₁ ha₂ _ _ ↦ h ha₁ ha₂⟩

/-- Equivalence between bivariate `Δ`-antitonicity and `IsSupermodular2D`. -/
theorem isDeltaAntitonic_iff_isSupermodular2D {f : ℝ → ℝ → ℝ} :
    IsDeltaAntitonic f ↔ IsSupermodular2D f := by
  rw [isDeltaAntitonic_iff, isSupermodular2D_iff]
  refine ⟨fun h x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun h a₁ b₁ a₂ b₂ ha₁ ha₂ ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hxt
    · linarith
    · rcases eq_or_lt_of_le hy with rfl | hyt
      · linarith
      · linarith [h hxt hyt]
  · linarith [h ha₁.le ha₂.le]

private lemma hasDerivAt_snd_of_contDiffAt {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    HasDerivAt (fun v ↦ f x v) (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y :=
  ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y)))

private lemma hasDerivAt_fst_of_contDiffAt {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    HasDerivAt (fun u ↦ f u y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x := by
  have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y))

private lemma hasDerivAt_mixed_of_contDiffAt {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ f u v) y)
      (fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1)) (x, y) (1, 0)) x := by
  let g : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1)
  have hg_cd : ContDiffAt ℝ 1 g (x, y) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hg_deriv : HasDerivAt (fun u ↦ g (u, y)) (fderiv ℝ g (x, y) (1, 0)) x := by
    have hd : HasFDerivAt g (fderiv ℝ g (x, y)) (x, y) :=
      (hg_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact hd.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y))
  have hev : (fun u ↦ deriv (fun v ↦ f u v) y) =ᶠ[𝓝 x] fun u ↦ g (u, y) := by
    have hcu : ContinuousAt (fun u : ℝ ↦ (u, y)) x :=
      (continuous_id.prodMk (continuous_const (y := y))).continuousAt
    exact (hcu.tendsto.eventually (hf.eventually (by norm_num))).mono fun u hu ↦
      (hasDerivAt_snd_of_contDiffAt hu).deriv
  exact hg_deriv.congr_of_eventuallyEq hev

private lemma continuousOn_sndDeriv_of_contDiffAt {f : ℝ → ℝ → ℝ} {x a₂ b₂ : ℝ}
    (hf : ∀ y ∈ Set.Icc a₂ b₂, ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    ContinuousOn (fun y ↦ deriv (fun v ↦ f x v) y) (Set.Icc a₂ b₂) := by
  intro y hy
  let g : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1)
  have hg_cd : ContDiffAt ℝ 1 g (x, y) :=
    ((hf y hy).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hg_cont : ContinuousAt (fun v ↦ g (x, v)) y :=
    hg_cd.continuousAt.comp ((continuous_const (y := x)).prodMk continuous_id).continuousAt
  have hev : (fun v ↦ deriv (fun t ↦ f x t) v) =ᶠ[𝓝 y] fun v ↦ g (x, v) := by
    have hcv : ContinuousAt (fun v : ℝ ↦ (x, v)) y :=
      ((continuous_const (y := x)).prodMk continuous_id).continuousAt
    exact (hcv.tendsto.eventually ((hf y hy).eventually (by norm_num))).mono fun v hv ↦
      (hasDerivAt_snd_of_contDiffAt hv).deriv
  exact (hg_cont.congr hev.symm).continuousWithinAt

private lemma continuousOn_mixedDeriv_of_contDiffAt {f : ℝ → ℝ → ℝ} {a₁ b₁ y : ℝ}
    (hf : ∀ x ∈ Set.Icc a₁ b₁, ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    ContinuousOn (fun x ↦ deriv (fun u ↦ deriv (fun v ↦ f u v) y) x) (Set.Icc a₁ b₁) := by
  intro x hx
  let g : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1)
  let h : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ g q (1, 0)
  have hg_cd : ContDiffAt ℝ 1 g (x, y) :=
    ((hf x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hh_cd : ContDiffAt ℝ 0 h (x, y) :=
    (hg_cd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hh_cont : ContinuousAt (fun u ↦ h (u, y)) x :=
    ContinuousAt.comp (g := h) (f := fun u : ℝ ↦ (u, y)) hh_cd.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have hev : (fun u ↦ deriv (fun s ↦ deriv (fun v ↦ f s v) y) u) =ᶠ[𝓝 x] fun u ↦ h (u, y) := by
    have hcu : ContinuousAt (fun u : ℝ ↦ (u, y)) x :=
      (continuous_id.prodMk (continuous_const (y := y))).continuousAt
    exact (hcu.tendsto.eventually ((hf x hx).eventually (by norm_num))).mono fun u hu ↦
      (hasDerivAt_mixed_of_contDiffAt hu).deriv
  exact (hh_cont.congr hev.symm).continuousWithinAt

/-- Symmetry of mixed second partial derivatives for `C^2` functions on `ℝ × ℝ`. -/
theorem mixedDeriv_comm_of_contDiffAt {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y)) :
    deriv (fun u ↦ deriv (fun v ↦ f u v) y) x = deriv (fun v ↦ deriv (fun u ↦ f u v) x) y := by
  let F := Function.uncurry f
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ F
  have hf'_diff : DifferentiableAt ℝ f' (x, y) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfd1 : HasFDerivAt (fun q ↦ f' q (0, 1))
      ((f' (x, y)).comp 0 + (fderiv ℝ f' (x, y)).flip (0, 1)) (x, y) :=
    hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (x, y))
  have h1 : fderiv ℝ (fun q ↦ f' q (0, 1)) (x, y) (1, 0) =
      fderiv ℝ f' (x, y) (1, 0) (0, 1) := by
    simp [hfd1.fderiv]
  have h2_ev : (fun v ↦ deriv (fun u ↦ f u v) x) =ᶠ[𝓝 y] fun v ↦ f' (x, v) (1, 0) := by
    have hcv : ContinuousAt (fun v : ℝ ↦ (x, v)) y :=
      ((continuous_const (y := x)).prodMk continuous_id).continuousAt
    exact (hcv.tendsto.eventually (hf.eventually (by norm_num))).mono fun v hv ↦
      (hasDerivAt_fst_of_contDiffAt hv).deriv
  have hfd2 : HasFDerivAt (fun q ↦ f' q (1, 0))
      ((f' (x, y)).comp 0 + (fderiv ℝ f' (x, y)).flip (1, 0)) (x, y) :=
    hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (x, y))
  have h2_deriv : HasDerivAt (fun v ↦ f' (x, v) (1, 0)) (fderiv ℝ f' (x, y) (0, 1) (1, 0)) y := by
    have h2 := hfd2.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y))
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add] at h2
    exact h2
  have hsymm : fderiv ℝ f' (x, y) (1, 0) (0, 1) = fderiv ℝ f' (x, y) (0, 1) (1, 0) :=
    (hf.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  rw [(hasDerivAt_mixed_of_contDiffAt hf).deriv, h1, hsymm,
    ← (h2_deriv.congr_of_eventuallyEq h2_ev).deriv]

/-- **Mixed-derivative rectangle integral identity**: for `a₁ ≤ b₁`, `a₂ ≤ b₂`, and `f` locally
`C²` on `[a₁, b₁] × [a₂, b₂]`, the iterated finite difference `(delta1 a₁ b₁ ∘ delta2 a₂ b₂) f`
equals the iterated rectangle integral of `∂²f / (∂x ∂y)`. -/
theorem delta1_delta2_eq_intervalIntegral {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hf : ∀ p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ContDiffAt ℝ 2 (Function.uncurry f) p)
    (x₀ y₀ : ℝ) :
    (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x₀ y₀ =
      ∫ y in a₂..b₂, ∫ x in a₁..b₁, deriv (fun u ↦ deriv (fun v ↦ f u v) y) x := by
  have hinner (y : ℝ) (hy : y ∈ Set.Icc a₂ b₂) :
      (∫ x in a₁..b₁, deriv (fun u ↦ deriv (fun v ↦ f u v) y) x) =
        deriv (fun v ↦ f b₁ v) y - deriv (fun v ↦ f a₁ v) y := by
    have hdiff : ∀ x ∈ Set.uIcc a₁ b₁, DifferentiableAt ℝ (fun u ↦ deriv (fun v ↦ f u v) y) x := by
      intro x hx
      rw [Set.uIcc_of_le ha₁] at hx
      exact (hasDerivAt_mixed_of_contDiffAt (hf (x, y) ⟨hx, hy⟩)).differentiableAt
    have hint : IntervalIntegrable (fun x ↦ deriv (fun u ↦ deriv (fun v ↦ f u v) y) x)
        volume a₁ b₁ :=
      (continuousOn_mixedDeriv_of_contDiffAt
        fun x hx ↦ hf (x, y) ⟨hx, hy⟩).intervalIntegrable_of_Icc ha₁
    exact intervalIntegral.integral_deriv_eq_sub hdiff hint
  have hcongr : ∫ y in a₂..b₂, (∫ x in a₁..b₁, deriv (fun u ↦ deriv (fun v ↦ f u v) y) x) =
      ∫ y in a₂..b₂, (deriv (fun v ↦ f b₁ v) y - deriv (fun v ↦ f a₁ v) y) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le ha₂] at hy
      exact hinner y hy
  have hint_b : IntervalIntegrable (fun y ↦ deriv (fun v ↦ f b₁ v) y) volume a₂ b₂ :=
    (continuousOn_sndDeriv_of_contDiffAt
      (fun y hy ↦ hf (b₁, y) ⟨⟨ha₁, le_rfl⟩, hy⟩)).intervalIntegrable_of_Icc ha₂
  have hint_a : IntervalIntegrable (fun y ↦ deriv (fun v ↦ f a₁ v) y) volume a₂ b₂ :=
    (continuousOn_sndDeriv_of_contDiffAt
      (fun y hy ↦ hf (a₁, y) ⟨⟨le_rfl, ha₁⟩, hy⟩)).intervalIntegrable_of_Icc ha₂
  have hftc (x : ℝ) (hx : x ∈ Set.Icc a₁ b₁) :
      (∫ y in a₂..b₂, deriv (fun v ↦ f x v) y) = f x b₂ - f x a₂ := by
    have hdiff : ∀ y ∈ Set.uIcc a₂ b₂, DifferentiableAt ℝ (fun v ↦ f x v) y := fun y hy ↦ by
      rw [Set.uIcc_of_le ha₂] at hy
      exact (hasDerivAt_snd_of_contDiffAt (hf (x, y) ⟨hx, hy⟩)).differentiableAt
    have hint : IntervalIntegrable (fun y ↦ deriv (fun v ↦ f x v) y) volume a₂ b₂ :=
      (continuousOn_sndDeriv_of_contDiffAt
        (fun y hy ↦ hf (x, y) ⟨hx, hy⟩)).intervalIntegrable_of_Icc ha₂
    exact intervalIntegral.integral_deriv_eq_sub hdiff hint
  rw [hcongr, intervalIntegral.integral_sub hint_b hint_a,
    hftc b₁ ⟨ha₁, le_rfl⟩, hftc a₁ ⟨le_rfl, ha₁⟩, delta1_comp_delta2_apply]

/-- **Local positivity criterion**: if `a₁ < b₁`, `a₂ < b₂`, `f` is locally `C²` on
`[a₁, b₁] × [a₂, b₂]`, and the mixed partial derivative is nonnegative on `(a₁, b₁) × (a₂, b₂)`,
then `0 ≤ (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x₀ y₀`. -/
theorem delta1_delta2_nonneg_of_mixedDeriv_nonneg {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hf : ∀ p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hnonneg : ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂,
      0 ≤ deriv (fun u ↦ deriv (fun v ↦ f u v) y) x)
    (x₀ y₀ : ℝ) :
    0 ≤ (delta1 a₁ b₁ ∘ delta2 a₂ b₂) f x₀ y₀ := by
  rw [delta1_delta2_eq_intervalIntegral ha₁.le ha₂.le hf x₀ y₀]
  have hae_Ioo (a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ∈ Set.Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine intervalIntegral.integral_nonneg_of_ae_restrict ha₂.le ?_
  filter_upwards [hae_Ioo a₂ b₂] with y hy
  refine intervalIntegral.integral_nonneg_of_ae_restrict ha₁.le ?_
  filter_upwards [hae_Ioo a₁ b₁] with x hx
  exact hnonneg x hx y hy

/-- **Global `C²` mixed-derivative criterion**: if `f` is globally `C²` on `ℝ × ℝ` and
`0 ≤ ∂²f / (∂x ∂y)` everywhere, then `f` is `Δ`-antitonic. -/
theorem isDeltaAntitonic_of_mixedDeriv_nonneg {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hnonneg : ∀ x y : ℝ, 0 ≤ deriv (fun u ↦ deriv (fun v ↦ f u v) y) x) :
    IsDeltaAntitonic f :=
  fun _ _ _ _ ha₁ ha₂ x₀ y₀ ↦
    delta1_delta2_nonneg_of_mixedDeriv_nonneg ha₁ ha₂ (fun _ _ ↦ hf.contDiffAt)
      (fun x _ y _ ↦ hnonneg x y) x₀ y₀

end DeltaAntitonic

/-! ### 3. Examples and Counterexamples of Delta-Antitonic Functions -/

section DeltaAntitonicExamples

/-- For every `1 ≤ r`, the function `(x, y) ↦ -(|x - y| ^ r)` is `Δ`-antitonic. -/
theorem isDeltaAntitonic_neg_abs_sub_rpow {r : ℝ} (hr : 1 ≤ r) :
    IsDeltaAntitonic (fun x y : ℝ ↦ -(|x - y| ^ r)) :=
  isDeltaAntitonic_iff_isSupermodular2D.mpr (isSupermodular2D_neg_abs_sub_rpow hr)

/-- For any measure `ν` on `ℝ`, `(x, y) ↦ x * cdf ν y` is `Δ`-antitonic. -/
theorem isDeltaAntitonic_mul_cdf (ν : Measure ℝ) :
    IsDeltaAntitonic (fun x y : ℝ ↦ x * cdf ν y) :=
  isDeltaAntitonic_iff_isSupermodular2D.mpr
    (isSupermodular2D_mul_of_monotone monotone_id (monotone_cdf ν))

/-- For any bivariate copula `C` and measures `μ, ν` on `ℝ`,
`(x, y) ↦ C (cdfUnit μ x) (cdfUnit ν y)` is `Δ`-antitonic. -/
theorem isDeltaAntitonic_copula_cdf (C : Copula) (μ ν : Measure ℝ) :
    IsDeltaAntitonic (fun x y : ℝ ↦ C (cdfUnit μ x) (cdfUnit ν y)) := by
  rw [isDeltaAntitonic_iff_isSupermodular2D]
  have heq : (fun x y : ℝ ↦ C (cdfUnit μ x) (cdfUnit ν y)) =
      fun x y ↦ C.cdf (cdf μ x) (cdf ν y) := by
    ext x y
    rw [C.cdf_def, projIcc_cdf, projIcc_cdf]
  rw [heq]
  exact (isSupermodular2D_copula_cdf C).comp_monotone (monotone_cdf μ) (monotone_cdf ν)

/-- For any measures `μ, ν` on `ℝ`, `(x, y) ↦ cdf μ x * cdf ν y` is `Δ`-antitonic. -/
theorem isDeltaAntitonic_cdf_mul (μ ν : Measure ℝ) :
    IsDeltaAntitonic (fun x y : ℝ ↦ cdf μ x * cdf ν y) :=
  isDeltaAntitonic_iff_isSupermodular2D.mpr
    (isSupermodular2D_mul_of_monotone (monotone_cdf μ) (monotone_cdf ν))

/-- Negative witness: the strict-inequality indicator `(x, y) ↦ 1_{x > y}` is not `Δ`-antitonic.
-/
theorem not_isDeltaAntitonic_gt_indicator :
    ¬ IsDeltaAntitonic (fun x y : ℝ ↦ if y < x then (1 : ℝ) else 0) := fun h ↦ by
  have hrect := (isDeltaAntitonic_iff.mp h) (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1)
  norm_num at hrect

/-- Negative witness: the off-diagonal indicator `(x, y) ↦ 1_{x ≠ y}` is not `Δ`-antitonic. -/
theorem not_isDeltaAntitonic_ne_indicator :
    ¬ IsDeltaAntitonic (fun x y : ℝ ↦ if x ≠ y then (1 : ℝ) else 0) := fun h ↦ by
  have hrect := (isDeltaAntitonic_iff.mp h) (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1)
  norm_num at hrect

end DeltaAntitonicExamples

/-! ### 4. Concordance Monotonicity and Frechet--Hoeffding Copula Bounds -/

section CopulaMonotonicity

/-- **Concordance monotonicity of `copulaExpectation` (bounded form)**. -/
theorem copulaExpectation_mono_of_bounded {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f C₁ ≤ copulaExpectation μ ν f C₂ :=
  integral_copulaCoupling_mono_of_bounded hC hfc (isDeltaAntitonic_iff_isSupermodular2D.mp hf)
    hbound

/-- **Concordance monotonicity of `copulaExpectation`**. -/
theorem copulaExpectation_mono {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hf₁ : Integrable (Function.uncurry f) (copulaCoupling C₁ μ ν))
    (hf₂ : Integrable (Function.uncurry f) (copulaCoupling C₂ μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f C₁ ≤ copulaExpectation μ ν f C₂ :=
  integral_copulaCoupling_mono hC hfc (isDeltaAntitonic_iff_isSupermodular2D.mp hf) hf₁ hf₂ hslice

/-- **Fréchet--Hoeffding lower bound for `copulaExpectation` (bounded form)**. -/
theorem copulaExpectation_frechetLower_le_of_bounded (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f Copula.frechetLower ≤ copulaExpectation μ ν f C :=
  copulaExpectation_mono_of_bounded bot_le hfc hf hbound

/-- **Fréchet--Hoeffding lower bound for `copulaExpectation`**. -/
theorem copulaExpectation_frechetLower_le (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hfl : Integrable (Function.uncurry f) (copulaCoupling Copula.frechetLower μ ν))
    (hfC : Integrable (Function.uncurry f) (copulaCoupling C μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f Copula.frechetLower ≤ copulaExpectation μ ν f C :=
  copulaExpectation_mono bot_le hfc hf hfl hfC hslice

/-- **Fréchet--Hoeffding upper bound for `copulaExpectation` (bounded form)**. -/
theorem copulaExpectation_le_frechetUpper_of_bounded (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f C ≤ copulaExpectation μ ν f Copula.frechetUpper :=
  copulaExpectation_mono_of_bounded le_top hfc hf hbound

/-- **Fréchet--Hoeffding upper bound for `copulaExpectation`**. -/
theorem copulaExpectation_le_frechetUpper (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hfC : Integrable (Function.uncurry f) (copulaCoupling C μ ν))
    (hfu : Integrable (Function.uncurry f) (copulaCoupling Copula.frechetUpper μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f C ≤ copulaExpectation μ ν f Copula.frechetUpper :=
  copulaExpectation_mono le_top hfc hf hfC hfu hslice

/-- **Reversed concordance monotonicity when `-f` is `Δ`-antitonic (bounded form)**. -/
theorem copulaExpectation_anti_of_neg_of_bounded {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f C₂ ≤ copulaExpectation μ ν f C₁ := by
  obtain ⟨B, hB⟩ := hbound
  have hle := copulaExpectation_mono_of_bounded hC (μ := μ) (ν := ν)
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc) hf
    ⟨B, fun x y ↦ by simpa [abs_neg] using hB x y⟩
  rw [copulaExpectation_def, copulaExpectation_def] at hle ⊢
  simp only [integral_neg] at hle
  linarith

/-- **Reversed concordance monotonicity when `-f` is `Δ`-antitonic**. -/
theorem copulaExpectation_anti_of_neg {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    (hf₁ : Integrable (Function.uncurry f) (copulaCoupling C₁ μ ν))
    (hf₂ : Integrable (Function.uncurry f) (copulaCoupling C₂ μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f C₂ ≤ copulaExpectation μ ν f C₁ := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hle := copulaExpectation_mono hC
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf hf₁.neg hf₂.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  rw [copulaExpectation_def, copulaExpectation_def] at hle ⊢
  simp only [integral_neg] at hle
  linarith

/-- **Reversed Fréchet--Hoeffding lower bound when `-f` is `Δ`-antitonic (bounded form)**. -/
theorem copulaExpectation_le_frechetLower_of_neg_of_bounded (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f C ≤ copulaExpectation μ ν f Copula.frechetLower :=
  copulaExpectation_anti_of_neg_of_bounded bot_le hfc hf hbound

/-- **Reversed Fréchet--Hoeffding lower bound when `-f` is `Δ`-antitonic**. -/
theorem copulaExpectation_le_frechetLower_of_neg (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    (hfl : Integrable (Function.uncurry f) (copulaCoupling Copula.frechetLower μ ν))
    (hfC : Integrable (Function.uncurry f) (copulaCoupling C μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f C ≤ copulaExpectation μ ν f Copula.frechetLower :=
  copulaExpectation_anti_of_neg bot_le hfc hf hfl hfC hslice

/-- **Reversed Fréchet--Hoeffding upper bound when `-f` is `Δ`-antitonic (bounded form)**. -/
theorem copulaExpectation_frechetUpper_le_of_neg_of_bounded (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    copulaExpectation μ ν f Copula.frechetUpper ≤ copulaExpectation μ ν f C :=
  copulaExpectation_anti_of_neg_of_bounded le_top hfc hf hbound

/-- **Reversed Fréchet--Hoeffding upper bound when `-f` is `Δ`-antitonic**. -/
theorem copulaExpectation_frechetUpper_le_of_neg (C : Copula)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    (hfC : Integrable (Function.uncurry f) (copulaCoupling C μ ν))
    (hfu : Integrable (Function.uncurry f) (copulaCoupling Copula.frechetUpper μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    copulaExpectation μ ν f Copula.frechetUpper ≤ copulaExpectation μ ν f C :=
  copulaExpectation_anti_of_neg le_top hfc hf hfC hfu hslice

end CopulaMonotonicity

/-! ### 5. Extremal Quantile Coupling Bounds and Independence Corollaries -/

section QuantileBounds

private lemma integral_antitheticCoupling_eq_intervalIntegral (μ ν : Measure ℝ) {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.antitheticCoupling ν)) :
    (∫ p, f p.1 p.2 ∂(μ.antitheticCoupling ν)) =
      ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  have hq : Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u)) := by fun_prop
  rw [Measure.antitheticCoupling_def] at hf ⊢
  change (∫ p, Function.uncurry f p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
    fun t ↦ (μ.quantile t, ν.quantile (1 - t)))) = _
  rw [integral_map hq.aemeasurable hf, ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]
  rfl

private lemma integral_quantileCoupling_eq_intervalIntegral (μ ν : Measure ℝ) {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.quantileCoupling ν)) :
    (∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν)) =
      ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have hq : Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile u) := by fun_prop
  rw [Measure.quantileCoupling_def] at hf ⊢
  change (∫ p, Function.uncurry f p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
    fun t ↦ (μ.quantile t, ν.quantile t))) = _
  rw [integral_map hq.aemeasurable hf, ← unitUniformMeasure_eq_Ioo, integral_unitUniformMeasure]
  rfl

private lemma integrable_antitheticCoupling_iff {μ ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.antitheticCoupling ν)) :
    Integrable (Function.uncurry f) (μ.antitheticCoupling ν) ↔
      IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1 := by
  have hq : Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u)) := by fun_prop
  rw [Measure.antitheticCoupling_def] at hf ⊢
  rw [integrable_map_measure hf hq.aemeasurable,
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  rfl

private lemma integrable_quantileCoupling_iff {μ ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.quantileCoupling ν)) :
    Integrable (Function.uncurry f) (μ.quantileCoupling ν) ↔
      IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1 := by
  have hq : Measurable fun u : ℝ ↦ (μ.quantile u, ν.quantile u) := by fun_prop
  rw [Measure.quantileCoupling_def] at hf ⊢
  rw [integrable_map_measure hf hq.aemeasurable,
    intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  rfl

/-- Integrability of `x ↦ |x| ^ r` (`0 ≤ r`) under `MemLp id (ENNReal.ofReal r) μ`. -/
theorem integrable_rpow_abs_of_memLp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simp only [Real.rpow_zero]; exact integrable_const 1
  · have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
      hμ.aestronglyMeasurable).mp hμ.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hr] at hlt
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ r)) = fun x : ℝ ↦ ‖x‖ₑ ^ r := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable)
      (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)).mp (heq ▸ hlt.ne)

private lemma integrable_of_polyGrowth_of_memLp {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    {r C : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ)
    (hν : MemLp id (ENNReal.ofReal r) ν)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    Integrable (Function.uncurry f) π ∧
      Integrable (fun x ↦ f x 0) μ ∧ Integrable (fun y ↦ f 0 y) ν := by
  have instProbπ := hπ.isProbabilityMeasure
  have instProbν := hπ.isProbabilityMeasure_right
  have hIntX := integrable_rpow_abs_of_memLp hr hμ
  have hIntY := integrable_rpow_abs_of_memLp hr hν
  have hInt1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ r) π :=
    (integrable_map_measure (continuous_abs.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rwa [← Measure.fst, hπ.fst_eq])
  have hInt2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ r) π :=
    (integrable_map_measure (continuous_abs.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [← Measure.snd, hπ.snd_eq])
  have hdomπ : Integrable (fun p : ℝ × ℝ ↦ C * (1 + |p.1| ^ r + |p.2| ^ r)) π :=
    (((integrable_const 1).add hInt1).add hInt2).const_mul C
  have hfπ : Integrable (Function.uncurry f) π :=
    hdomπ.mono' hfc.aestronglyMeasurable (ae_of_all π fun p ↦ by
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair]; exact hgrowth p.1 p.2)
  have hdomμ : Integrable (fun x : ℝ ↦ C * (1 + |x| ^ r + |(0 : ℝ)| ^ r)) μ :=
    (((integrable_const 1).add hIntX).add (integrable_const _)).const_mul C
  have hfμ : Integrable (fun x ↦ f x 0) μ :=
    hdomμ.mono' (hfc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs]; exact hgrowth x 0)
  have hdomν : Integrable (fun y : ℝ ↦ C * (1 + |(0 : ℝ)| ^ r + |y| ^ r)) ν :=
    (((integrable_const 1).add (integrable_const _)).add hIntY).const_mul C
  have hfν : Integrable (fun y ↦ f 0 y) ν :=
    hdomν.mono' (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all ν fun y ↦ by rw [Real.norm_eq_abs]; exact hgrowth 0 y)
  exact ⟨hfπ, hfμ, hfν⟩

/-- **Product measure nested quantile integral identity**: for probability measures `μ, ν` and an
integrable bivariate function `f` on `μ.prod ν`,
`∫ p, f p.1 p.2 ∂(μ.prod ν) = ∫ u in 0..1, ∫ v in 0..1, f (μ.quantile u) (ν.quantile v)`. -/
theorem integral_prod_eq_intervalIntegral_quantile {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    (∫ p, f p.1 p.2 ∂(μ.prod ν)) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v) := by
  let q : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ.quantile p.1, ν.quantile p.2)
  have hqm : Measurable q :=
    ((Measure.measurable_quantile μ).comp measurable_fst).prodMk
      ((Measure.measurable_quantile ν).comp measurable_snd)
  have hmap : (unitUniformMeasure.prod unitUniformMeasure).map q = μ.prod ν := by
    rw [← Copula.measure_indep, ← copulaCoupling_def, copulaCoupling_indep]
  have hf_map : Integrable (fun p : ℝ × ℝ ↦ f (μ.quantile p.1) (ν.quantile p.2))
      (unitUniformMeasure.prod unitUniformMeasure) :=
    (integrable_map_measure (f := q) (g := Function.uncurry f)
      (hmap ▸ hf.aestronglyMeasurable) hqm.aemeasurable).mp (hmap ▸ hf)
  change (∫ p, Function.uncurry f p ∂(μ.prod ν)) = _
  rw [← hmap, integral_map hqm.aemeasurable (hmap ▸ hf.aestronglyMeasurable)]
  change (∫ p, f (μ.quantile p.1) (ν.quantile p.2)
      ∂(unitUniformMeasure.prod unitUniformMeasure)) = _
  rw [MeasureTheory.integral_prod _ hf_map, integral_unitUniformMeasure]
  exact intervalIntegral.integral_congr fun u _ ↦ integral_unitUniformMeasure _

/-- **Independent random variables nested quantile integral identity**. -/
theorem integral_eq_intervalIntegral_quantile_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    {f : ℝ → ℝ → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    (∫ ω, f (X ω) (Y ω) ∂P) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v) := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have instProbν : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod ν := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
  have hXYm := hX.aemeasurable.prodMk hY.aemeasurable
  have hint := integral_map hXYm (hprod ▸ hf.aestronglyMeasurable)
  rw [hprod] at hint
  exact hint.symm.trans (integral_prod_eq_intervalIntegral_quantile hf)

/-- **Extremal quantile bounds for couplings (integrable form)**. -/
theorem integral_quantile_one_sub_le_and_le_integral_quantile {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hfπ : Integrable (Function.uncurry f) π)
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have hfsm := isDeltaAntitonic_iff_isSupermodular2D.mp hf
  have hfa' := (integrable_antitheticCoupling_iff hfc.aestronglyMeasurable).mpr hfa
  have hfq' := (integrable_quantileCoupling_iff hfc.aestronglyMeasurable).mpr hfq
  have hlo := integral_antitheticCoupling_le hπ hfc hfsm hfa' hfπ hslice
  have hhi := integral_le_quantileCoupling hπ hfc hfsm hfπ hfq' hslice
  rw [integral_antitheticCoupling_eq_intervalIntegral μ ν hfc.aestronglyMeasurable] at hlo
  rw [integral_quantileCoupling_eq_intervalIntegral μ ν hfc.aestronglyMeasurable] at hhi
  exact ⟨hlo, hhi⟩

/-- **Extremal quantile bounds for couplings (bounded form)**. -/
theorem integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have hfsm := isDeltaAntitonic_iff_isSupermodular2D.mp hf
  have hlo := integral_antitheticCoupling_le_of_bounded hπ hfc hfsm hbound
  have hhi := integral_le_quantileCoupling_of_bounded hπ hfc hfsm hbound
  rw [integral_antitheticCoupling_eq_intervalIntegral μ ν hfc.aestronglyMeasurable] at hlo
  rw [integral_quantileCoupling_eq_intervalIntegral μ ν hfc.aestronglyMeasurable] at hhi
  exact ⟨hlo, hhi⟩

/-- **Extremal quantile bounds for couplings (`MemLp` / polynomial-growth form)**. -/
theorem integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    {r C : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ)
    (hν : MemLp id (ENNReal.ofReal r) ν)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have instProbν := hπ.isProbabilityMeasure_right
  have ⟨hfπ, hfμ, hfν⟩ := integrable_of_polyGrowth_of_memLp hπ hfc hr hμ hν hgrowth
  have ⟨hfa, _, _⟩ := integrable_of_polyGrowth_of_memLp (μ.isCoupling_antitheticCoupling ν)
    hfc hr hμ hν hgrowth
  have ⟨hfq, _, _⟩ := integrable_of_polyGrowth_of_memLp (μ.isCoupling_quantileCoupling ν)
    hfc hr hμ hν hgrowth
  exact integral_quantile_one_sub_le_and_le_integral_quantile hπ hfc hf hfπ
    ((integrable_antitheticCoupling_iff hfc.aestronglyMeasurable).mp hfa)
    ((integrable_quantileCoupling_iff hfc.aestronglyMeasurable).mp hfq)
    ⟨0, 0, hfμ, hfν⟩

private lemma flip_sandwich {a b c : ℝ} (h : -c ≤ -b ∧ -b ≤ -a) : a ≤ b ∧ b ≤ c :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Reversed extremal quantile bounds for couplings when `-f` is `Δ`-antitonic (integrable
form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_of_neg {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hfπ : Integrable (Function.uncurry f) π)
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hneg := integral_quantile_one_sub_le_and_le_integral_quantile hπ
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf hfπ.neg hfa.neg hfq.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

/-- **Reversed extremal quantile bounds for couplings when `-f` is `Δ`-antitonic (bounded form)**.
-/
theorem integral_quantile_le_and_le_quantile_one_sub_of_neg_of_bounded {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  obtain ⟨B, hB⟩ := hbound
  have hneg := integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded hπ
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf ⟨B, fun x y ↦ by simpa [abs_neg] using hB x y⟩
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

/-- **Reversed extremal quantile bounds for couplings when `-f` is `Δ`-antitonic (`MemLp` /
polynomial-growth form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_of_neg_of_memLp {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    {r C : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ)
    (hν : MemLp id (ENNReal.ofReal r) ν)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ p, f p.1 p.2 ∂π) ∧
      (∫ p, f p.1 p.2 ∂π) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  have hneg := integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp hπ
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf hr hμ hν fun x y ↦ by simpa [abs_neg] using hgrowth x y
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

private lemma hasLaw_integral_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) :
    (∫ ω, f (X ω) (Y ω) ∂P) = ∫ p, f p.1 p.2 ∂(P.map fun ω ↦ (X ω, Y ω)) :=
  (integral_map (hX.aemeasurable.prodMk hY.aemeasurable) hfc.aestronglyMeasurable).symm

/-- **Extremal quantile bounds for random variables (integrable form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hfP : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hcoup := isCoupling_map_prodMk_of_hasLaw hX hY
  have hfπ : Integrable (Function.uncurry f) (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hfc.aestronglyMeasurable
      (hX.aemeasurable.prodMk hY.aemeasurable)).mpr hfP
  rw [hasLaw_integral_eq_map hX hY hfc]
  exact integral_quantile_one_sub_le_and_le_integral_quantile hcoup hfc hf hfπ hfa hfq hslice

/-- **Extremal quantile bounds for random variables (bounded form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_of_hasLaw_bounded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  rw [hasLaw_integral_eq_map hX hY hfc]
  exact integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded
    (isCoupling_map_prodMk_of_hasLaw hX hY) hfc hf hbound

/-- **Extremal quantile bounds for random variables (`MemLp` / polynomial-growth form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_of_hasLaw_memLp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    {r C : ℝ} (hr : 0 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have instProbμ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hμ : MemLp id (ENNReal.ofReal r) μ :=
    hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hXLp
  have hν : MemLp id (ENNReal.ofReal r) ν :=
    hY.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hYLp
  rw [hasLaw_integral_eq_map hX hY hfc]
  exact integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp
    (isCoupling_map_prodMk_of_hasLaw hX hY) hfc hf hr hμ hν hgrowth

/-- **Reversed extremal quantile bounds for random variables when `-f` is `Δ`-antitonic (integrable
form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hfP : Integrable (fun ω ↦ f (X ω) (Y ω)) P)
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hneg := integral_quantile_one_sub_le_and_le_quantile_of_hasLaw hX hY
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf hfP.neg hfa.neg hfq.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

/-- **Reversed extremal quantile bounds for random variables when `-f` is `Δ`-antitonic (bounded
form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg_bounded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  obtain ⟨B, hB⟩ := hbound
  have hneg := integral_quantile_one_sub_le_and_le_quantile_of_hasLaw_bounded hX hY
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf ⟨B, fun x y ↦ by simpa [abs_neg] using hB x y⟩
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

/-- **Reversed extremal quantile bounds for random variables when `-f` is `Δ`-antitonic (`MemLp` /
polynomial-growth form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg_memLp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    {r C : ℝ} (hr : 0 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  have hneg := integral_quantile_one_sub_le_and_le_quantile_of_hasLaw_memLp hX hY
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hf hr hXLp hYLp fun x y ↦ by simpa [abs_neg] using hgrowth x y
  simp only [intervalIntegral.integral_neg, integral_neg] at hneg
  exact flip_sandwich hneg

/-- **Independence / product-measure quantile bounds (integrable form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_prod {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hfprod : Integrable (Function.uncurry f) (μ.prod ν))
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_one_sub_le_and_le_integral_quantile
    (TauCeti.isCoupling_prod μ ν) hfc hf hfprod hfa hfq hslice

/-- **Independence / product-measure quantile bounds (bounded form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_prod_bounded {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  obtain ⟨B, hB⟩ := hbound
  have hfprod : Integrable (Function.uncurry f) (μ.prod ν) :=
    Integrable.of_bound hfc.aestronglyMeasurable B (ae_of_all _ fun p ↦ hB p.1 p.2)
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_one_sub_le_and_le_integral_quantile_of_bounded
    (TauCeti.isCoupling_prod μ ν) hfc hf ⟨B, hB⟩

/-- **Independence / product-measure quantile bounds (`MemLp` / polynomial-growth form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_prod_memLp {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    {r C : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ)
    (hν : MemLp id (ENNReal.ofReal r) ν)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have ⟨hfprod, _, _⟩ := integrable_of_polyGrowth_of_memLp (TauCeti.isCoupling_prod μ ν)
    hfc hr hμ hν hgrowth
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_one_sub_le_and_le_integral_quantile_of_memLp
    (TauCeti.isCoupling_prod μ ν) hfc hf hr hμ hν hgrowth

/-- **Reversed independence / product-measure quantile bounds when `-f` is `Δ`-antitonic
(integrable form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_prod_neg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    (hfprod : Integrable (Function.uncurry f) (μ.prod ν))
    (hfa : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile (1 - u))) volume 0 1)
    (hfq : IntervalIntegrable (fun u ↦ f (μ.quantile u) (ν.quantile u)) volume 0 1)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_le_and_le_quantile_one_sub_of_neg
    (TauCeti.isCoupling_prod μ ν) hfc hf hfprod hfa hfq hslice

/-- **Reversed independence / product-measure quantile bounds when `-f` is `Δ`-antitonic
(bounded form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_prod_neg_bounded {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y)) (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  obtain ⟨B, hB⟩ := hbound
  have hfprod : Integrable (Function.uncurry f) (μ.prod ν) :=
    Integrable.of_bound hfc.aestronglyMeasurable B (ae_of_all _ fun p ↦ hB p.1 p.2)
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_le_and_le_quantile_one_sub_of_neg_of_bounded
    (TauCeti.isCoupling_prod μ ν) hfc hf ⟨B, hB⟩

/-- **Reversed independence / product-measure quantile bounds when `-f` is `Δ`-antitonic
(`MemLp` / polynomial-growth form)**. -/
theorem integral_quantile_le_and_le_quantile_one_sub_prod_neg_memLp {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    {r C : ℝ} (hr : 0 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ)
    (hν : MemLp id (ENNReal.ofReal r) ν)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ≤
        ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  have ⟨hfprod, _, _⟩ := integrable_of_polyGrowth_of_memLp (TauCeti.isCoupling_prod μ ν)
    hfc hr hμ hν hgrowth
  rw [← integral_prod_eq_intervalIntegral_quantile hfprod]
  exact integral_quantile_le_and_le_quantile_one_sub_of_neg_of_memLp
    (TauCeti.isCoupling_prod μ ν) hfc hf hr hμ hν hgrowth

/-- **Independent random variables quantile sandwich (`MemLp` / polynomial-growth form)**. -/
theorem integral_quantile_one_sub_le_and_le_quantile_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hf : IsDeltaAntitonic f)
    {r C : ℝ} (hr : 0 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ ω, f (X ω) (Y ω) ∂P) =
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u))) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u) := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have instProbν : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  have hμ : MemLp id (ENNReal.ofReal r) μ :=
    hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hXLp
  have hν : MemLp id (ENNReal.ofReal r) ν :=
    hY.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hYLp
  have ⟨hfprod, _, _⟩ := integrable_of_polyGrowth_of_memLp (TauCeti.isCoupling_prod μ ν)
    hfc hr hμ hν hgrowth
  exact ⟨integral_eq_intervalIntegral_quantile_of_indepFun hX hY hXY hfprod,
    integral_quantile_one_sub_le_and_le_quantile_of_hasLaw_memLp hX hY hfc hf hr hXLp hYLp hgrowth⟩

/-- **Reversed independent random variables quantile sandwich (`MemLp` / polynomial-growth form)**
when `-f` is `Δ`-antitonic. -/
theorem integral_quantile_le_and_le_quantile_one_sub_indepFun_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hf : IsDeltaAntitonic (fun x y ↦ -f x y))
    {r C : ℝ} (hr : 0 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P)
    (hgrowth : ∀ x y : ℝ, |f x y| ≤ C * (1 + |x| ^ r + |y| ^ r)) :
    (∫ ω, f (X ω) (Y ω) ∂P) =
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile v)) ∧
      (∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile u)) ≤ (∫ ω, f (X ω) (Y ω) ∂P) ∧
      (∫ ω, f (X ω) (Y ω) ∂P) ≤ ∫ u in (0 : ℝ)..1, f (μ.quantile u) (ν.quantile (1 - u)) := by
  have instProbμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have instProbν : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  have hμ : MemLp id (ENNReal.ofReal r) μ :=
    hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hXLp
  have hν : MemLp id (ENNReal.ofReal r) ν :=
    hY.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hYLp
  have ⟨hfprod, _, _⟩ := integrable_of_polyGrowth_of_memLp (TauCeti.isCoupling_prod μ ν)
    hfc hr hμ hν hgrowth
  exact ⟨integral_eq_intervalIntegral_quantile_of_indepFun hX hY hXY hfprod,
    integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg_memLp hX hY hfc hf hr hXLp hYLp
      hgrowth⟩

end QuantileBounds

/-! ### 6. Joint Intended-Domain Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

private lemma abs_sub_sq_polyGrowth (x y : ℝ) :
    |(|x - y| ^ (2 : ℝ))| ≤ 2 * (1 + |x| ^ (2 : ℝ) + |y| ^ (2 : ℝ)) := by
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two, Real.rpow_two,
    Real.rpow_two, sq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg (x + y)]

private lemma integral_abs_sub_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ μ) (hmem2 : MemLp id 2 μ) :
    (∫ z : ℝ × ℝ, |z.1 - z.2| ^ (2 : ℝ) ∂π) =
      2 * (∫ x, x ^ 2 ∂μ) - 2 * ∫ z : ℝ × ℝ, z.1 * z.2 ∂π := by
  have instProbπ := hπ.isProbabilityMeasure
  have hf1 : MemLp Prod.fst 2 π := hmem2.comp_measurePreserving hπ.measurePreserving_fst
  have hf2 : MemLp Prod.snd 2 π := hmem2.comp_measurePreserving hπ.measurePreserving_snd
  have hfun : (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ (2 : ℝ)) =
      fun z ↦ (z.1 ^ 2 - 2 * (z.1 * z.2)) + z.2 ^ 2 := funext fun z ↦ by
    rw [Real.rpow_two, sq_abs]; ring
  have hq1 : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂π) = ∫ x, x ^ 2 ∂μ := by
    conv_rhs => rw [← hπ.fst_eq, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  have hq2 : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂π) = ∫ y, y ^ 2 ∂μ := by
    conv_rhs => rw [← hπ.snd_eq, Measure.snd]
    exact (integral_map measurable_snd.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [hfun, integral_add (f := fun z : ℝ × ℝ ↦ z.1 ^ 2 - 2 * (z.1 * z.2))
      (g := fun z : ℝ × ℝ ↦ z.2 ^ 2) (hf1.integrable_sq.sub ((hf1.integrable_mul hf2).const_mul 2))
      hf2.integrable_sq,
    integral_sub (f := fun z : ℝ × ℝ ↦ z.1 ^ 2) (g := fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2))
      hf1.integrable_sq ((hf1.integrable_mul hf2).const_mul 2),
    integral_const_mul, hq1, hq2]
  ring

/-- **Atomless Gaussian witness**: on `μ = gaussianReal 0 1` under `P = μ.prod μ`, Sklar's copula
equals `Copula.indep`, `P = copulaCoupling (sklarCopula P) μ μ`, and the quadratic cost
`(x, y) ↦ |x - y| ^ 2` satisfies the reversed quantile sandwich with exact expectation `2` and
strict lower separation `0 < 2 ≤ upper`. -/
theorem witness_gaussianReal_sklar_and_theorem2 :
    let μ := gaussianReal 0 1
    let P := μ.prod μ
    have instNullFst : NullSingletonClass P.fst := by
      let instNullμ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      infer_instance
    have instNullSnd : NullSingletonClass P.snd := by
      let instNullμ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      infer_instance
    sklarCopula P = Copula.indep ∧
    P = copulaCoupling (sklarCopula P) P.fst P.snd ∧
    (∫ ω : ℝ × ℝ, |ω.1 - ω.2| ^ (2 : ℝ) ∂P) = 2 ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile u| ^ (2 : ℝ)) <
      (∫ ω : ℝ × ℝ, |ω.1 - ω.2| ^ (2 : ℝ) ∂P) ∧
    (∫ ω : ℝ × ℝ, |ω.1 - ω.2| ^ (2 : ℝ) ∂P) ≤
      ∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile (1 - u)| ^ (2 : ℝ) := by
  intro μ P instNullFst instNullSnd
  have instNullμ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hX : HasLaw Prod.fst μ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hY : HasLaw Prod.snd μ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hmem2 : MemLp id (ENNReal.ofReal 2) μ := memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
  have hfc : Continuous (Function.uncurry fun x y : ℝ ↦ |x - y| ^ (2 : ℝ)) :=
    (continuous_fst.sub continuous_snd).abs.rpow_const fun _ ↦ Or.inr zero_le_two
  have hsand := integral_quantile_le_and_le_quantile_one_sub_of_hasLaw_neg_memLp hX hY hfc
    (isDeltaAntitonic_neg_abs_sub_rpow one_le_two) zero_le_two (hX.memLp hmem2) (hY.memLp hmem2)
    abs_sub_sq_polyGrowth
  have hx1 : ∫ x, x ∂μ = 0 := integral_id_gaussianReal
  have hx2 : ∫ x, x ^ 2 ∂μ = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, hx1] at hv
    simpa using hv
  have hmem2' : MemLp id 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hmem2
  have hexp : (∫ ω : ℝ × ℝ, |ω.1 - ω.2| ^ (2 : ℝ) ∂P) = 2 := by
    rw [integral_abs_sub_sq_eq (TauCeti.isCoupling_prod μ μ) hmem2',
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hx1, hx2]
    norm_num
  have hdiag : (∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile u| ^ (2 : ℝ)) = 0 := by simp
  refine ⟨sklarCopula_prod μ μ, eq_copulaCoupling_sklarCopula P, hexp, ?_, hsand.2⟩
  rw [hdiag, hexp]
  norm_num

/-- **Discrete two-point witness**: on `μ = twoPointMeasure 0 1`, `(x, y) ↦ x * y` is
`Δ`-antitonic (verified via the global `C²` mixed-derivative criterion), its copula expectations
strictly separate `0 < 1/4 < 1/2` across `Copula.frechetLower`, `Copula.indep`, and
`Copula.frechetUpper`, and `(x, y) ↦ |x - y| ^ 2` reverses the strict separation `0 < 1/2 < 1`. -/
theorem witness_twoPointMeasure_copulaExpectation :
    let μ := twoPointMeasure 0 1
    IsDeltaAntitonic (fun x y : ℝ ↦ x * y) ∧
    copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetLower = 0 ∧
    copulaExpectation μ μ (fun x y ↦ x * y) Copula.indep = 1 / 4 ∧
    copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetUpper = 1 / 2 ∧
    copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetLower <
      copulaExpectation μ μ (fun x y ↦ x * y) Copula.indep ∧
    copulaExpectation μ μ (fun x y ↦ x * y) Copula.indep <
      copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetUpper ∧
    copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.frechetUpper = 0 ∧
    copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.indep = 1 / 2 ∧
    copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.frechetLower = 1 := by
  intro μ
  have hda : IsDeltaAntitonic (fun x y : ℝ ↦ x * y) := by
    refine isDeltaAntitonic_of_mixedDeriv_nonneg (contDiff_fst.mul contDiff_snd) fun x y ↦ ?_
    have hd1 : (fun u ↦ deriv (fun v ↦ u * v) y) = fun u ↦ u := funext fun u ↦ by simp
    rw [hd1]
    norm_num
  have hfl : copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetLower = 0 := by
    rw [copulaExpectation_frechetLower,
      integral_antitheticCoupling_eq_intervalIntegral μ μ (by fun_prop),
      integral_mul_antitheticCoupling_twoPointMeasure (zero_lt_one : (0 : ℝ) < 1)]
    norm_num
  have hind : copulaExpectation μ μ (fun x y ↦ x * y) Copula.indep = 1 / 4 := by
    rw [copulaExpectation_indep, integral_mul_prod_twoPointMeasure]; norm_num
  have hfu : copulaExpectation μ μ (fun x y ↦ x * y) Copula.frechetUpper = 1 / 2 := by
    rw [copulaExpectation_frechetUpper,
      integral_quantileCoupling_eq_intervalIntegral μ μ (by fun_prop),
      integral_mul_quantileCoupling_twoPointMeasure]
    norm_num
  have hfc2 : Continuous (Function.uncurry fun x y : ℝ ↦ |x - y| ^ (2 : ℝ)) :=
    (continuous_fst.sub continuous_snd).abs.rpow_const fun _ ↦ Or.inr zero_le_two
  have hq0 : copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.frechetUpper = 0 := by
    rw [copulaExpectation_frechetUpper,
      integral_quantileCoupling_eq_intervalIntegral μ μ hfc2.aestronglyMeasurable]
    simp
  have hx2 : ∫ x, x ^ 2 ∂μ = 1 / 2 := by
    have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    dsimp only [μ]
    rw [twoPointMeasure_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf)
        ((integrable_dirac (by simp)).smul_measure hhalf),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    norm_num
  have hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, show {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl]
    dsimp only [μ]
    rw [twoPointMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  have hmem2 : MemLp id 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id 1 (hμ_supp.mono fun x hx ↦ by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hq_ind : copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.indep = 1 / 2 := by
    rw [copulaExpectation_indep, integral_abs_sub_sq_eq (TauCeti.isCoupling_prod μ μ) hmem2,
      hx2, ← copulaExpectation_indep, hind]
    norm_num
  have hq_fl : copulaExpectation μ μ (fun x y ↦ |x - y| ^ (2 : ℝ)) Copula.frechetLower = 1 := by
    rw [copulaExpectation_frechetLower,
      integral_abs_sub_sq_eq (μ.isCoupling_antitheticCoupling μ) hmem2,
      hx2, ← copulaExpectation_frechetLower, hfl]
    norm_num
  exact ⟨hda, hfl, hind, hfu, by linarith, by linarith, hq0, hq_ind, hq_fl⟩

end Witnesses

end Papers.arxiv_2606_06346

end

end
