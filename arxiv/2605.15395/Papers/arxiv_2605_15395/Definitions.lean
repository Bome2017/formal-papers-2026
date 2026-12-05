module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Hypoexponential.Transforms

import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Multivariate Matrix-Exponential and Phase-Type Distribution Classes: Definitions and Inclusions

This module formalizes the foundational definitions, equivalent characterizations, closure laws,
and preliminary class inclusions for univariate and multivariate matrix-exponential ($\mathrm{ME}$)
and phase-type ($\mathrm{PH}$) probability distributions under standard Lean axioms:

1. **Support on the nonnegative half-line and orthant, and Laplace transforms**:
   the nonnegative orthant `nonnegOrthant n`, probability-measure support predicates
   `IsSupportedOnNonneg` and `IsSupportedOnNonnegOrthant`, univariate Laplace--Stieltjes transform
   `[0, ∞)` and `[0, ∞)^n`, limits at infinity recovering the atom at the origin, linear-projection
   transform bridge, and univariate Laplace determinacy on `[0, ∞)`.
2. **Transient Markov subgenerators and univariate $\mathrm{ME}$ and $\mathrm{PH}$ classes**:
   `IsTransientSubgenerator` with invertible-Metzler and nonsingular-M-matrix equivalences,
   Hurwitz and subgenerator resolvent invertibility and entrywise nonnegativity,
   `IsMatrixExponential` (`meClass`) with its matrix-exponential density/atom characterization
   (`IsMatrixExponential.eq_dirac_add_withDensity`), converse density characterization
   (`isMatrixExponential_of_hurwitz_nonneg_density`), and existence of positive exponential
   moments (`IsMatrixExponential.exists_pos_integrable_exp`).
3. **Further Section 2 characterizations and multivariate classes**:
   The rational Laplace--Stieltjes characterization of $\mathrm{ME}$, univariate $\mathrm{PH}$
   closure laws, and the multivariate classes $\mathrm{MPH}^*_n, \mathrm{MME}^*_n,
   \mathrm{MVME}_n, \mathrm{MVPH}_n$ with their preliminary inclusions are developed in
   `Papers.«arxiv-2605.15395».MultivariateClasses`.

## Main declarations

* Support & transforms: `nonnegOrthant`, `IsSupportedOnNonneg`, `IsSupportedOnNonnegOrthant`,
  `laplaceStieltjes`, `jointLaplace`, `laplaceStieltjes_map_dotProduct`,
  `tendsto_laplaceStieltjes_atTop`, `tendsto_jointLaplace_ray_atTop`, `ext_of_laplaceStieltjes_eq`.
* Subgenerators & univariate $\mathrm{ME}$: `IsTransientSubgenerator`,
  `isTransientSubgenerator_iff_isUnit`, `isTransientSubgenerator_iff_isNonsingularMMatrix`,
  `IsMatrixExponential`, `meClass`, `matrixExpVec`, `meDensity`,
  `IsMatrixExponential.eq_dirac_add_withDensity`,
  `isMatrixExponential_of_hurwitz_nonneg_density`,
  `IsMatrixExponential.exists_pos_integrable_exp`.

## Source correspondence

Corresponds to `MVME_MVPH_Final.tex`, Section `\label{sec-defs}`:
* Preliminaries (lines 79--82): `nonnegOrthant`, `IsSupportedOnNonneg`,
  `IsSupportedOnNonnegOrthant`, `laplaceStieltjes`, `jointLaplace`,
  `laplaceStieltjes_map_dotProduct`, `tendsto_laplaceStieltjes_atTop`,
  `tendsto_jointLaplace_ray_atTop`, `ext_of_laplaceStieltjes_eq`.
* `\label{def-univariate}` and `\label{eq-univariate-me}` (subgenerator equivalences and
  $\mathrm{ME}$ density/atom characterization): `IsTransientSubgenerator`,
  `isTransientSubgenerator_iff_isUnit`,
  `isTransientSubgenerator_iff_isNonsingularMMatrix`,
  `IsMatrixExponential`, `meClass`, `IsMatrixExponential.eq_dirac_add_withDensity`,
  `isMatrixExponential_of_hurwitz_nonneg_density`,
  `IsMatrixExponential.exists_pos_integrable_exp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2605_15395

/-! ### 1. Nonnegative Support and Univariate / Multivariate Laplace Transforms -/

/-- The nonnegative orthant $\mathbb{R}_+^n = \{x \in \mathbb{R}^n \mid \forall j,\, 0 \le x_j\}$.
-/
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j, 0 ≤ x j}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x | ∀ j, 0 ≤ x j} :=
  rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthant n ↔ ∀ j, 0 ≤ x j :=
  Iff.rfl

theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegOrthant n :=
  fun _ ↦ le_rfl

/-- `nonnegOrthant n` is closed under addition. -/
theorem add_mem_nonnegOrthant {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) :
    x + y ∈ nonnegOrthant n :=
  fun j ↦ add_nonneg (hx j) (hy j)

/-- `nonnegOrthant n` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonnegOrthant {n : ℕ} {c : ℝ} {x : Fin n → ℝ}
    (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant n) :
    c • x ∈ nonnegOrthant n :=
  fun j ↦ mul_nonneg hc (hx j)

/-- The dot product of two vectors in `nonnegOrthant n` is nonnegative. -/
theorem dotProduct_nonneg_of_mem_nonnegOrthant {n : ℕ} {a x : Fin n → ℝ}
    (ha : a ∈ nonnegOrthant n) (hx : x ∈ nonnegOrthant n) :
    0 ≤ a ⬝ᵥ x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hx j)

/-- `nonnegOrthant n` is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have hEq : nonnegOrthant n = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' Ici 0 := by
    ext x; simp
  rw [hEq]
  exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)

/-- `nonnegOrthant n` is a measurable subset of `Fin n → ℝ`. -/
theorem measurableSet_nonnegOrthant (n : ℕ) : MeasurableSet (nonnegOrthant n) :=
  (isClosed_nonnegOrthant n).measurableSet

/-- A Borel measure on `ℝ` is a probability measure supported on `[0, ∞)`. -/
def IsSupportedOnNonneg (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Ici (0 : ℝ))ᶜ = 0

/-- Definitional unfolding of `IsSupportedOnNonneg`. -/
theorem isSupportedOnNonneg_def (μ : Measure ℝ) :
    IsSupportedOnNonneg μ ↔ IsProbabilityMeasure μ ∧ μ (Ici (0 : ℝ))ᶜ = 0 :=
  Iff.rfl

@[grind =]
theorem isSupportedOnNonneg_iff {μ : Measure ℝ} :
    IsSupportedOnNonneg μ ↔ IsProbabilityMeasure μ ∧ μ (Ici (0 : ℝ))ᶜ = 0 :=
  Iff.rfl

/-- Extract `IsProbabilityMeasure μ` from `IsSupportedOnNonneg μ`. -/
theorem IsSupportedOnNonneg.isProbabilityMeasure {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    IsProbabilityMeasure μ :=
  hμ.1

/-- Almost every point under an `IsSupportedOnNonneg` measure is nonnegative. -/
theorem IsSupportedOnNonneg.ae_nonneg {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  ae_iff.mpr (by convert hμ.2 using 2; ext x; simp)

/-- The Dirac measure at `0` is supported on `[0, ∞)`. -/
theorem isSupportedOnNonneg_dirac_zero : IsSupportedOnNonneg (Measure.dirac 0) :=
  ⟨Measure.dirac.isProbabilityMeasure, by simp⟩

/-- A Borel measure on `Fin n → ℝ` is a probability measure supported on `nonnegOrthant n`. -/
def IsSupportedOnNonnegOrthant {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (nonnegOrthant n)ᶜ = 0

/-- Definitional unfolding of `IsSupportedOnNonnegOrthant`. -/
theorem isSupportedOnNonnegOrthant_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsSupportedOnNonnegOrthant μ ↔ IsProbabilityMeasure μ ∧ μ (nonnegOrthant n)ᶜ = 0 :=
  Iff.rfl

@[grind =]
theorem isSupportedOnNonnegOrthant_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsSupportedOnNonnegOrthant μ ↔ IsProbabilityMeasure μ ∧ μ (nonnegOrthant n)ᶜ = 0 :=
  Iff.rfl

/-- Extract `IsProbabilityMeasure μ` from `IsSupportedOnNonnegOrthant μ`. -/
theorem IsSupportedOnNonnegOrthant.isProbabilityMeasure {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- Almost every point under an `IsSupportedOnNonnegOrthant` measure lies in `nonnegOrthant n`. -/
theorem IsSupportedOnNonnegOrthant.ae_mem_nonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) : ∀ᵐ x ∂μ, x ∈ nonnegOrthant n :=
  ae_iff.mpr (by convert hμ.2)

/-- The Dirac measure at `0` on `Fin n → ℝ` is supported on `nonnegOrthant n`. -/
theorem isSupportedOnNonnegOrthant_dirac_zero (n : ℕ) :
    IsSupportedOnNonnegOrthant (Measure.dirac (0 : Fin n → ℝ)) :=
  ⟨Measure.dirac.isProbabilityMeasure, by simp⟩

/-- Pushing forward a measure supported on `nonnegOrthant n` along `x ↦ a ⬝ᵥ x` for
`a ∈ nonnegOrthant n` yields a univariate probability measure supported on `[0, ∞)`. -/
theorem IsSupportedOnNonnegOrthant.map_dotProduct {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant n) :
    IsSupportedOnNonneg (μ.map (fun x ↦ a ⬝ᵥ x)) := by
  let _ := hμ.isProbabilityMeasure
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) :=
    (continuous_const.dotProduct continuous_id).measurable
  have hprob : IsProbabilityMeasure (μ.map (fun x : Fin n → ℝ ↦ a ⬝ᵥ x)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hprob, ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Ici.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμ.2
  intro hx_orth
  exact hx (dotProduct_nonneg_of_mem_nonnegOrthant ha hx_orth)

/-- The univariate Laplace--Stieltjes transform $\mathcal{L}_\mu(s) = \int e^{-s x}\,d\mu(x)$. -/
def laplaceStieltjes (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (-s * x) ∂μ

/-- Definitional unfolding of `laplaceStieltjes`. -/
theorem laplaceStieltjes_def (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ :=
  rfl

/-- Integral evaluation formula for `laplaceStieltjes`. -/
theorem laplaceStieltjes_apply (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ :=
  rfl

/-- The multivariate Laplace transform $L_\mu(s) = \int e^{-\langle s, x\rangle}\,d\mu(x)$. -/
def jointLaplace {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : Fin n → ℝ) : ℝ :=
  ∫ x, Real.exp (-(s ⬝ᵥ x)) ∂μ

/-- Definitional unfolding of `jointLaplace`. -/
theorem jointLaplace_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : Fin n → ℝ) :
    jointLaplace μ s = ∫ x, Real.exp (-(s ⬝ᵥ x)) ∂μ :=
  rfl

/-- Integral evaluation formula for `jointLaplace`. -/
theorem jointLaplace_apply {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : Fin n → ℝ) :
    jointLaplace μ s = ∫ x, Real.exp (-(s ⬝ᵥ x)) ∂μ :=
  rfl

@[simp]
theorem laplaceStieltjes_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    laplaceStieltjes μ 0 = 1 := by
  simp [laplaceStieltjes]

@[simp]
theorem laplaceStieltjes_dirac_zero (s : ℝ) :
    laplaceStieltjes (Measure.dirac 0) s = 1 := by
  simp [laplaceStieltjes]

@[simp]
theorem jointLaplace_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    jointLaplace μ 0 = 1 := by
  simp [jointLaplace]

@[simp]
theorem jointLaplace_dirac_zero {n : ℕ} (s : Fin n → ℝ) :
    jointLaplace (Measure.dirac (0 : Fin n → ℝ)) s = 1 := by
  simp [jointLaplace]

/-- For `μ` supported on `[0, ∞)` and `s ≥ 0`, `x ↦ exp (-s * x)` is `μ`-integrable. -/
theorem IsSupportedOnNonneg.integrable_exp_neg_mul {μ : Measure ℝ}
    (hμ : IsSupportedOnNonneg μ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-s * x)) μ := by
  let _ := hμ.isProbabilityMeasure
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
  filter_upwards [hμ.ae_nonneg] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

/-- For any measure `μ` on `ℝ` and `s : ℝ`, `0 ≤ laplaceStieltjes μ s`. -/
theorem laplaceStieltjes_nonneg (μ : Measure ℝ) (s : ℝ) :
    0 ≤ laplaceStieltjes μ s :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- For `μ` supported on `[0, ∞)` and `s ≥ 0`, `laplaceStieltjes μ s ≤ 1`. -/
theorem IsSupportedOnNonneg.laplaceStieltjes_le_one {μ : Measure ℝ}
    (hμ : IsSupportedOnNonneg μ) {s : ℝ} (hs : 0 ≤ s) :
    laplaceStieltjes μ s ≤ 1 := by
  let _ := hμ.isProbabilityMeasure
  rw [laplaceStieltjes_def]
  calc ∫ x, Real.exp (-s * x) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := by
        refine integral_mono_ae (hμ.integrable_exp_neg_mul hs) (integrable_const 1) ?_
        filter_upwards [hμ.ae_nonneg] with x hx
        rw [Real.exp_le_one_iff]
        nlinarith
    _ = 1 := by simp

/-- For `μ` supported on `nonnegOrthant n` and `s ∈ nonnegOrthant n`, `x ↦ exp (-(s ⬝ᵥ x))` is
`μ`-integrable. -/
theorem IsSupportedOnNonnegOrthant.integrable_exp_neg_dotProduct {n : ℕ}
    {μ : Measure (Fin n → ℝ)} (hμ : IsSupportedOnNonnegOrthant μ) {s : Fin n → ℝ}
    (hs : s ∈ nonnegOrthant n) :
    Integrable (fun x ↦ Real.exp (-(s ⬝ᵥ x))) μ := by
  let _ := hμ.isProbabilityMeasure
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_exp.comp (continuous_const.dotProduct continuous_id).neg).aestronglyMeasurable
    ?_
  filter_upwards [hμ.ae_mem_nonnegOrthant] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact dotProduct_nonneg_of_mem_nonnegOrthant hs hx

/-- For any measure `μ` on `Fin n → ℝ` and `s : Fin n → ℝ`, `0 ≤ jointLaplace μ s`. -/
theorem jointLaplace_nonneg {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : Fin n → ℝ) :
    0 ≤ jointLaplace μ s :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- For `μ` supported on `nonnegOrthant n` and `s ∈ nonnegOrthant n`, `jointLaplace μ s ≤ 1`. -/
theorem IsSupportedOnNonnegOrthant.jointLaplace_le_one {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) {s : Fin n → ℝ} (hs : s ∈ nonnegOrthant n) :
    jointLaplace μ s ≤ 1 := by
  let _ := hμ.isProbabilityMeasure
  rw [jointLaplace_def]
  calc ∫ x, Real.exp (-(s ⬝ᵥ x)) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := by
        refine integral_mono_ae (hμ.integrable_exp_neg_dotProduct hs) (integrable_const 1) ?_
        filter_upwards [hμ.ae_mem_nonnegOrthant] with x hx
        rw [Real.exp_le_one_iff, Left.neg_nonpos_iff]
        exact dotProduct_nonneg_of_mem_nonnegOrthant hs hx
    _ = 1 := by simp

/-- For `μ` supported on `[0, ∞)`, `laplaceStieltjes μ` is continuous on `[0, ∞)`. -/
theorem IsSupportedOnNonneg.continuousOn_laplaceStieltjes {μ : Measure ℝ}
    (hμ : IsSupportedOnNonneg μ) :
    ContinuousOn (laplaceStieltjes μ) (Ici 0) := by
  let _ := hμ.isProbabilityMeasure
  intro s₀ _hs₀
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun s ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    ⟨1, eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ ?_⟩ ?_
  · filter_upwards [hμ.ae_nonneg] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  · exact Eventually.of_forall fun x ↦
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).tendsto s₀).mono_left
        nhdsWithin_le_nhds

/-- For `μ` supported on `nonnegOrthant n`, `jointLaplace μ` is continuous on `nonnegOrthant n`. -/
theorem IsSupportedOnNonnegOrthant.continuousOn_jointLaplace {n : ℕ}
    {μ : Measure (Fin n → ℝ)} (hμ : IsSupportedOnNonnegOrthant μ) :
    ContinuousOn (jointLaplace μ) (nonnegOrthant n) := by
  let _ := hμ.isProbabilityMeasure
  intro s₀ _hs₀
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun s ↦ (Real.continuous_exp.comp
      (continuous_const.dotProduct continuous_id).neg).aestronglyMeasurable)
    ⟨1, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩ ?_
  · filter_upwards [hμ.ae_mem_nonnegOrthant] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact dotProduct_nonneg_of_mem_nonnegOrthant hs hx
  · exact Eventually.of_forall fun x ↦
      ((Real.continuous_exp.comp
        (continuous_id.dotProduct continuous_const).neg).tendsto s₀).mono_left nhdsWithin_le_nhds

/-- As `s → +∞`, `laplaceStieltjes μ s` converges to the atom mass `μ.real {0}` for any measure
`μ` supported on `[0, ∞)`. -/
theorem tendsto_laplaceStieltjes_atTop {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    Tendsto (laplaceStieltjes μ) atTop (𝓝 (μ.real {0})) := by
  let _ := hμ.isProbabilityMeasure
  have hgoal : μ.real {0} = ∫ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one]
  rw [hgoal]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun s ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    ⟨1, (eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_⟩ ?_
  · filter_upwards [hμ.ae_nonneg] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  · filter_upwards [hμ.ae_nonneg] with x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · simp only [mem_singleton_iff, hxpos.ne', not_false_eq_true, indicator_of_notMem]
      have hneg : -x < 0 := neg_lt_zero.mpr hxpos
      have hfun : (fun s : ℝ ↦ Real.exp (-s * x)) = fun s : ℝ ↦ Real.exp (s * (-x)) := by
        funext s; ring_nf
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)

/-- Along any strictly positive ray `λ • r` (`∀ j, 0 < r j`), `jointLaplace μ (λ • r)` converges
to the origin atom mass `μ.real {0}` as `λ → +∞` for any `μ` supported on `nonnegOrthant n`. -/
theorem tendsto_jointLaplace_ray_atTop {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsSupportedOnNonnegOrthant μ) {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    Tendsto (fun lam : ℝ ↦ jointLaplace μ (lam • r)) atTop (𝓝 (μ.real {0})) := by
  let _ := hμ.isProbabilityMeasure
  have hr_orth : r ∈ nonnegOrthant n := fun j ↦ (hr j).le
  have hgoal : μ.real {0} = ∫ x, ({0} : Set (Fin n → ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one]
  rw [hgoal]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun lam ↦ (Real.continuous_exp.comp
      (continuous_const.dotProduct continuous_id).neg).aestronglyMeasurable)
    ⟨1, (eventually_ge_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_⟩ ?_
  · filter_upwards [hμ.ae_mem_nonnegOrthant] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact dotProduct_nonneg_of_mem_nonnegOrthant (smul_mem_nonnegOrthant hlam hr_orth) hx
  · filter_upwards [hμ.ae_mem_nonnegOrthant] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp only [mem_singleton_iff, hx0, not_false_eq_true, indicator_of_notMem]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
      have hxj₀ : 0 < x j₀ := lt_of_le_of_ne (hx j₀) (Ne.symm hj₀)
      have hdot_pos : 0 < r ⬝ᵥ x :=
        Finset.sum_pos' (fun j _ ↦ mul_nonneg (hr j).le (hx j))
          ⟨j₀, Finset.mem_univ j₀, mul_pos (hr j₀) hxj₀⟩
      have hfun : (fun lam : ℝ ↦ Real.exp (-((lam • r) ⬝ᵥ x))) =
          fun lam : ℝ ↦ Real.exp (lam * (-(r ⬝ᵥ x))) := by
        funext lam
        rw [smul_dotProduct, smul_eq_mul, mul_neg]
      rw [hfun]
      have hneg : -(r ⬝ᵥ x) < 0 := neg_lt_zero.mpr hdot_pos
      have htend : Tendsto (fun lam : ℝ ↦ lam * (-(r ⬝ᵥ x))) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg hneg
      exact Real.tendsto_exp_atBot.comp htend

/-- **Projection Laplace bridge**: the univariate Laplace--Stieltjes transform of the linear
projection `x ↦ a ⬝ᵥ x` at `u` equals the joint Laplace transform of `μ` at `u • a`. -/
theorem laplaceStieltjes_map_dotProduct {n : ℕ} (μ : Measure (Fin n → ℝ))
    (a : Fin n → ℝ) (u : ℝ) :
    laplaceStieltjes (μ.map (fun x ↦ a ⬝ᵥ x)) u = jointLaplace μ (u • a) := by
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ a ⬝ᵥ x) :=
    (continuous_const.dotProduct continuous_id).measurable
  have hint_eq : ∫ x, Real.exp (-u * x) ∂(μ.map (fun x ↦ a ⬝ᵥ x)) =
      ∫ x, Real.exp (-u * (a ⬝ᵥ x)) ∂μ :=
    integral_map hmeas.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [laplaceStieltjes_def, hint_eq, jointLaplace_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change Real.exp (-u * (a ⬝ᵥ x)) = Real.exp (-((u • a) ⬝ᵥ x))
  rw [smul_dotProduct, smul_eq_mul, neg_mul]

private lemma ext_finiteMeasure_of_laplace_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Ici (0 : ℝ))ᶜ = 0) (hν : ν (Ici (0 : ℝ))ᶜ = 0)
    (hL : ∀ s : ℝ, 0 ≤ s → laplaceStieltjes μ s = laplaceStieltjes ν s) :
    μ = ν := by
  have hmeas_nn : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
  have hmeas_coe : Measurable (NNReal.toReal : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hmap_back : ∀ (ρ : Measure ℝ), ρ (Ici (0 : ℝ))ᶜ = 0 →
      (ρ.map Real.toNNReal).map (NNReal.toReal : ℝ≥0 → ℝ) = ρ := by
    intro ρ hρ
    rw [Measure.map_map hmeas_coe hmeas_nn]
    have hae : ((NNReal.toReal : ℝ≥0 → ℝ) ∘ Real.toNNReal : ℝ → ℝ) =ᵐ[ρ] id := by
      have hae0 : ∀ᵐ x ∂ρ, 0 ≤ x := ae_iff.mpr (by convert hρ using 2; ext x; simp)
      filter_upwards [hae0] with x hx
      exact Real.coe_toNNReal x hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hlap_nnreal : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Ici (0 : ℝ))ᶜ = 0 →
      ∀ s : ℝ, ∫ y : ℝ≥0, Real.exp (-s * (y : ℝ)) ∂(ρ.map Real.toNNReal) =
        laplaceStieltjes ρ s := by
    intro ρ _ hρ s
    have hcont : Continuous (fun y : ℝ≥0 ↦ Real.exp (-s * (y : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map hmeas_nn.aemeasurable hcont.aestronglyMeasurable, laplaceStieltjes_def]
    refine integral_congr_ae ?_
    have hae0 : ∀ᵐ x ∂ρ, 0 ≤ x := ae_iff.mpr (by convert hρ using 2; ext x; simp)
    filter_upwards [hae0] with x hx
    exact congrArg (fun t ↦ Real.exp (-s * t)) (Real.coe_toNNReal x hx)
  have heq_nnreal : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ by
      rw [hlap_nnreal μ hμ s, hlap_nnreal ν hν s, hL s hs]
  rw [← hmap_back μ hμ, ← hmap_back ν hν, heq_nnreal]

/-- **Univariate Laplace--Stieltjes determinacy on `[0, ∞)`**: two probability measures supported
on `[0, ∞)` with equal Laplace--Stieltjes transforms on `[0, ∞)` are equal. -/
theorem ext_of_laplaceStieltjes_eq {μ ν : Measure ℝ}
    (hμ : IsSupportedOnNonneg μ) (hν : IsSupportedOnNonneg ν)
    (h : ∀ s : ℝ, 0 ≤ s → laplaceStieltjes μ s = laplaceStieltjes ν s) :
    μ = ν := by
  let _ := hμ.isProbabilityMeasure
  let _ := hν.isProbabilityMeasure
  exact ext_finiteMeasure_of_laplace_eq hμ.2 hν.2 h

/-! ### 2. Hurwitz Resolvents and Transient Markov Subgenerators -/

/-- If `T` is Hurwitz stable and `0 ≤ s`, then `s • 1 - T` is invertible (`IsUnit`). -/
theorem IsHurwitzStable.isUnit_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (s • (1 : Matrix ι ι ℝ) - T) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hchar : T.charpoly.eval s = 0 := by
    rw [Matrix.eval_charpoly]
    simpa [Matrix.smul_one_eq_diagonal] using hdet
  have haeval : Polynomial.aeval (s : ℂ) T.charpoly = 0 := by
    rw [Polynomial.aeval_def]
    have hmap : T.charpoly.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ s) =
        algebraMap ℝ ℂ (T.charpoly.eval s) :=
      (Polynomial.hom_eval₂ T.charpoly (RingHom.id ℝ) (algebraMap ℝ ℂ) s).symm
    change T.charpoly.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ s) = 0
    rw [hmap, hchar, map_zero]
  have hlt : ((s : ℂ)).re < 0 := by
    rw [Matrix.isHurwitzStable_iff] at hT
    exact hT (s : ℂ) haeval
  simp only [Complex.ofReal_re] at hlt
  linarith

/-- If `T` is Hurwitz stable, then `-T` is invertible (`IsUnit (-T)`). -/
theorem IsHurwitzStable.isUnit_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) :
    IsUnit (-T) := by
  simpa using IsHurwitzStable.isUnit_smul_one_sub hT le_rfl

/-- If `T` is Hurwitz stable, then `T` is invertible (`IsUnit T`). -/
theorem IsHurwitzStable.isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) :
    IsUnit T := by
  have hneg := IsHurwitzStable.isUnit_neg hT
  simpa using hneg.neg

/-- A square real matrix `T` on `Fin m` is a **transient Markov subgenerator** if it is Metzler
(`T i j ≥ 0` for `i ≠ j`), has strictly negative diagonal entries, has nonpositive row sums
`T *ᵥ 1 ≤ 0`, and is Hurwitz stable. -/
def IsTransientSubgenerator {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  T.IsMetzler ∧ (∀ i, T i i < 0) ∧ (∀ i, (T *ᵥ 1) i ≤ 0) ∧ T.IsHurwitzStable

/-- Definitional unfolding of `IsTransientSubgenerator`. -/
theorem isTransientSubgenerator_def {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) :
    IsTransientSubgenerator T ↔
      T.IsMetzler ∧ (∀ i, T i i < 0) ∧ (∀ i, (T *ᵥ 1) i ≤ 0) ∧ T.IsHurwitzStable :=
  Iff.rfl

@[grind =]
theorem isTransientSubgenerator_iff {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} :
    IsTransientSubgenerator T ↔
      T.IsMetzler ∧ (∀ i, T i i < 0) ∧ (∀ i, (T *ᵥ 1) i ≤ 0) ∧ T.IsHurwitzStable :=
  Iff.rfl

private lemma isHurwitzStable_neg_of_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    (-A).IsHurwitzStable := by
  obtain ⟨α, N, _, _, hρ, hEq⟩ := hA
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hNmap : (-A).map (algebraMap ℝ ℂ) =
      N.map (algebraMap ℝ ℂ) - (α : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hneg : -A = N - α • (1 : Matrix ι ι ℝ) := by rw [hEq]; abel
    rw [hneg]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hNv : N.map (algebraMap ℝ ℂ) *ᵥ v = (z + (α : ℂ)) • v := by
    have h1 := hmv
    rw [hNmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h1
    rw [h1, ← add_smul]
  have hmem : z + (α : ℂ) ∈ spectrum ℂ (N.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hNv⟩
  have hle : (‖z + (α : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (z + (α : ℂ)) hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm] at hle
  have hnorm : ‖z + (α : ℂ)‖ ≤ Matrix.perronRoot N :=
    (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hle
  have hre : z.re + α ≤ ‖z + (α : ℂ)‖ := by
    simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (z + (α : ℂ))
  linarith

private lemma isNonsingularMMatrix_neg_of_metzler_rowSum_isUnit {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Matrix ι ι ℝ} (hMetz : T.IsMetzler)
    (hrow : ∀ i, (T *ᵥ 1) i ≤ 0) (hUnit : IsUnit T) :
    (-T).IsNonsingularMMatrix := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero,
      by rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one, Subsingleton.elim _ _⟩
  have hZ : (-T).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simpa using neg_nonpos.mpr (hMetz.offDiag hij)
  have hM : (-T).IsMMatrix := by
    rw [Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ ?_⟩
    have hdiag_eq : -T + ε • (1 : Matrix ι ι ℝ) = -T + Matrix.diagonal (fun _ ↦ ε) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hZε : (-T + ε • (1 : Matrix ι ι ℝ)).IsZMatrix := by
      rw [hdiag_eq]
      exact hZ.add (Matrix.isZMatrix_diagonal _)
    have hdiag_pos : ∀ i, 0 < (-T + ε • (1 : Matrix ι ι ℝ)) i i := fun i ↦ by
      have hsum : ∑ j, T i j ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hrow i
      have hsplit : T i i + ∑ j ∈ Finset.univ.erase i, T i j = ∑ j, T i j :=
        Finset.add_sum_erase Finset.univ (fun j ↦ T i j) (Finset.mem_univ i)
      have hoff_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, T i j :=
        Finset.sum_nonneg fun j hj ↦ hMetz.offDiag (Finset.ne_of_mem_erase hj).symm
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linarith
    have hdom : (-T + ε • (1 : Matrix ι ι ℝ)).IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      have hsum : ∑ j, T i j ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hrow i
      have hsplit : T i i + ∑ j ∈ Finset.univ.erase i, T i j = ∑ j, T i j :=
        Finset.add_sum_erase Finset.univ (fun j ↦ T i j) (Finset.mem_univ i)
      have hoff_eq : (-T + ε • (1 : Matrix ι ι ℝ)).offDiagRowSum i =
          ∑ j ∈ Finset.univ.erase i, T i j := by
        rw [Matrix.offDiagRowSum_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hji, smul_zero, add_zero, Real.norm_eq_abs, abs_neg]
        exact abs_of_nonneg (hMetz.offDiag hji)
      rw [hoff_eq, Real.norm_of_nonneg (hdiag_pos i).le]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linarith
    exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hZε, Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag_pos⟩
  obtain ⟨α, N, hα, hN, hρ, hEq⟩ := hM
  refine ⟨α, N, hα, hN, lt_of_le_of_ne hρ ?_, hEq⟩
  rintro rfl
  obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
  have hρeq : Matrix.perronRoot N = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hTv : (-T) *ᵥ v = 0 := by
    rw [hEq, hρeq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_self]
  have hUnit_neg : IsUnit (-T) := hUnit.neg
  have hdet_ne : (-T).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit_neg)
  exact hvne (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hTv)

/-- Equivalence between `IsTransientSubgenerator T` and nonsingularity of `T` for Metzler matrices
with nonpositive row sums. -/
theorem isTransientSubgenerator_iff_isUnit {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} :
    IsTransientSubgenerator T ↔ T.IsMetzler ∧ (∀ i, (T *ᵥ 1) i ≤ 0) ∧ IsUnit T := by
  constructor
  · rintro ⟨hMetz, _, hrow, hHurw⟩
    exact ⟨hMetz, hrow, IsHurwitzStable.isUnit hHurw⟩
  · rintro ⟨hMetz, hrow, hUnit⟩
    have hM := isNonsingularMMatrix_neg_of_metzler_rowSum_isUnit hMetz hrow hUnit
    refine ⟨hMetz, fun i ↦ ?_, hrow, ?_⟩
    · have hpos := hM.isPMatrix.diag_pos i
      simpa using hpos
    · simpa using isHurwitzStable_neg_of_isNonsingularMMatrix hM

/-- Equivalence between `IsTransientSubgenerator T` and `(-T)` being a nonsingular M-matrix with
`T *ᵥ 1 ≤ 0`. -/
theorem isTransientSubgenerator_iff_isNonsingularMMatrix {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} :
    IsTransientSubgenerator T ↔ (∀ i, (T *ᵥ 1) i ≤ 0) ∧ (-T).IsNonsingularMMatrix := by
  rw [isTransientSubgenerator_iff_isUnit]
  constructor
  · rintro ⟨hMetz, hrow, hUnit⟩
    exact ⟨hrow, isNonsingularMMatrix_neg_of_metzler_rowSum_isUnit hMetz hrow hUnit⟩
  · rintro ⟨hrow, hM⟩
    refine ⟨?_, hrow, by simpa using hM.isUnit.neg⟩
    intro i j hij
    have hle := hM.isZMatrix.offDiag_nonpos hij
    simp only [Matrix.neg_apply] at hle
    linarith

/-- Extract `(-T).IsNonsingularMMatrix` from `IsTransientSubgenerator T`. -/
theorem IsTransientSubgenerator.isNonsingularMMatrix_neg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) : (-T).IsNonsingularMMatrix :=
  (isTransientSubgenerator_iff_isNonsingularMMatrix.mp hT).2

/-- Extract `IsUnit T` from `IsTransientSubgenerator T`. -/
theorem IsTransientSubgenerator.isUnit {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) : IsUnit T :=
  (isTransientSubgenerator_iff_isUnit.mp hT).2.2

/-- Extract `IsUnit (-T)` from `IsTransientSubgenerator T`. -/
theorem IsTransientSubgenerator.isUnit_neg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) : IsUnit (-T) :=
  IsHurwitzStable.isUnit_neg hT.2.2.2

/-- For a transient subgenerator `T` and `0 ≤ s`, `s • 1 - T` is invertible (`IsUnit`). -/
theorem IsTransientSubgenerator.isUnit_sub_of_nonneg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T) :=
  IsHurwitzStable.isUnit_smul_one_sub hT.2.2.2 hs

/-- The inverse of any nonsingular M-matrix is entrywise nonnegative. -/
theorem isEntrywiseNonneg_inv_of_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    (A⁻¹).IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
  intro i j
  exact Matrix.inv_smul_one_sub_nonneg_of_perronRoot_lt (fun r c ↦ hN.apply r c) hρ i j

/-- For any transient subgenerator `T`, the Green potential matrix `(-T)⁻¹` is entrywise
nonnegative. -/
theorem IsTransientSubgenerator.neg_inv_isEntrywiseNonneg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) :
    ((-T)⁻¹).IsEntrywiseNonneg :=
  isEntrywiseNonneg_inv_of_isNonsingularMMatrix hT.isNonsingularMMatrix_neg

/-- For any transient subgenerator `T` and `0 ≤ s`, the resolvent `(s • 1 - T)⁻¹` is entrywise
nonnegative. -/
theorem IsTransientSubgenerator.resolvent_isEntrywiseNonneg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) {s : ℝ} (hs : 0 ≤ s) :
    ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹).IsEntrywiseNonneg := by
  have hEq : s • (1 : Matrix (Fin m) (Fin m) ℝ) - T = -T + Matrix.diagonal (fun _ ↦ s) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  rw [hEq]
  exact isEntrywiseNonneg_inv_of_isNonsingularMMatrix
    (hT.isNonsingularMMatrix_neg.add_diagonal fun _ ↦ hs)

/-- For any Hurwitz-stable matrix `T`, `(-T)⁻¹ *ᵥ (-(T *ᵥ 1)) = 1`. -/
theorem IsHurwitzStable.neg_inv_mulVec_neg_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable) :
    (-T)⁻¹ *ᵥ (-(T *ᵥ 1)) = 1 := by
  have hneg : -(T *ᵥ (1 : ι → ℝ)) = (-T) *ᵥ 1 := (Matrix.neg_mulVec 1 T).symm
  have hunit : IsUnit (-T) := IsHurwitzStable.isUnit_neg hT
  have hdet : IsUnit (-T).det := (Matrix.isUnit_iff_isUnit_det (-T)).mp hunit
  rw [hneg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- For any transient subgenerator `T`, `(-T)⁻¹ *ᵥ (-(T *ᵥ 1)) = 1`. -/
theorem IsTransientSubgenerator.neg_inv_mulVec_neg_mulVec_one {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : IsTransientSubgenerator T) :
    (-T)⁻¹ *ᵥ (-(T *ᵥ 1)) = 1 :=
  IsHurwitzStable.neg_inv_mulVec_neg_mulVec_one hT.2.2.2

/-! ### 3. Univariate Matrix-Exponential and Phase-Type Distributions -/

/-- A probability measure `μ` on `ℝ` belongs to the **matrix-exponential** ($\mathrm{ME}$) class if
it is supported on `[0, ∞)` and admits an `m`-dimensional Hurwitz-stable matrix representation
`(α, T, t)` (`m ≥ 1`) with `0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)` and
`laplaceStieltjes μ s = (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ t)` for all `s ≥ 0`. -/
def IsMatrixExponential (μ : Measure ℝ) : Prop :=
  IsSupportedOnNonneg μ ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ),
      T.IsHurwitzStable ∧ 0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) ∧
        ∀ s : ℝ, 0 ≤ s →
          laplaceStieltjes μ s =
            (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ t)

/-- Definitional unfolding of `IsMatrixExponential`. -/
theorem isMatrixExponential_def (μ : Measure ℝ) :
    IsMatrixExponential μ ↔
      IsSupportedOnNonneg μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ),
          T.IsHurwitzStable ∧ 0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) ∧
            ∀ s : ℝ, 0 ≤ s →
              laplaceStieltjes μ s =
                (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ t) :=
  Iff.rfl

@[grind =]
theorem isMatrixExponential_iff {μ : Measure ℝ} :
    IsMatrixExponential μ ↔
      IsSupportedOnNonneg μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ),
          T.IsHurwitzStable ∧ 0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) ∧
            ∀ s : ℝ, 0 ≤ s →
              laplaceStieltjes μ s =
                (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ t) :=
  Iff.rfl

/-- The set $\mathrm{ME}$ of univariate matrix-exponential probability measures on `ℝ`. -/
def meClass : Set (Measure ℝ) :=
  {μ | IsMatrixExponential μ}

/-- Definitional unfolding of `meClass`. -/
theorem meClass_def : meClass = {μ | IsMatrixExponential μ} :=
  rfl

@[simp, grind =]
theorem mem_meClass_iff {μ : Measure ℝ} : μ ∈ meClass ↔ IsMatrixExponential μ :=
  Iff.rfl

/-- Extract `IsSupportedOnNonneg μ` from `IsMatrixExponential μ`. -/
theorem IsMatrixExponential.isSupportedOnNonneg {μ : Measure ℝ} (hμ : IsMatrixExponential μ) :
    IsSupportedOnNonneg μ :=
  hμ.1

private lemma continuous_inv_at_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    ContinuousAt (fun B : Matrix ι ι ℝ ↦ B⁻¹) A := by
  have hfn : (fun B : Matrix ι ι ℝ ↦ B⁻¹) = fun B ↦ B.det⁻¹ • B.adjugate := by
    funext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hdet_cont : ContinuousAt (fun B : Matrix ι ι ℝ ↦ B.det⁻¹) A := by
    have h0 : Continuous (fun B : Matrix ι ι ℝ ↦ B.det) :=
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).matrix_det
    exact h0.continuousAt.inv₀ hdet_ne
  have hadj_cont : Continuous (fun B : Matrix ι ι ℝ ↦ B.adjugate) :=
    (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).matrix_adjugate
  exact hdet_cont.smul hadj_cont.continuousAt

private lemma tendsto_resolvent_atTop_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} :
    Tendsto (fun s : ℝ ↦ (s • (1 : Matrix ι ι ℝ) - T)⁻¹) atTop (𝓝 0) := by
  have h1 : ContinuousAt (fun U : Matrix ι ι ℝ ↦ (1 - U)⁻¹) 0 := by
    have hinv := continuous_inv_at_unit (A := (1 : Matrix ι ι ℝ)) isUnit_one
    have hsub : Continuous (fun U : Matrix ι ι ℝ ↦ (1 : Matrix ι ι ℝ) - U) :=
      continuous_const.sub continuous_id
    have hsub0 : ContinuousAt (fun U : Matrix ι ι ℝ ↦ (1 : Matrix ι ι ℝ) - U) 0 := hsub.continuousAt
    exact ContinuousAt.comp (g := fun B : Matrix ι ι ℝ ↦ B⁻¹)
      (f := fun U : Matrix ι ι ℝ ↦ (1 : Matrix ι ι ℝ) - U) (by simpa using hinv) hsub0
  have hlim0 : Tendsto (fun s : ℝ ↦ (s⁻¹) • T) atTop (𝓝 (0 : Matrix ι ι ℝ)) := by
    have h0 : (0 : ℝ) • T = 0 := zero_smul ℝ T
    rw [← h0]
    exact tendsto_inv_atTop_zero.smul_const T
  have hlim1 : Tendsto (fun s : ℝ ↦ (1 - (s⁻¹) • T)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
    h1.tendsto.comp hlim0
  have hlim2 : Tendsto (fun s : ℝ ↦ s⁻¹ • (1 - (s⁻¹) • T)⁻¹) atTop (𝓝 ((0 : ℝ) • (1 - 0)⁻¹)) :=
    tendsto_inv_atTop_zero.smul hlim1
  rw [zero_smul] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : s ≠ 0 := hs.ne'
  have hsplit : s • (1 : Matrix ι ι ℝ) - T = s • (1 - s⁻¹ • T) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  rw [hsplit]
  by_cases hdet : IsUnit (1 - s⁻¹ • T).det
  · let _ : Invertible s := invertibleOfNonzero hs0
    have hinv := Matrix.inv_smul (A := (1 : Matrix ι ι ℝ) - s⁻¹ • T) s hdet
    change s⁻¹ • (1 - s⁻¹ • T)⁻¹ = (s • (1 - s⁻¹ • T))⁻¹
    rw [hinv]
    rfl
  · have hdet' : ¬ IsUnit (s • (1 - s⁻¹ • T)).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hdet
    have hns1 : (1 - s⁻¹ • T)⁻¹ = 0 := by
      rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
    have hns2 : (s • (1 - s⁻¹ • T))⁻¹ = 0 := by
      rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet', zero_smul]
    rw [hns1, hns2, smul_zero]

/-- Matrix-exponential state trajectory `x ↦ exp(x T) *ᵥ t`. -/
def matrixExpVec {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (x : ℝ) (t : Fin m → ℝ) :
    Fin m → ℝ :=
  NormedSpace.exp (x • LinearMap.toContinuousLinearMap T.mulVecLin) t

/-- Definitional unfolding of `matrixExpVec`. -/
theorem matrixExpVec_def {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (x : ℝ) (t : Fin m → ℝ) :
    matrixExpVec T x t = NormedSpace.exp (x • LinearMap.toContinuousLinearMap T.mulVecLin) t :=
  rfl

/-- Univariate matrix-exponential density `x ↦ α ⬝ᵥ (exp(x T) *ᵥ t)`. -/
def meDensity {m : ℕ} (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (x : ℝ) : ℝ :=
  α ⬝ᵥ matrixExpVec T x t

/-- Definitional unfolding of `meDensity`. -/
theorem meDensity_def {m : ℕ} (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (x : ℝ) :
    meDensity α T t x = α ⬝ᵥ matrixExpVec T x t :=
  rfl

@[simp]
theorem matrixExpVec_zero {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ) :
    matrixExpVec T 0 t = t := by
  simp [matrixExpVec_def]

private lemma hasDerivAt_matrixExpVec {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ matrixExpVec T u t) (T *ᵥ matrixExpVec T x t) x := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap T.mulVecLin
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L)) (L * NormedSpace.exp (x • L)) x :=
    hasDerivAt_exp_smul_const' L x
  simpa [matrixExpVec_def, L, ContinuousLinearMap.mul_def] using
    hexp.clm_apply (hasDerivAt_const x t)

private lemma continuous_matrixExpVec {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ) :
    Continuous (fun x : ℝ ↦ matrixExpVec T x t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_matrixExpVec T t x).continuousAt

private lemma continuous_meDensity {m : ℕ} (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (t : Fin m → ℝ) :
    Continuous (meDensity α T t) :=
  continuous_const.dotProduct (continuous_matrixExpVec T t)

private lemma exists_exp_decay_meDensity {m : ℕ} (α : Fin m → ℝ) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHurwitzStable) (t : Fin m → ℝ) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ ∀ x : ℝ, 0 ≤ x →
      ‖meDensity α T t x‖ ≤ C * Real.exp (-lam * x) := by
  obtain ⟨K, lam, hK, hlam, hdec⟩ := hT.exists_exp_decay
  refine ⟨(∑ i, |α i|) * (K * ‖t‖) + 1, lam, by positivity, hlam, fun x hx ↦ ?_⟩
  have hvec : ‖matrixExpVec T x t‖ ≤ K * Real.exp (-lam * x) * ‖t‖ := by
    simpa using hdec x hx (fun u ↦ matrixExpVec T u t) (hasDerivAt_matrixExpVec T t)
  have hdot : |α ⬝ᵥ matrixExpVec T x t| ≤ (∑ i, |α i|) * ‖matrixExpVec T x t‖ := by
    rw [dotProduct]
    calc |∑ i, α i * matrixExpVec T x t i|
        ≤ ∑ i, |α i * matrixExpVec T x t i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |α i| * |matrixExpVec T x t i| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i, |α i| * ‖matrixExpVec T x t‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (matrixExpVec T x t) i
      _ = (∑ i, |α i|) * ‖matrixExpVec T x t‖ := (Finset.sum_mul _ _ _).symm
  have h1 : ‖meDensity α T t x‖ ≤ ((∑ i, |α i|) * (K * ‖t‖)) * Real.exp (-lam * x) := by
    rw [meDensity_def, Real.norm_eq_abs]
    calc |α ⬝ᵥ matrixExpVec T x t| ≤ (∑ i, |α i|) * ‖matrixExpVec T x t‖ := hdot
      _ ≤ (∑ i, |α i|) * (K * Real.exp (-lam * x) * ‖t‖) :=
          mul_le_mul_of_nonneg_left hvec (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = ((∑ i, |α i|) * (K * ‖t‖)) * Real.exp (-lam * x) := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private lemma integral_Ioi_exp_neg_mul_meDensity {m : ℕ} (α : Fin m → ℝ)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHurwitzStable) (t : Fin m → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * meDensity α T t x) (Ioi 0) ∧
      ∫ x in Ioi 0, Real.exp (-s * x) * meDensity α T t x =
        α ⬝ᵥ ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ *ᵥ t) := by
  obtain ⟨K, lam, hK, hlam, hdec⟩ := hT.exists_exp_decay
  let F : ℝ → Fin m → ℝ := fun x ↦ Real.exp (-s * x) • matrixExpVec T x t
  let A : Matrix (Fin m) (Fin m) ℝ := T - s • (1 : Matrix (Fin m) (Fin m) ℝ)
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (L (F x)) x := fun x ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * x)) x := by
      have h0 := ((hasDerivAt_id x).const_mul (-s)).exp
      simpa [mul_comm] using h0
    convert hexp.smul (hasDerivAt_matrixExpVec T t x) using 1
    ext i
    simp [F, L, A, smul_eq_mul]
    ring
  have hF_norm : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ (K * ‖t‖) * Real.exp (-lam * x) := fun x hx ↦ by
    have hvec : ‖matrixExpVec T x t‖ ≤ K * Real.exp (-lam * x) * ‖t‖ := by
      simpa using hdec x hx (fun u ↦ matrixExpVec T u t) (hasDerivAt_matrixExpVec T t)
    have hexp_le : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖F x‖ = Real.exp (-s * x) * ‖matrixExpVec T x t‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ 1 * (K * Real.exp (-lam * x) * ‖t‖) :=
          mul_le_mul hexp_le hvec (norm_nonneg _) zero_le_one
      _ = (K * ‖t‖) * Real.exp (-lam * x) := by ring
  have hF_int : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hlam).const_mul (K * ‖t‖))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_matrixExpVec T t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK.le (norm_nonneg t))
      (Real.exp_pos _).le)] using hF_norm x (le_of_lt hx)
  have hLF_int : IntegrableOn (fun x ↦ L (F x)) (Ioi 0) := L.integrable_comp hF_int
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (K * ‖t‖) * Real.exp (-lam * x))
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hF_norm x hx) ?_
    have hneg : -lam < 0 := neg_lt_zero.mpr hlam
    have harg : Tendsto (fun x : ℝ ↦ -lam * x) atTop atBot := by
      have h0 : Tendsto (fun x : ℝ ↦ x * (-lam)) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg hneg
      simpa [mul_comm] using h0
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (K * ‖t‖)
  have hftc : ∫ x in Ioi 0, L (F x) = -t := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF_deriv x) hLF_int hF_tend
    simpa [F] using h
  have hcomm : L (∫ x in Ioi 0, F x) = -t := by
    rw [← L.integral_comp_comm hF_int, hftc]
  have hsys : (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T) *ᵥ (∫ x in Ioi 0, F x) = t := by
    have hnegL : L (∫ x in Ioi 0, F x) =
        -((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T) *ᵥ (∫ x in Ioi 0, F x)) := by
      change (T - s • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (∫ x in Ioi 0, F x) = _
      rw [show T - s • (1 : Matrix (Fin m) (Fin m) ℝ) = -(s • 1 - T) by abel, Matrix.neg_mulVec]
    rw [hnegL] at hcomm
    exact neg_inj.mp hcomm
  have hunit := IsHurwitzStable.isUnit_smul_one_sub hT hs
  have hdet : IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hint_F : ∫ x in Ioi 0, F x = (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ *ᵥ t := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  let αL : (Fin m → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ α ⬝ᵥ v
      map_add' := dotProduct_add α
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hα_int : IntegrableOn (fun x ↦ Real.exp (-s * x) * meDensity α T t x) (Ioi 0) := by
    have h0 : IntegrableOn (fun x ↦ αL (F x)) (Ioi 0) := αL.integrable_comp hF_int
    refine h0.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [αL, F, meDensity_def, smul_eq_mul]
  refine ⟨hα_int, ?_⟩
  have hα_eq : ∫ x in Ioi 0, Real.exp (-s * x) * meDensity α T t x =
      αL (∫ x in Ioi 0, F x) := by
    rw [← αL.integral_comp_comm hF_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [αL, F, meDensity_def, smul_eq_mul]
  rw [hα_eq, hint_F]
  rfl

private lemma measure_eq_dirac_add_restrict_Ioi {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    μ = ENNReal.ofReal (μ.real {0}) • Measure.dirac 0 + μ.restrict (Ioi 0) := by
  let _ := hμ.isProbabilityMeasure
  ext s hs
  have hunion : ({0} : Set ℝ) ∪ Ioi 0 = Ici 0 := by ext x; simp [le_iff_lt_or_eq, or_comm]
  have h0 : μ (s ∩ (Ici 0)ᶜ) = 0 := measure_mono_null Set.inter_subset_right hμ.2
  have hsplit : s = (s ∩ Ici 0) ∪ (s ∩ (Ici 0)ᶜ) := (Set.inter_union_compl s (Ici 0)).symm
  have hsplit2 : s ∩ Ici 0 = (s ∩ {0}) ∪ (s ∩ Ioi 0) := by
    rw [← hunion, Set.inter_union_distrib_left]
  have hdisj1 : Disjoint (s ∩ Ici 0) (s ∩ (Ici 0)ᶜ) :=
    Set.disjoint_left.mpr fun _ ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ hx2 hx1
  have hdisj2 : Disjoint (s ∩ {0}) (s ∩ Ioi 0) :=
    Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ (ne_of_gt hx2) (Set.mem_singleton_iff.mp hx1)
  have hmeas0 : ENNReal.ofReal (μ.real {0}) = μ {0} := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {0})]
  have hμs : μ s = μ (s ∩ {0}) + μ (s ∩ Ioi 0) := by
    calc μ s = μ ((s ∩ Ici 0) ∪ (s ∩ (Ici 0)ᶜ)) := by rw [← hsplit]
      _ = μ (s ∩ Ici 0) + μ (s ∩ (Ici 0)ᶜ) :=
          measure_union hdisj1 (hs.inter measurableSet_Ici.compl)
      _ = μ ((s ∩ {0}) ∪ (s ∩ Ioi 0)) := by rw [h0, add_zero, hsplit2]
      _ = μ (s ∩ {0}) + μ (s ∩ Ioi 0) := measure_union hdisj2 (hs.inter measurableSet_Ioi)
  rw [hμs, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Measure.restrict_apply hs, hmeas0]
  by_cases h0s : 0 ∈ s
  · have hs0 : s ∩ {0} = {0} := by ext x; simp [h0s]
    rw [hs0, Set.indicator_of_mem h0s, Pi.one_apply, mul_one]
  · have hs0 : s ∩ {0} = ∅ := by ext x; simp [h0s]
    rw [hs0, measure_empty, zero_add, Set.indicator_of_notMem h0s, mul_zero, zero_add]

/-- **Density/atom decomposition of univariate $\mathrm{ME}$ distributions**: every `μ ∈ meClass`
admits a Hurwitz-stable representation `(α, T, t)` (`m ≥ 1`) whose density `x ↦ meDensity α T t x`
is nonnegative on `[0, ∞)` and satisfies the Dirac-plus-density decomposition
`μ = ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0 +`
`(volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (meDensity α T t x))`. -/
theorem IsMatrixExponential.eq_dirac_add_withDensity {μ : Measure ℝ} (hμ : IsMatrixExponential μ) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ),
      T.IsHurwitzStable ∧ 0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) ∧
        (∀ x : ℝ, 0 ≤ x → 0 ≤ meDensity α T t x) ∧
        μ = ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0 +
          (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (meDensity α T t x)) := by
  obtain ⟨hsupp, m, hm, α, T, t, hT, hp0, hL⟩ := hμ
  let _ := hsupp.isProbabilityMeasure
  have hlim_rep : Tendsto (laplaceStieltjes μ) atTop (𝓝 (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t))) := by
    have hcont : Continuous (fun U : Matrix (Fin m) (Fin m) ℝ ↦
        (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ (U *ᵥ t)) :=
      continuous_const.add (continuous_const.dotProduct
        ((continuous_matrix fun i j ↦ continuous_apply_apply i j).matrix_mulVec continuous_const))
    have hdot := (hcont.tendsto 0).comp (tendsto_resolvent_atTop_zero (T := T))
    simp only [Function.comp_def, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hdot
    exact hdot.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hL s hs).symm)
  have hμ0 : μ.real {0} = 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) :=
    tendsto_nhds_unique (tendsto_laplaceStieltjes_atTop hsupp) hlim_rep
  have hdec := measure_eq_dirac_add_restrict_Ioi hsupp
  let g : ℝ → ℝ := meDensity α T t
  let gpos : ℝ → ℝ := fun x ↦ max (g x) 0
  let gneg : ℝ → ℝ := fun x ↦ max ((-g) x) 0
  have hg_cont : Continuous g := continuous_meDensity α T t
  have hgpos_nn : ∀ x, 0 ≤ gpos x := fun x ↦ le_max_right _ _
  have hgneg_nn : ∀ x, 0 ≤ gneg x := fun x ↦ le_max_right _ _
  have hg_int0 : IntegrableOn g (Ioi 0) := by
    simpa using (integral_Ioi_exp_neg_mul_meDensity α hT t le_rfl).1
  have hgpos_int : IntegrableOn gpos (Ioi 0) := by
    refine Integrable.mono' hg_int0.abs (hg_cont.max continuous_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hgpos_nn x)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgneg_int : IntegrableOn gneg (Ioi 0) := by
    refine Integrable.mono' hg_int0.abs (hg_cont.neg.max continuous_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hgneg_nn x)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let ρpos : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (gpos x))
  let ρneg : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (gneg x))
  have _ : IsFiniteMeasure ρpos :=
    ⟨by dsimp only [ρpos]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hgpos_int.2
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgpos_nn x)]⟩
  have _ : IsFiniteMeasure ρneg :=
    ⟨by dsimp only [ρneg]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hgneg_int.2
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgneg_nn x)]⟩
  have hν1_supp : (μ.restrict (Ioi 0) + ρneg) (Ici (0 : ℝ))ᶜ = 0 := by
    have hsub : (Ici (0 : ℝ))ᶜ ∩ Ioi 0 = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩
    rw [add_apply, Measure.restrict_apply measurableSet_Ici.compl,
      measure_mono_null Set.inter_subset_left hsupp.2, zero_add]
    dsimp only [ρneg]
    rw [withDensity_apply _ measurableSet_Ici.compl,
      Measure.restrict_restrict measurableSet_Ici.compl, hsub, Measure.restrict_empty,
      lintegral_zero_measure]
  have hν2_supp : ρpos (Ici (0 : ℝ))ᶜ = 0 := by
    dsimp only [ρpos]
    rw [withDensity_apply _ measurableSet_Ici.compl,
      Measure.restrict_restrict measurableSet_Ici.compl]
    have hsub : (Ici (0 : ℝ))ᶜ ∩ Ioi 0 = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩
    rw [hsub, Measure.restrict_empty, lintegral_zero_measure]
  have hIoi_lap : ∀ s : ℝ, 0 ≤ s →
      ∫ x in Ioi 0, Real.exp (-s * x) ∂μ = ∫ x in Ioi 0, Real.exp (-s * x) * g x := by
    intro s hs
    have hint_all : Integrable (fun x ↦ Real.exp (-s * x)) μ := hsupp.integrable_exp_neg_mul hs
    have hle_dir : ENNReal.ofReal (μ.real {0}) • Measure.dirac 0 ≤ μ := by
      conv_rhs => rw [hdec]
      exact Measure.le_add_right le_rfl
    have hsplit_int : ∫ x, Real.exp (-s * x) ∂μ =
        μ.real {0} + ∫ x in Ioi 0, Real.exp (-s * x) ∂μ := by
      have hint_dir : Integrable (fun x ↦ Real.exp (-s * x))
          (ENNReal.ofReal (μ.real {0}) • Measure.dirac 0) :=
        hint_all.mono_measure hle_dir
      have hint_ioi : Integrable (fun x ↦ Real.exp (-s * x)) (μ.restrict (Ioi 0)) :=
        hint_all.mono_measure Measure.restrict_le_self
      conv_lhs => rw [hdec]
      rw [integral_add_measure hint_dir hint_ioi, integral_smul_measure, integral_dirac,
        mul_zero, Real.exp_zero, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal measureReal_nonneg]
    have hres := (integral_Ioi_exp_neg_mul_meDensity α hT t hs).2
    have h1 := hL s hs
    rw [laplaceStieltjes_def, hsplit_int, hμ0] at h1
    linarith
  have hν_eq : μ.restrict (Ioi 0) + ρneg = ρpos := by
    refine ext_finiteMeasure_of_laplace_eq hν1_supp hν2_supp fun s hs ↦ ?_
    have hint1 : Integrable (fun x ↦ Real.exp (-s * x)) (μ.restrict (Ioi 0)) :=
      (hsupp.integrable_exp_neg_mul hs).mono_measure Measure.restrict_le_self
    have hint2 : Integrable (fun x ↦ Real.exp (-s * x)) ρneg := by
      dsimp only [ρneg, gneg]
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
        (hg_cont.neg.max continuous_const).aemeasurable (ae_of_all _ hgneg_nn)]
      refine Integrable.mono' hgneg_int
        ((hg_cont.neg.max continuous_const).smul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (hgneg_nn x),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (hgneg_nn x) (Real.exp_le_one_iff.mpr (by nlinarith [hx.out]))
    rw [laplaceStieltjes_def, laplaceStieltjes_def, integral_add_measure hint1 hint2]
    dsimp only [ρneg, ρpos, gneg, gpos]
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (hg_cont.neg.max continuous_const).aemeasurable (ae_of_all _ hgneg_nn)]
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (hg_cont.max continuous_const).aemeasurable (ae_of_all _ hgpos_nn)]
    rw [hIoi_lap s hs]
    have hint_g : IntegrableOn (fun x ↦ Real.exp (-s * x) * g x) (Ioi 0) :=
      (integral_Ioi_exp_neg_mul_meDensity α hT t hs).1
    have hint_gneg : IntegrableOn (fun x ↦ max ((-g) x) 0 • Real.exp (-s * x)) (Ioi 0) := by
      refine Integrable.mono' hgneg_int
        ((hg_cont.neg.max continuous_const).smul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (hgneg_nn x),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (hgneg_nn x) (Real.exp_le_one_iff.mpr (by nlinarith [hx.out]))
    rw [← integral_add hint_g hint_gneg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, Pi.neg_apply]
    rcases le_total 0 (g x) with hgx | hgx
    · rw [max_eq_left hgx, max_eq_right (neg_nonpos.mpr hgx)]; ring
    · rw [max_eq_right hgx, max_eq_left (neg_nonneg.mpr hgx)]; ring
  have hg_nonneg_pos : ∀ x : ℝ, 0 < x → 0 ≤ g x := by
    intro x₀ hx₀
    by_contra! hlt
    have hopen : IsOpen ((g ⁻¹' Iio (g x₀ / 2)) ∩ Ioi 0) :=
      (isOpen_Iio.preimage hg_cont).inter isOpen_Ioi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨by simp; linarith, hx₀⟩
    let a : ℝ := x₀ - ε / 2
    let b : ℝ := x₀ + ε / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hsub : Ioo a b ⊆ (g ⁻¹' Iio (g x₀ / 2)) ∩ Ioi 0 := fun y hy ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [a, b] at hy
      constructor <;> linarith [hy.1, hy.2])
    have hρpos_zero : ρpos (Ioo a b) = 0 := by
      dsimp only [ρpos]
      rw [withDensity_apply _ measurableSet_Ioo]
      refine setLIntegral_eq_zero measurableSet_Ioo fun y hy ↦ ?_
      have hy_neg : g y < 0 := lt_trans (hsub hy).1 (by linarith)
      simp [gpos, hy_neg.le]
    have hρneg_pos : 0 < ρneg (Ioo a b) := by
      dsimp only [ρneg, gneg]
      rw [withDensity_apply _ measurableSet_Ioo]
      have hsub_Ioi : Ioo a b ⊆ Ioi 0 := fun y hy ↦ (hsub hy).2
      rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Ioi]
      have hlb : 0 < ENNReal.ofReal (-g x₀ / 2) * volume (Ioo a b) := by
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ?_
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      refine lt_of_lt_of_le hlb ?_
      calc ENNReal.ofReal (-g x₀ / 2) * volume (Ioo a b)
          = ∫⁻ _ in Ioo a b, ENNReal.ofReal (-g x₀ / 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Ioo a b, ENNReal.ofReal (max ((-g) y) 0) := by
              refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
              have hy_lt : g y < g x₀ / 2 := (hsub hy).1
              exact le_max_of_le_left (by simp only [Pi.neg_apply]; linarith)
    have hcontra := congrArg (fun m : Measure ℝ ↦ m (Ioo a b)) hν_eq
    rw [add_apply, hρpos_zero] at hcontra
    exact hρneg_pos.ne' (nonpos_iff_eq_zero.mp (hcontra ▸ le_add_self))
  have hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have htend : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg_cont.continuousAt.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ hg_nonneg_pos y hy)
    · exact hg_nonneg_pos x hxpos
  have hρneg_zero : ρneg = 0 := by
    ext s hs
    dsimp only [ρneg]
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, FunLike.coe_zero, Pi.zero_apply]
    refine setLIntegral_eq_zero (hs.inter measurableSet_Ioi) fun x hx ↦ ?_
    simp [gneg, hg_nonneg_pos x hx.2]
  have hρpos_eq : ρpos = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [gpos, hg_nonneg_pos x hx]
  refine ⟨m, hm, α, T, t, hT, hp0, hg_nonneg, ?_⟩
  rw [hdec, hμ0, ← hρpos_eq, ← hν_eq, hρneg_zero, add_zero]

/-- **Converse density/atom characterization of univariate $\mathrm{ME}$**: a probability measure
composed of a nonnegative atom at `0` and `meDensity α T t` on `(0, ∞)` for Hurwitz-stable `T`
belongs to `meClass`. -/
theorem isMatrixExponential_of_hurwitz_nonneg_density {m : ℕ} (hm : 1 ≤ m) (α : Fin m → ℝ)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHurwitzStable) (t : Fin m → ℝ)
    (hp0 : 0 ≤ 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) (hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ meDensity α T t x)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0 +
      (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (meDensity α T t x))) :
    IsMatrixExponential μ := by
  have hsupp : IsSupportedOnNonneg μ := by
    refine ⟨‹_›, ?_⟩
    have hdisj : (Ici (0 : ℝ))ᶜ ∩ Ioi 0 = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩
    rw [hμ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici.compl,
      withDensity_apply _ measurableSet_Ici.compl,
      Measure.restrict_restrict measurableSet_Ici.compl, hdisj]
    simp
  refine ⟨hsupp, m, hm, α, T, t, hT, hp0, fun s hs ↦ ?_⟩
  have hint_all : Integrable (fun x ↦ Real.exp (-s * x)) μ := hsupp.integrable_exp_neg_mul hs
  have hle1 : ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0 ≤ μ := by
    conv_rhs => rw [hμ]
    exact Measure.le_add_right le_rfl
  have hle2 : (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (meDensity α T t x)) ≤
      μ := by
    conv_rhs => rw [hμ]
    exact Measure.le_add_left le_rfl
  have hint1 : Integrable (fun x ↦ Real.exp (-s * x))
      (ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0) :=
    hint_all.mono_measure hle1
  have hint2 : Integrable (fun x ↦ Real.exp (-s * x))
      ((volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (meDensity α T t x))) :=
    hint_all.mono_measure hle2
  rw [laplaceStieltjes_def, hμ, integral_add_measure hint1 hint2]
  have hdirac :
      ∫ x, Real.exp (-s * x) ∂(ENNReal.ofReal (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) • Measure.dirac 0) =
        1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) := by
    rw [integral_smul_measure, integral_dirac, mul_zero, Real.exp_zero, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal hp0]
  have hdens : ∫ x, Real.exp (-s * x) ∂((volume.restrict (Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (meDensity α T t x))) =
      α ⬝ᵥ ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ *ᵥ t) := by
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (continuous_meDensity α T t).aemeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hg x (le_of_lt hx))]
    simpa [smul_eq_mul, mul_comm] using (integral_Ioi_exp_neg_mul_meDensity α hT t hs).2
  rw [hdirac, hdens]

/-- Every univariate $\mathrm{ME}$ distribution has a finite positive exponential moment
`∫ exp (θ * x) ∂μ < ∞` for some `θ > 0`. -/
theorem IsMatrixExponential.exists_pos_integrable_exp {μ : Measure ℝ}
    (hμ : IsMatrixExponential μ) :
    ∃ θ : ℝ, 0 < θ ∧ Integrable (fun x ↦ Real.exp (θ * x)) μ := by
  obtain ⟨m, _, α, T, t, hT, hp0, hg, hdecomp⟩ := hμ.eq_dirac_add_withDensity
  obtain ⟨C, lam, hC, hlam, hbound⟩ := exists_exp_decay_meDensity α hT t
  refine ⟨lam / 2, half_pos hlam, ?_⟩
  rw [hdecomp]
  refine Integrable.add_measure ?_ ?_
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_lt_top.ne
    exact integrable_dirac (by norm_num)
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (continuous_meDensity α T t).aemeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hg x (le_of_lt hx))]
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (half_pos hlam)).const_mul C) ?_ ?_
    · exact ((continuous_meDensity α T t).smul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hnx := hbound x (le_of_lt hx)
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖meDensity α T t x‖ * Real.exp (lam / 2 * x)
          ≤ (C * Real.exp (-lam * x)) * Real.exp (lam / 2 * x) :=
            mul_le_mul_of_nonneg_right hnx (Real.exp_pos _).le
        _ = C * Real.exp (-(lam / 2) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Papers.arxiv_2605_15395
