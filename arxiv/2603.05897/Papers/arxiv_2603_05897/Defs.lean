module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Core Definitions for Covariate-Shift Nonparametric Regression

This module formalizes the foundational objects from Sections 2 and 3.1 of
Petr Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate Shift*
(`arXiv:2603.05897v1`):

1. **Sub-exponential noise and regression models**: `IsSubExpNoise`, the bridge
   `IsSubExpNoise.hasTwoSidedSubGammaMGF` into `ProbabilityTheory.HasTwoSidedSubGammaMGF`, single-
   and two-sample covariate-shift data laws (`regressionLaw`, `regressionSampleLaw`,
   `twoSampleRegressionLaw`, `IsRegressionData`, `IsRegressionSample`, `IsCovariateShiftSample`),
   and two-sample sub-exponential noise properties (`hasTwoSampleSubExpNoise`).
2. **Hölder ball**: `holderBall`, boundedness, increment estimates, continuity, measurability, and
   equivalence with Mathlib's `HolderWith`.
3. **Transfer function and integrability index**: `HasLebesgueDensity`, `transferFn`,
   and `integrabilityIndex` in `ℝ≥0∞`, together with density-formula rewrites and monotonicity /
   finiteness characterizations.
4. **Local mass regularity classes**: `InLocalMassClass` ($\mathcal{P}(D, \theta)$), the canonical
   representative `localDensity` (vanishing off `P.support`, positive on `P.support`), and
   `boundedIndicesClass` ($\underline{\mathcal{P}}(D, \theta, \gamma, s)$).
5. **Smoothness exponent and minimax rate**: `smoothnessRate` ($r_\beta = 2\beta/(2\beta + d)$),
   `isAccelRegime`, `minimaxRateENNReal`, `minimaxRate`, and non-vacuity checks on genuine
   Gaussian noise, clamped-ramp Hölder functions, and the uniform distribution on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2603.05897».IsSubExpNoise`,
  `Papers.«arxiv-2603.05897».IsSubExpNoise.hasTwoSidedSubGammaMGF`
* `Papers.«arxiv-2603.05897».regressionLaw`, `Papers.«arxiv-2603.05897».IsRegressionData`,
  `Papers.«arxiv-2603.05897».IsRegressionSample`,
  `Papers.«arxiv-2603.05897».IsCovariateShiftSample`,
  `Papers.«arxiv-2603.05897».hasTwoSampleSubExpNoise`
* `Papers.«arxiv-2603.05897».holderBall`,
  `Papers.«arxiv-2603.05897».mem_holderBall_iff_holderWith`
* `Papers.«arxiv-2603.05897».HasLebesgueDensity`, `Papers.«arxiv-2603.05897».transferFn`,
  `Papers.«arxiv-2603.05897».integrabilityIndex`
* `Papers.«arxiv-2603.05897».InLocalMassClass`, `Papers.«arxiv-2603.05897».localDensity`,
  `Papers.«arxiv-2603.05897».inLocalMassClass_iff_exists_raw_density`,
  `Papers.«arxiv-2603.05897».boundedIndicesClass`
* `Papers.«arxiv-2603.05897».smoothnessRate`, `Papers.«arxiv-2603.05897».isAccelRegime`,
  `Papers.«arxiv-2603.05897».minimaxRateENNReal`, `Papers.«arxiv-2603.05897».minimaxRate`

## Source correspondence

From `main.tex`:

* Section 2 (`\label{sec.2}`): regression model (`\label{eq.model}`), covariate shift
  (`\label{eq.covariate.shift}`), Hölder ball $\mathcal{H}(L, \beta)$, transfer function
  (Definition 1), integrability index (Definition 2), and local mass class $\mathcal{P}(D, \theta)$
  (Definition 3, `\label{def.class.proba}`, `\label{eq.minimal.maximal.mass}`).
* Section 3.1 (`\label{sec.3.1}`): smoothness exponent $r_\beta$, minimax rate
  $\mathcal{R}(n, m, \gamma, s)$ (`\label{th.upper.bound.two.sample}`), and bounded-index class
  $\underline{\mathcal{P}}(D, \theta, \gamma, s)$ (`\label{th.lower.bound}`).

## Source notes

The definitions of Sections 2 and 3.1 follow `main.tex`, with `isAccelRegime` guarding `0 < γ`
and `0 < s` so `n ^ (γ / s)` avoids unguarded division by `s = 0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2603_05897

/-! ### 1. Sub-exponential noise and regression model -/

section NoiseAndModel

/-- A probability measure `μ` on `ℝ` represents sub-exponential noise with parameters
`α, ν > 0` if it is centered and satisfies `∫ exp (t * e) ∂μ ≤ exp (ν ^ 2 * t ^ 2 / 2)` for all
`|t| ≤ α⁻¹`. -/
def IsSubExpNoise (α ν : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < α ∧ 0 < ν ∧ (∫ e, e ∂μ = 0) ∧
    ∀ t : ℝ, |t| ≤ α⁻¹ →
      Integrable (fun e ↦ Real.exp (t * e)) μ ∧
        ProbabilityTheory.mgf id μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)

/-- Definitional unfolding of `IsSubExpNoise`. -/
lemma isSubExpNoise_def (α ν : ℝ) (μ : Measure ℝ) :
    IsSubExpNoise α ν μ ↔
      IsProbabilityMeasure μ ∧ 0 < α ∧ 0 < ν ∧ (∫ e, e ∂μ = 0) ∧
        ∀ t : ℝ, |t| ≤ α⁻¹ →
          Integrable (fun e ↦ Real.exp (t * e)) μ ∧
            ProbabilityTheory.mgf id μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) := Iff.rfl

/-- Characterization of `IsSubExpNoise`. -/
@[simp, grind =]
lemma isSubExpNoise_iff {α ν : ℝ} {μ : Measure ℝ} :
    IsSubExpNoise α ν μ ↔
      IsProbabilityMeasure μ ∧ 0 < α ∧ 0 < ν ∧ (∫ e, e ∂μ = 0) ∧
        ∀ t : ℝ, |t| ≤ α⁻¹ →
          Integrable (fun e ↦ Real.exp (t * e)) μ ∧
            ProbabilityTheory.mgf id μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) := Iff.rfl

/-- A sub-exponential noise measure is a probability measure. -/
lemma IsSubExpNoise.isProbabilityMeasure {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) :
    IsProbabilityMeasure μ := h.1

/-- Positivity of the tail-scale parameter `α` in `IsSubExpNoise`. -/
lemma IsSubExpNoise.alpha_pos {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) :
    0 < α := h.2.1

/-- Positivity of the variance-proxy parameter `ν` in `IsSubExpNoise`. -/
lemma IsSubExpNoise.nu_pos {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) :
    0 < ν := h.2.2.1

/-- Sub-exponential noise has mean zero. -/
lemma IsSubExpNoise.integral_eq_zero {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) :
    ∫ e, e ∂μ = 0 := h.2.2.2.1

/-- Exponential integrability for sub-exponential noise within `|t| ≤ α⁻¹`. -/
lemma IsSubExpNoise.integrable_exp_mul {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ)
    {t : ℝ} (ht : |t| ≤ α⁻¹) : Integrable (fun e ↦ Real.exp (t * e)) μ :=
  (h.2.2.2.2 t ht).1

/-- Moment-generating function bound for sub-exponential noise within `|t| ≤ α⁻¹`. -/
lemma IsSubExpNoise.mgf_le {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ)
    {t : ℝ} (ht : |t| ≤ α⁻¹) :
    ProbabilityTheory.mgf id μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) :=
  (h.2.2.2.2 t ht).2

/-- Monotonicity of `IsSubExpNoise` in the parameters `(α, ν)`. -/
theorem IsSubExpNoise.mono {α ν α' ν' : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ)
    (hα : α ≤ α') (hν : ν ≤ ν') : IsSubExpNoise α' ν' μ := by
  refine ⟨h.1, h.2.1.trans_le hα, h.2.2.1.trans_le hν, h.2.2.2.1, fun t ht ↦ ?_⟩
  have ht' : |t| ≤ α⁻¹ := ht.trans (inv_anti₀ h.alpha_pos hα)
  refine ⟨h.integrable_exp_mul ht', (h.mgf_le ht').trans (Real.exp_le_exp.mpr ?_)⟩
  have hsq : ν ^ 2 ≤ ν' ^ 2 := by nlinarith [h.nu_pos]
  gcongr

/-- Bridge from `IsSubExpNoise` to `ProbabilityTheory.HasTwoSidedSubGammaMGF`: sub-exponential noise
with parameters `(α, ν)` has a two-sided sub-gamma MGF with `(ν ^ 2, α)`. -/
theorem IsSubExpNoise.hasTwoSidedSubGammaMGF {α ν : ℝ} {μ : Measure ℝ}
    (h : IsSubExpNoise α ν μ) :
    ProbabilityTheory.HasTwoSidedSubGammaMGF id (Real.toNNReal (ν ^ 2)) (Real.toNNReal α) μ := by
  rw [ProbabilityTheory.hasTwoSidedSubGammaMGF_iff_abs]
  have hcoe_α : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal α h.alpha_pos.le
  have hcoe_ν : (Real.toNNReal (ν ^ 2) : ℝ) = ν ^ 2 := Real.coe_toNNReal (ν ^ 2) (sq_nonneg ν)
  have hle_inv : ∀ t : ℝ, α * |t| < 1 → |t| ≤ α⁻¹ := fun t hct ↦ by
    calc |t| = α⁻¹ * (α * |t|) := by field_simp [h.alpha_pos.ne']
      _ ≤ α⁻¹ * 1 := mul_le_mul_of_nonneg_left hct.le (inv_nonneg.mpr h.alpha_pos.le)
      _ = α⁻¹ := mul_one _
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · rw [hcoe_α] at hct
    exact h.integrable_exp_mul (hle_inv t hct)
  · rw [hcoe_α] at hct
    rw [hcoe_α, hcoe_ν]
    have hden_pos : 0 < 2 * (1 - α * |t|) := by linarith
    have hden_le : 2 * (1 - α * |t|) ≤ 2 := by
      have : 0 ≤ α * |t| := mul_nonneg h.alpha_pos.le (abs_nonneg t)
      linarith
    refine (h.mgf_le (hle_inv t hct)).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Sub-exponential noise belongs to `L^p(μ)` for every finite `p : ℝ≥0`. -/
lemma IsSubExpNoise.memLp {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) (p : ℝ≥0) :
    MemLp id p μ := h.hasTwoSidedSubGammaMGF.memLp p

/-- Sub-exponential noise is integrable. -/
lemma IsSubExpNoise.integrable {α ν : ℝ} {μ : Measure ℝ} (h : IsSubExpNoise α ν μ) :
    Integrable id μ := h.hasTwoSidedSubGammaMGF.integrable

/-- Centered Gaussian distributions satisfy `IsSubExpNoise` for every positive tail-scale
parameter `α`. -/
theorem isSubExpNoise_gaussianReal {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IsSubExpNoise α σ (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  refine ⟨inferInstance, hα, hσ, by simp, fun t _ ↦ ?_⟩
  refine ⟨ProbabilityTheory.integrable_exp_mul_gaussianReal t, ?_⟩
  rw [ProbabilityTheory.mgf_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  simp

/-- Joint law of a single observation `(X, f_star X + ε)` under covariate law `P_X`, noise law
`P_ε`, and regression function `f_star`. -/
noncomputable def regressionLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (P_X.prod P_ε).map (fun p ↦ (p.1, f_star p.1 + p.2))

/-- Definitional unfolding of `regressionLaw`. -/
lemma regressionLaw_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    regressionLaw P_X P_ε f_star = (P_X.prod P_ε).map (fun p ↦ (p.1, f_star p.1 + p.2)) := rfl

/-- `regressionLaw` is a probability measure when `P_X` and `P_ε` are probability measures and
`f_star` is measurable. -/
lemma isProbabilityMeasure_regressionLaw {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_ε]
    (hf : Measurable f_star) : IsProbabilityMeasure (regressionLaw P_X P_ε f_star) := by
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f_star p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  rw [regressionLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hobs.aemeasurable).mpr inferInstance

/-- The covariate marginal of `regressionLaw P_X P_ε f_star` is `P_X`. -/
lemma map_fst_regressionLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsProbabilityMeasure P_ε] (hf : Measurable f_star) :
    (regressionLaw P_X P_ε f_star).map Prod.fst = P_X := by
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f_star p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  rw [regressionLaw_def, Measure.map_map measurable_fst hobs]
  simp [Function.comp_def]

/-- Recovering the independent `(X, ε)` product law from `regressionLaw` via the residual map
`(x, y) ↦ (x, y - f_star x)`. -/
lemma map_residual_regressionLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f_star) :
    (regressionLaw P_X P_ε f_star).map (fun p ↦ (p.1, p.2 - f_star p.1)) = P_X.prod P_ε := by
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f_star p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hres : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, p.2 - f_star p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))
  rw [regressionLaw_def, Measure.map_map hres hobs]
  simp [Function.comp_def]

/-- The residual `Y - f_star X` under `regressionLaw` has marginal law `P_ε`. -/
lemma map_snd_sub_regressionLaw {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_ε] (hf : Measurable f_star) :
    (regressionLaw P_X P_ε f_star).map (fun p ↦ p.2 - f_star p.1) = P_ε := by
  have hres : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, p.2 - f_star p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 - f_star p.1) =
      Prod.snd ∘ (fun p ↦ (p.1, p.2 - f_star p.1)) from rfl,
    ← Measure.map_map measurable_snd hres, map_residual_regressionLaw P_X P_ε f_star hf]
  simp

/-- Product probability measure on `n` i.i.d. observations `(X_i, Y_i)` generated from
`regressionLaw P_X P_ε f_star`. -/
noncomputable def regressionSampleLaw (d n : ℕ) (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  Measure.pi (fun _ : Fin n ↦ regressionLaw P_X P_ε f_star)

/-- Definitional unfolding of `regressionSampleLaw`. -/
lemma regressionSampleLaw_def (d n : ℕ) (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    regressionSampleLaw d n P_X P_ε f_star =
      Measure.pi (fun _ : Fin n ↦ regressionLaw P_X P_ε f_star) := rfl

/-- Product probability measure of an i.i.d. `n`-sample from `P_{X, Y}` and an independent i.i.d.
`m`-sample from `Q_{X, Y}` sharing `f_star` and noise law `P_ε`. -/
noncomputable def twoSampleRegressionLaw (d n m : ℕ)
    (P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
      (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) :=
  (regressionSampleLaw d n P_X P_ε f_star).prod (regressionSampleLaw d m Q_X P_ε f_star)

/-- Definitional unfolding of `twoSampleRegressionLaw`. -/
lemma twoSampleRegressionLaw_def (d n m : ℕ)
    (P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ) :
    twoSampleRegressionLaw d n m P_X Q_X P_ε f_star =
      (regressionSampleLaw d n P_X P_ε f_star).prod
        (regressionSampleLaw d m Q_X P_ε f_star) := rfl

/-- Predicate expressing that `((X_i, ε_i))_{i : Fin n}` on `(Ω, μ)` is an i.i.d. covariate-noise
sample with marginal covariate distribution `P_X`, independent noise distribution `P_ε`, and
measurable regression function `f_star`. -/
def IsRegressionData {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε : Fin n → Ω → ℝ) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure P_X ∧ IsProbabilityMeasure P_ε ∧
    Measurable f_star ∧
    ProbabilityTheory.HasLaw (fun ω i ↦ (X i ω, ε i ω))
      (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) μ

/-- Definitional unfolding of `IsRegressionData`. -/
lemma isRegressionData_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε : Fin n → Ω → ℝ) (μ : Measure Ω) :
    IsRegressionData d P_X P_ε f_star X ε μ ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P_X ∧ IsProbabilityMeasure P_ε ∧
        Measurable f_star ∧
        ProbabilityTheory.HasLaw (fun ω i ↦ (X i ω, ε i ω))
          (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) μ := Iff.rfl

/-- The canonical product space `Measure.pi (fun _ : Fin n ↦ P_X.prod P_ε)` satisfies
`IsRegressionData`. -/
theorem isRegressionData_pi {d n : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (P_ε : Measure ℝ) (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_ε] (hf : Measurable f_star) :
    IsRegressionData d P_X P_ε f_star
      (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2)
      (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) :=
  ⟨inferInstance, ‹_›, ‹_›, hf, by simp⟩

/-- Each coordinate pair `(X i, ε i)` in `IsRegressionData` has law `P_X.prod P_ε`. -/
theorem IsRegressionData.hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) (i : Fin n) :
    ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, ε i ω)) (P_X.prod P_ε) μ := by
  have := h.1; have := h.2.1; have := h.2.2.1
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P_X.prod P_ε) i).hasLaw.comp
    h.2.2.2.2

/-- Each covariate `X i` in `IsRegressionData` has law `P_X`. -/
theorem IsRegressionData.hasLaw_covariate {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) (i : Fin n) :
    ProbabilityTheory.HasLaw (X i) P_X μ := by
  have := h.2.1; have := h.2.2.1
  exact MeasureTheory.measurePreserving_fst.hasLaw.comp (h.hasLaw_pair i)

/-- Each noise variable `ε i` in `IsRegressionData` has law `P_ε`. -/
theorem IsRegressionData.hasLaw_noise {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) (i : Fin n) :
    ProbabilityTheory.HasLaw (ε i) P_ε μ := by
  have := h.2.1; have := h.2.2.1
  exact MeasureTheory.measurePreserving_snd.hasLaw.comp (h.hasLaw_pair i)

/-- In `IsRegressionData`, the covariate `X i` and noise `ε i` are independent. -/
theorem IsRegressionData.indepFun_pair {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) (i : Fin n) :
    ProbabilityTheory.IndepFun (X i) (ε i) μ := by
  have := h.1
  exact (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod
    (h.hasLaw_covariate i) (h.hasLaw_noise i)).mpr (h.hasLaw_pair i)

/-- In `IsRegressionData`, the noise sequence `(ε i)_{i : Fin n}` is mutually independent. -/
theorem IsRegressionData.iIndepFun_noise {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) :
    ProbabilityTheory.iIndepFun ε μ := by
  have := h.1; have := h.2.1; have := h.2.2.1
  rw [ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi h.hasLaw_noise]
  have hm : Measurable (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i ↦ (p i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hmap : ProbabilityTheory.HasLaw
      (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i ↦ (p i).2)
      (Measure.pi fun _ : Fin n ↦ P_ε) (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) :=
    ⟨hm.aemeasurable, by rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]; simp⟩
  exact hmap.comp h.2.2.2.2

/-- In `IsRegressionData`, the covariate sequence `(X i)_{i : Fin n}` is mutually independent. -/
theorem IsRegressionData.iIndepFun_covariate {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) :
    ProbabilityTheory.iIndepFun X μ := by
  have := h.1; have := h.2.1; have := h.2.2.1
  rw [ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi h.hasLaw_covariate]
  have hm : Measurable (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i ↦ (p i).1) :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmap : ProbabilityTheory.HasLaw
      (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i ↦ (p i).1)
      (Measure.pi fun _ : Fin n ↦ P_X) (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) :=
    ⟨hm.aemeasurable, by rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]; simp⟩
  exact hmap.comp h.2.2.2.2

/-- In `IsRegressionData`, the full covariate tuple `X` is independent of the full noise tuple
`ε`. -/
theorem IsRegressionData.indepFun_covariate_noise {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionData d P_X P_ε f_star X ε μ) :
    ProbabilityTheory.IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ := by
  have := h.1; have := h.2.1; have := h.2.2.1
  have hX := h.iIndepFun_covariate.hasLaw_pi h.hasLaw_covariate
  have hε := h.iIndepFun_noise.hasLaw_pi h.hasLaw_noise
  rw [ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX hε]
  have hmp : ProbabilityTheory.HasLaw
      (MeasurableEquiv.arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin d)) ℝ (Fin n))
      ((Measure.pi fun _ : Fin n ↦ P_X).prod (Measure.pi fun _ : Fin n ↦ P_ε))
      (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) :=
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow
      (EuclideanSpace ℝ (Fin d)) ℝ (Fin n) (fun _ ↦ P_X) (fun _ ↦ P_ε)).hasLaw
  exact (hmp.comp h.2.2.2.2).congr (.of_forall fun _ ↦ rfl)

/-- When `P_ε` is sub-exponential noise, each noise variable `ε i` in `IsRegressionData` has
a two-sided sub-gamma MGF with `(ν ^ 2, α)`. -/
theorem IsRegressionData.hasTwoSidedSubGammaMGF_noise {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε : Fin n → Ω → ℝ} {μ : Measure Ω}
    {α ν : ℝ} (h : IsRegressionData d P_X P_ε f_star X ε μ) (hε : IsSubExpNoise α ν P_ε)
    (i : Fin n) :
    ProbabilityTheory.HasTwoSidedSubGammaMGF (ε i) (Real.toNNReal (ν ^ 2))
      (Real.toNNReal α) μ := by
  have hlaw := h.hasLaw_noise i
  have hsub : ProbabilityTheory.HasTwoSidedSubGammaMGF id (Real.toNNReal (ν ^ 2))
      (Real.toNNReal α) (μ.map (ε i)) := by
    rw [hlaw.map_eq]
    exact hε.hasTwoSidedSubGammaMGF
  simpa [Function.comp_def] using hsub.of_map hlaw.aemeasurable

/-- Predicate expressing an i.i.d. regression sample `(X_i, ε_i, Y_i)` satisfying
`Y_i = f_star (X_i) + ε_i` pointwise. -/
def IsRegressionSample {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε Y : Fin n → Ω → ℝ) (μ : Measure Ω) : Prop :=
  IsRegressionData d P_X P_ε f_star X ε μ ∧ ∀ i ω, Y i ω = f_star (X i ω) + ε i ω

/-- Definitional unfolding of `IsRegressionSample`. -/
lemma isRegressionSample_def {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε Y : Fin n → Ω → ℝ) (μ : Measure Ω) :
    IsRegressionSample d n P_X P_ε f_star X ε Y μ ↔
      IsRegressionData d P_X P_ε f_star X ε μ ∧ ∀ i ω, Y i ω = f_star (X i ω) + ε i ω := Iff.rfl

/-- In `IsRegressionSample`, the observed pairs `(X_i, Y_i)_{i : Fin n}` have joint law
`regressionSampleLaw d n P_X P_ε f_star`. -/
theorem IsRegressionSample.hasLaw_obs {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (h : IsRegressionSample d n P_X P_ε f_star X ε Y μ) :
    ProbabilityTheory.HasLaw (fun ω i ↦ (X i ω, Y i ω))
      (regressionSampleLaw d n P_X P_ε f_star) μ := by
  have := h.1.2.1; have := h.1.2.2.1
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f_star p.1 + p.2)) :=
    measurable_fst.prodMk ((h.1.2.2.2.1.comp measurable_fst).add measurable_snd)
  have hm : Measurable (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      fun i ↦ ((p i).1, f_star (p i).1 + (p i).2)) :=
    Measurable.of_eval fun i ↦ hobs.comp (measurable_pi_apply i)
  have hpi : ProbabilityTheory.HasLaw
      (fun p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i ↦ ((p i).1, f_star (p i).1 + (p i).2))
      (regressionSampleLaw d n P_X P_ε f_star) (Measure.pi fun _ : Fin n ↦ P_X.prod P_ε) := by
    refine ⟨hm.aemeasurable, ?_⟩
    rw [regressionSampleLaw_def, Measure.pi_map_pi (fun _ ↦ hobs.aemeasurable)]
    rfl
  refine (hpi.comp h.1.2.2.2.2).congr (.of_forall fun ω ↦ ?_)
  ext i <;> simp [h.2 i ω]

/-- Predicate expressing two independent i.i.d. regression samples under covariate shift `(CS)`:
`n` observations from `(P_X, P_ε, f_star)` and `m` observations from `(Q_X, P_ε, f_star)`. -/
def IsCovariateShiftSample {Ω : Type*} [MeasurableSpace Ω] (d n m : ℕ)
    (P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε Y : Fin n → Ω → ℝ)
    (X' : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ε' Y' : Fin m → Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  IsRegressionSample d n P_X P_ε f_star X ε Y μ ∧
    IsRegressionSample d m Q_X P_ε f_star X' ε' Y' μ ∧
    ProbabilityTheory.IndepFun (fun ω i ↦ (X i ω, ε i ω)) (fun ω j ↦ (X' j ω, ε' j ω)) μ

/-- Definitional unfolding of `IsCovariateShiftSample`. -/
lemma isCovariateShiftSample_def {Ω : Type*} [MeasurableSpace Ω] (d n m : ℕ)
    (P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))) (P_ε : Measure ℝ)
    (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (ε Y : Fin n → Ω → ℝ)
    (X' : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ε' Y' : Fin m → Ω → ℝ)
    (μ : Measure Ω) :
    IsCovariateShiftSample d n m P_X Q_X P_ε f_star X ε Y X' ε' Y' μ ↔
      IsRegressionSample d n P_X P_ε f_star X ε Y μ ∧
        IsRegressionSample d m Q_X P_ε f_star X' ε' Y' μ ∧
        ProbabilityTheory.IndepFun (fun ω i ↦ (X i ω, ε i ω))
          (fun ω j ↦ (X' j ω, ε' j ω)) μ := Iff.rfl

/-- In `IsCovariateShiftSample`, the pair of observed datasets `(D_P, D_Q)` has law
`twoSampleRegressionLaw d n m P_X Q_X P_ε f_star`. -/
theorem IsCovariateShiftSample.hasLaw_twoSample {Ω : Type*} [MeasurableSpace Ω] {d n m : ℕ}
    {P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ}
    {X' : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε' Y' : Fin m → Ω → ℝ} {μ : Measure Ω}
    (h : IsCovariateShiftSample d n m P_X Q_X P_ε f_star X ε Y X' ε' Y' μ) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ (fun i ↦ (X i ω, Y i ω), fun j ↦ (X' j ω, Y' j ω)))
      (twoSampleRegressionLaw d n m P_X Q_X P_ε f_star) μ := by
  have := h.1.1.1
  have h1 := h.1.hasLaw_obs
  have h2 := h.2.1.hasLaw_obs
  have hf : Measurable f_star := h.1.1.2.2.2.1
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f_star p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hT : Measurable (fun (p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) i ↦
      ((p i).1, f_star (p i).1 + (p i).2)) :=
    Measurable.of_eval fun i ↦ hobs.comp (measurable_pi_apply i)
  have hT' : Measurable (fun (q : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) j ↦
      ((q j).1, f_star (q j).1 + (q j).2)) :=
    Measurable.of_eval fun j ↦ hobs.comp (measurable_pi_apply j)
  have hind : ProbabilityTheory.IndepFun
      (fun ω i ↦ (X i ω, Y i ω)) (fun ω j ↦ (X' j ω, Y' j ω)) μ := by
    refine (h.2.2.comp hT hT').congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · ext i <;> simp [h.1.2 i ω]
    · ext j <;> simp [h.2.1.2 j ω]
  rw [twoSampleRegressionLaw_def]
  exact (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod h1 h2).mp hind

/-- In `IsCovariateShiftSample` with sub-exponential noise `IsSubExpNoise α ν P_ε`, both source
and target noise sequences satisfy `HasTwoSidedSubGammaMGF` with `(ν ^ 2, α)`, are jointly
independent across the two samples, and are mutually independent within each sample. -/
theorem hasTwoSampleSubExpNoise {Ω : Type*} [MeasurableSpace Ω] {d n m : ℕ}
    {P_X Q_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ}
    {X' : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ε' Y' : Fin m → Ω → ℝ} {μ : Measure Ω}
    {α ν : ℝ} (h : IsCovariateShiftSample d n m P_X Q_X P_ε f_star X ε Y X' ε' Y' μ)
    (hε : IsSubExpNoise α ν P_ε) :
    (∀ i, ProbabilityTheory.HasTwoSidedSubGammaMGF (ε i)
      (Real.toNNReal (ν ^ 2)) (Real.toNNReal α) μ) ∧
    (∀ j, ProbabilityTheory.HasTwoSidedSubGammaMGF (ε' j)
      (Real.toNNReal (ν ^ 2)) (Real.toNNReal α) μ) ∧
    ProbabilityTheory.iIndepFun ε μ ∧
    ProbabilityTheory.iIndepFun ε' μ ∧
    ProbabilityTheory.IndepFun (fun ω i ↦ ε i ω) (fun ω j ↦ ε' j ω) μ := by
  refine ⟨fun i ↦ h.1.1.hasTwoSidedSubGammaMGF_noise hε i,
    fun j ↦ h.2.1.1.hasTwoSidedSubGammaMGF_noise hε j,
    h.1.1.iIndepFun_noise, h.2.1.1.iIndepFun_noise, ?_⟩
  have hm1 : Measurable (fun (p : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) i ↦ (p i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hm2 : Measurable (fun (q : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) j ↦ (q j).2) :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  exact h.2.2.comp hm1 hm2

end NoiseAndModel

/-! ### 2. Hölder ball -/

section HolderBall

/-- The Hölder ball $\mathcal{H}(L, \beta)$ on $\mathbb{R}^d$: functions $f : \mathbb{R}^d \to
\mathbb{R}$ satisfying $\|f\|_\infty + \sup_{x \neq y} |f(x) - f(y)| / \|x - y\|^\beta \le L$. -/
def holderBall (d : ℕ) (L β : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ M₀ + M₁ ≤ L ∧
    (∀ x, |f x| ≤ M₀) ∧ (∀ x y, |f x - f y| ≤ M₁ * (dist x y) ^ β)}

/-- Membership characterization for `holderBall`. -/
@[simp, grind =]
lemma mem_holderBall_iff {d : ℕ} {L β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderBall d L β ↔
      ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ M₀ + M₁ ≤ L ∧
        (∀ x, |f x| ≤ M₀) ∧ (∀ x y, |f x - f y| ≤ M₁ * (dist x y) ^ β) := Iff.rfl

/-- Any radius `L` admitting an element of `holderBall d L β` is nonnegative. -/
lemma nonneg_of_mem_holderBall {d : ℕ} {L β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ holderBall d L β) : 0 ≤ L := by
  rcases hf with ⟨M₀, M₁, hM₀, hM₁, hsum, _, _⟩
  linarith

/-- The zero function belongs to `holderBall d L β` whenever `0 ≤ L`. -/
lemma zero_mem_holderBall {d : ℕ} {L β : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ holderBall d L β :=
  ⟨0, 0, le_rfl, le_rfl, by simpa using hL, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- At radius `L = 0`, `holderBall d 0 β` consists solely of the zero function. -/
@[simp]
lemma holderBall_zero (d : ℕ) (β : ℝ) :
    holderBall d 0 β = {(0 : EuclideanSpace ℝ (Fin d) → ℝ)} := by
  ext f
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rcases hf with ⟨M₀, M₁, hM₀, hM₁, hsum, hbound, _⟩
    have hM₀_zero : M₀ = 0 := by linarith
    ext x
    simpa using abs_nonpos_iff.mp (hM₀_zero ▸ hbound x)
  · subst hf
    exact zero_mem_holderBall le_rfl

/-- Monotonicity of `holderBall` in the radius `L`. -/
lemma holderBall_mono {d : ℕ} {L₁ L₂ β : ℝ} (hL : L₁ ≤ L₂) :
    holderBall d L₁ β ⊆ holderBall d L₂ β := by
  rintro f ⟨M₀, M₁, hM₀, hM₁, hsum, hb, hh⟩
  exact ⟨M₀, M₁, hM₀, hM₁, hsum.trans hL, hb, hh⟩

/-- Pointwise uniform bound `|f x| ≤ L` for any `f ∈ holderBall d L β`. -/
lemma abs_le_of_mem_holderBall {d : ℕ} {L β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ holderBall d L β) (x : EuclideanSpace ℝ (Fin d)) : |f x| ≤ L := by
  rcases hf with ⟨M₀, M₁, _, hM₁, hsum, hb, _⟩
  exact (hb x).trans (by linarith)

/-- Hölder increment bound `|f x - f y| ≤ L * dist x y ^ β` for any `f ∈ holderBall d L β`. -/
lemma abs_sub_le_of_mem_holderBall {d : ℕ} {L β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ holderBall d L β) (x y : EuclideanSpace ℝ (Fin d)) :
    |f x - f y| ≤ L * (dist x y) ^ β := by
  rcases hf with ⟨M₀, M₁, hM₀, _, hsum, _, hh⟩
  exact (hh x y).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg dist_nonneg β))

/-- Global oscillation bound `|f x - f y| ≤ 2 * L` for any `f ∈ holderBall d L β`. -/
lemma abs_sub_le_two_mul_of_mem_holderBall {d : ℕ} {L β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ holderBall d L β) (x y : EuclideanSpace ℝ (Fin d)) : |f x - f y| ≤ 2 * L := by
  calc |f x - f y| ≤ |f x| + |f y| := abs_sub (f x) (f y)
    _ ≤ L + L := add_le_add (abs_le_of_mem_holderBall hf x) (abs_le_of_mem_holderBall hf y)
    _ = 2 * L := by ring

/-- Cross-function oscillation bound `|f x - g y| ≤ 2 * L` for `f, g ∈ holderBall d L β`. -/
lemma abs_sub_le_two_mul_of_mem_holderBall' {d : ℕ} {L β : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ holderBall d L β)
    (hg : g ∈ holderBall d L β) (x y : EuclideanSpace ℝ (Fin d)) : |f x - g y| ≤ 2 * L := by
  calc |f x - g y| ≤ |f x| + |g y| := abs_sub (f x) (g y)
    _ ≤ L + L := add_le_add (abs_le_of_mem_holderBall hf x) (abs_le_of_mem_holderBall hg y)
    _ = 2 * L := by ring

/-- Equivalence between `holderBall d L β` (`0 ≤ β`) and `HolderWith` paired with uniform
boundedness. -/
theorem mem_holderBall_iff_holderWith {d : ℕ} {L β : ℝ} (hβ : 0 ≤ β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderBall d L β ↔
      ∃ M₀ M₁ : ℝ≥0, (M₀ : ℝ) + M₁ ≤ L ∧ (∀ x, |f x| ≤ M₀) ∧
        HolderWith M₁ (Real.toNNReal β) f := by
  constructor
  · rintro ⟨M₀, M₁, hM₀, hM₁, hsum, hb, hh⟩
    let M₀' : ℝ≥0 := Real.toNNReal M₀
    let M₁' : ℝ≥0 := Real.toNNReal M₁
    have hM₀' : (M₀' : ℝ) = M₀ := Real.coe_toNNReal M₀ hM₀
    have hM₁' : (M₁' : ℝ) = M₁ := Real.coe_toNNReal M₁ hM₁
    refine ⟨M₀', M₁', by simpa [hM₀', hM₁'] using hsum, by simpa [hM₀'] using hb, fun x y ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal β hβ]
    calc ENNReal.ofReal |f x - f y|
        ≤ ENNReal.ofReal (M₁ * dist x y ^ β) := ENNReal.ofReal_le_ofReal (hh x y)
      _ = ENNReal.ofReal M₁ * ENNReal.ofReal (dist x y ^ β) := ENNReal.ofReal_mul hM₁
      _ = (M₁' : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ β := by
          rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ, ← hM₁', ENNReal.ofReal_coe_nnreal]
  · rintro ⟨M₀, M₁, hsum, hb, hh⟩
    refine ⟨M₀, M₁, M₀.coe_nonneg, M₁.coe_nonneg, hsum, hb, fun x y ↦ ?_⟩
    have hle := hh x y
    simp only [edist_dist, Real.dist_eq] at hle
    have hr : (ENNReal.ofReal (dist x y)) ^ β = ENNReal.ofReal (dist x y ^ β) :=
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) hβ
    rw [Real.coe_toNNReal β hβ, hr, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul M₁.coe_nonneg] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg M₁.coe_nonneg
      (Real.rpow_nonneg dist_nonneg β))).mp hle

/-- Every function in `holderBall d L β` with `0 < β` is continuous. -/
theorem continuous_of_mem_holderBall {d : ℕ} {L β : ℝ} (hβ : 0 < β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ holderBall d L β) : Continuous f := by
  obtain ⟨_, M₁, _, _, hhh⟩ := (mem_holderBall_iff_holderWith hβ.le).mp hf
  exact hhh.continuous (NNReal.coe_pos.mp (by rwa [Real.coe_toNNReal β hβ.le]))

/-- Every function in `holderBall d L β` with `0 < β` is Borel measurable. -/
theorem measurable_of_mem_holderBall {d : ℕ} {L β : ℝ} (hβ : 0 < β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ holderBall d L β) : Measurable f :=
  (continuous_of_mem_holderBall hβ hf).measurable

end HolderBall

/-! ### 3. Transfer function and integrability index -/

section TransferFunction

/-- The class $\mathcal{M}$ of Borel probability measures on $\mathbb{R}^d$ admitting a Lebesgue
density. -/
def HasLebesgueDensity (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ P ≪ volume

/-- Definitional unfolding of `HasLebesgueDensity`. -/
lemma hasLebesgueDensity_def (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    HasLebesgueDensity d P ↔ IsProbabilityMeasure P ∧ P ≪ volume := Iff.rfl

/-- Characterization of `HasLebesgueDensity`. -/
@[simp, grind =]
lemma hasLebesgueDensity_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    HasLebesgueDensity d P ↔ IsProbabilityMeasure P ∧ P ≪ volume := Iff.rfl

/-- A measure with a Lebesgue density is a probability measure. -/
lemma HasLebesgueDensity.isProbabilityMeasure {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLebesgueDensity d P) :
    IsProbabilityMeasure P := hP.1

/-- A measure with a Lebesgue density is absolutely continuous with respect to `volume`. -/
lemma HasLebesgueDensity.absolutelyContinuous {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLebesgueDensity d P) :
    P ≪ volume := hP.2

/-- Radon–Nikodym representation of a measure in `HasLebesgueDensity`. -/
theorem withDensity_rnDeriv_eq_of_hasLebesgueDensity {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLebesgueDensity d P) :
    volume.withDensity (P.rnDeriv volume) = P := by
  have := hP.1
  exact Measure.withDensity_rnDeriv_eq P volume hP.2

/-- Any measure in `HasLebesgueDensity` admits a nonnegative measurable real-valued Lebesgue
density. -/
theorem exists_density_of_hasLebesgueDensity {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLebesgueDensity d P) :
    ∃ p : EuclideanSpace ℝ (Fin d) → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have := hP.1
  refine ⟨fun x ↦ (P.rnDeriv volume x).toReal, (Measure.measurable_rnDeriv P volume).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hae : P.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (P.rnDeriv volume x).toReal := by
    filter_upwards [Measure.rnDeriv_lt_top P volume] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  conv_lhs => rw [← withDensity_rnDeriv_eq_of_hasLebesgueDensity hP]
  exact withDensity_congr_ae hae

/-- The transfer function $\mathcal{T}(P, Q, \gamma) = \mathbb{E}_{X \sim Q}[p(X)^{-\gamma}] \in
[0, \infty]$, defined canonically via `P.rnDeriv volume`. At `γ = 0`, `ENNReal.rpow_zero` gives
`transferFn P Q 0 = Q Set.univ`; at `γ > 0`, `0⁻¹ ^ γ = ⊤`. -/
noncomputable def transferFn {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x, (P.rnDeriv volume x)⁻¹ ^ γ ∂Q

/-- Definitional unfolding of `transferFn`. -/
lemma transferFn_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ) :
    transferFn P Q γ = ∫⁻ x, (P.rnDeriv volume x)⁻¹ ^ γ ∂Q := rfl

/-- At `γ = 0`, `transferFn P Q 0 = Q Set.univ`. -/
lemma transferFn_zero {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    transferFn P Q 0 = Q Set.univ := by simp [transferFn]

/-- At `γ = 0`, for a probability measure `Q`, `transferFn P Q 0 = 1`. -/
@[simp, grind =]
lemma transferFn_zero_of_isProbabilityMeasure {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] :
    transferFn P Q 0 = 1 := by simp [transferFn_zero]

/-- Explicit density formula for `transferFn` when `P` has measurable real density `p` and
`Q ≪ volume`. -/
theorem transferFn_eq_lintegral_of_hasDensity {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : Measurable p) (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hQ : Q ≪ volume) (γ : ℝ) :
    transferFn P Q γ = ∫⁻ x, (ENNReal.ofReal (p x))⁻¹ ^ γ ∂Q := by
  have hae : P.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hp_meas)
  refine lintegral_congr_ae ?_
  filter_upwards [hQ.ae_eq hae] with x hx
  rw [hx]

/-- Explicit Lebesgue-integral formula for `transferFn` when both `P` and `Q` have measurable
real densities `p` and `q`. -/
theorem transferFn_eq_lintegral_withDensity_ofReal {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : Measurable p) (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hq_meas : Measurable q) (hQ : Q = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (γ : ℝ) :
    transferFn P Q γ =
      ∫⁻ x, ENNReal.ofReal (q x) * (ENNReal.ofReal (p x))⁻¹ ^ γ ∂volume := by
  have hQ_ac : Q ≪ volume := hQ ▸ withDensity_absolutelyContinuous _ _
  rw [transferFn_eq_lintegral_of_hasDensity hp_meas hP hQ_ac γ, hQ]
  exact lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp hq_meas)
    (((ENNReal.measurable_ofReal.comp hp_meas).inv).pow_const γ)

/-- Monotonicity of finiteness of `transferFn P Q γ` for finite measures `Q`. -/
theorem transferFn_lt_top_of_le {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure Q] {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hfin : transferFn P Q γ₂ < ⊤) : transferFn P Q γ₁ < ⊤ := by
  have hpt : ∀ a : ℝ≥0∞, a ^ γ₁ ≤ 1 + a ^ γ₂ := fun a ↦ by
    rcases le_or_gt a 1 with ha | ha
    · exact (ENNReal.rpow_le_rpow ha hγ₁).trans_eq (ENNReal.one_rpow γ₁) |>.trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le ha.le hγ).trans le_add_self
  calc transferFn P Q γ₁
      ≤ ∫⁻ x, (1 + (P.rnDeriv volume x)⁻¹ ^ γ₂) ∂Q := lintegral_mono fun x ↦ hpt _
    _ = Q Set.univ + transferFn P Q γ₂ := by
        rw [lintegral_add_left measurable_const]; simp [transferFn_def]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top Q Set.univ, hfin⟩

/-- Positive lower bound on `transferFn P Q γ` when `P` has density bounded above by `D > 0`,
`Q` is a probability measure with `Q ≪ volume`, and `0 ≤ γ`. -/
theorem transferFn_pos_of_le_density {d : ℕ} {D : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_le : ∀ x, p x ≤ D)
    (hD : 0 < D) (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hQ : Q ≪ volume) {γ : ℝ} (hγ : 0 ≤ γ) : 0 < transferFn P Q γ := by
  rw [transferFn_eq_lintegral_of_hasDensity hp_meas hP hQ γ]
  have hlow : ∀ x, (ENNReal.ofReal D)⁻¹ ^ γ ≤ (ENNReal.ofReal (p x))⁻¹ ^ γ := fun x ↦
    ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hp_le x))) hγ
  have hc_pos : 0 < (ENNReal.ofReal D)⁻¹ ^ γ :=
    ENNReal.rpow_pos (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hD).ne')
  calc (0 : ℝ≥0∞)
      < (ENNReal.ofReal D)⁻¹ ^ γ := hc_pos
    _ = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal D)⁻¹ ^ γ ∂Q := by simp
    _ ≤ ∫⁻ x, (ENNReal.ofReal (p x))⁻¹ ^ γ ∂Q := lintegral_mono hlow

/-- The integrability index $\gamma^*(P, Q) = \sup\{\gamma \ge 0 : \mathcal{T}(P, Q, \gamma) <
\infty\} \in [0, \infty]$. -/
noncomputable def integrabilityIndex {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (γ : ℝ≥0) (_ : transferFn P Q (γ : ℝ) < ⊤), (γ : ℝ≥0∞)

/-- Definitional unfolding of `integrabilityIndex`. -/
lemma integrabilityIndex_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    integrabilityIndex P Q = ⨆ (γ : ℝ≥0) (_ : transferFn P Q (γ : ℝ) < ⊤), (γ : ℝ≥0∞) := rfl

/-- Strict inequality characterization for `integrabilityIndex`: `a < integrabilityIndex P Q` iff
there exists `γ : ℝ≥0` with `transferFn P Q γ < ⊤` and `a < γ`. -/
theorem lt_integrabilityIndex_iff {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {a : ℝ≥0∞} :
    a < integrabilityIndex P Q ↔
      ∃ γ : ℝ≥0, transferFn P Q (γ : ℝ) < ⊤ ∧ a < (γ : ℝ≥0∞) := by
  rw [integrabilityIndex_def, lt_iSup_iff]
  constructor
  · rintro ⟨γ, h⟩
    rcases lt_iSup_iff.mp h with ⟨hfin, ha⟩
    exact ⟨γ, hfin, ha⟩
  · rintro ⟨γ, hfin, ha⟩
    exact ⟨γ, lt_iSup_iff.mpr ⟨hfin, ha⟩⟩

/-- Real-exponent characterization of `ENNReal.ofReal γ < integrabilityIndex P Q`. -/
theorem ofReal_lt_integrabilityIndex_iff {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ < integrabilityIndex P Q ↔
      ∃ γ' : ℝ≥0, transferFn P Q (γ' : ℝ) < ⊤ ∧ γ < (γ' : ℝ) := by
  rw [lt_integrabilityIndex_iff]
  constructor <;> rintro ⟨γ', hfin, hlt⟩
  · have hpos : 0 < (γ' : ℝ) :=
      ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hlt)
    refine ⟨γ', hfin, ?_⟩
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
  · refine ⟨γ', hfin, ?_⟩
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (hγ.trans_lt hlt)]

/-- Any nonnegative `γ` strictly below `integrabilityIndex P Q` yields `transferFn P Q γ < ⊤`
when `Q` is a finite measure. -/
theorem transferFn_lt_top_of_lt_integrabilityIndex {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q]
    {γ : ℝ} (hγ : 0 ≤ γ) (hlt : ENNReal.ofReal γ < integrabilityIndex P Q) :
    transferFn P Q γ < ⊤ := by
  rcases (ofReal_lt_integrabilityIndex_iff hγ).mp hlt with ⟨γ', hfin, hγγ'⟩
  exact transferFn_lt_top_of_le hγ hγγ'.le hfin

/-- If `transferFn P Q γ = ⊤` for `0 ≤ γ` and `Q` finite, then `integrabilityIndex P Q ≤ γ`. -/
theorem integrabilityIndex_le_of_transferFn_eq_top {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q]
    {γ : ℝ} (hγ : 0 ≤ γ) (htop : transferFn P Q γ = ⊤) :
    integrabilityIndex P Q ≤ ENNReal.ofReal γ := by
  by_contra! hlt
  exact htop.not_lt (transferFn_lt_top_of_lt_integrabilityIndex hγ hlt)

end TransferFunction

/-! ### 4. Local mass regularity classes -/

section LocalMassClass

/-- The local mass regularity class $\mathcal{P}(D, \theta)$: probability measures on $\mathbb{R}^d$
with Lebesgue density $p \le D$ vanishing off $\mathrm{supp}(P)$ and satisfying
$\theta^{-1} p(x) r^d \le P(B(x, r)) \le \theta p(x) r^d$ for all $x \in \mathrm{supp}(P)$ and
$r \in (0, 1]$. -/
def InLocalMassClass {d : ℕ} (D θ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ 0 < D ∧ 0 < θ ∧
    ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable p ∧ (∀ x, 0 ≤ p x ∧ p x ≤ D) ∧
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
        (∀ x ∉ P.support, p x = 0) ∧
        ∀ x ∈ P.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
          θ⁻¹ * p x * r ^ d ≤ P.real (Metric.closedBall x r) ∧
            P.real (Metric.closedBall x r) ≤ θ * p x * r ^ d

/-- Definitional unfolding of `InLocalMassClass`. -/
lemma inLocalMassClass_def {d : ℕ} (D θ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    InLocalMassClass D θ P ↔
      IsProbabilityMeasure P ∧ 0 < D ∧ 0 < θ ∧
        ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable p ∧ (∀ x, 0 ≤ p x ∧ p x ≤ D) ∧
            P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
            (∀ x ∉ P.support, p x = 0) ∧
            ∀ x ∈ P.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
              θ⁻¹ * p x * r ^ d ≤ P.real (Metric.closedBall x r) ∧
                P.real (Metric.closedBall x r) ≤ θ * p x * r ^ d := Iff.rfl

/-- Characterization of `InLocalMassClass`. -/
lemma inLocalMassClass_iff {d : ℕ} {D θ : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    InLocalMassClass D θ P ↔
      IsProbabilityMeasure P ∧ 0 < D ∧ 0 < θ ∧
        ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable p ∧ (∀ x, 0 ≤ p x ∧ p x ≤ D) ∧
            P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
            (∀ x ∉ P.support, p x = 0) ∧
            ∀ x ∈ P.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
              θ⁻¹ * p x * r ^ d ≤ P.real (Metric.closedBall x r) ∧
                P.real (Metric.closedBall x r) ≤ θ * p x * r ^ d := Iff.rfl

/-- Any measure in `InLocalMassClass` is a probability measure. -/
lemma InLocalMassClass.isProbabilityMeasure {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    IsProbabilityMeasure P := hP.1

/-- Positivity of the density cap `D` in `InLocalMassClass D θ P`. -/
lemma InLocalMassClass.D_pos {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) : 0 < D := hP.2.1

/-- Positivity of the regularity parameter `θ` in `InLocalMassClass D θ P`. -/
lemma InLocalMassClass.theta_pos {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) : 0 < θ := hP.2.2.1

/-- Any measure in `InLocalMassClass` is absolutely continuous with respect to `volume`. -/
lemma InLocalMassClass.absolutelyContinuous {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    P ≪ volume := by
  rcases hP.2.2.2 with ⟨p, _, _, hwith, _⟩
  rw [hwith]
  exact withDensity_absolutelyContinuous _ _

/-- Any measure in `InLocalMassClass` belongs to `HasLebesgueDensity`. -/
lemma InLocalMassClass.hasLebesgueDensity {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    HasLebesgueDensity d P := ⟨hP.isProbabilityMeasure, hP.absolutelyContinuous⟩

/-- Dropping the condition `∀ x ∉ P.support, p x = 0` yields an equivalent characterization of
`InLocalMassClass`, via restricting a raw density `p` to `P.support`. -/
theorem inLocalMassClass_iff_exists_raw_density {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    InLocalMassClass D θ P ↔
      IsProbabilityMeasure P ∧ 0 < D ∧ 0 < θ ∧
        ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable p ∧ (∀ x, 0 ≤ p x ∧ p x ≤ D) ∧
            P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
            ∀ x ∈ P.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
              θ⁻¹ * p x * r ^ d ≤ P.real (Metric.closedBall x r) ∧
                P.real (Metric.closedBall x r) ≤ θ * p x * r ^ d := by
  constructor
  · rintro ⟨h1, hD, hθ, p, hpm, hpb, hwith, _, hball⟩
    exact ⟨h1, hD, hθ, p, hpm, hpb, hwith, hball⟩
  · rintro ⟨h1, hD, hθ, p, hpm, hpb, hwith, hball⟩
    refine ⟨h1, hD, hθ, P.support.indicator p, hpm.indicator P.isClosed_support.measurableSet,
      fun x ↦ ?_, ?_, fun x hx ↦ Set.indicator_of_notMem hx p, fun x hx r hr ↦ ?_⟩
    · by_cases hx : x ∈ P.support
      · simpa [Set.indicator_of_mem hx] using hpb x
      · simp [Set.indicator_of_notMem hx, hD.le]
    · have hsupp_null : P P.supportᶜ = 0 := Measure.measure_compl_support
      have hlint_zero : ∫⁻ x in P.supportᶜ, ENNReal.ofReal (p x) ∂volume = 0 := by
        rw [← withDensity_apply _ P.isOpen_compl_support.measurableSet, ← hwith, hsupp_null]
      have hae_vol : ∀ᵐ x ∂volume, x ∈ P.supportᶜ → ENNReal.ofReal (p x) = 0 :=
        (setLIntegral_eq_zero_iff P.isOpen_compl_support.measurableSet
          (ENNReal.measurable_ofReal.comp hpm)).mp hlint_zero
      have hae_eq : (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (P.support.indicator p x) := by
        filter_upwards [hae_vol] with x hx
        by_cases hxs : x ∈ P.support
        · simp [Set.indicator_of_mem hxs]
        · rw [Set.indicator_of_notMem hxs, ENNReal.ofReal_zero, hx hxs]
      conv_lhs => rw [hwith]
      exact withDensity_congr_ae hae_eq
    · simpa [Set.indicator_of_mem hx] using hball x hx r hr

/-- Canonical Lebesgue density representative associated with `hP : InLocalMassClass D θ P`,
vanishing outside `P.support`. -/
noncomputable def localDensity {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    EuclideanSpace ℝ (Fin d) → ℝ := Classical.choose hP.2.2.2

/-- Specification of `localDensity hP`. -/
theorem localDensity_spec {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    Measurable (localDensity hP) ∧
      (∀ x, 0 ≤ localDensity hP x ∧ localDensity hP x ≤ D) ∧
      P = volume.withDensity (fun x ↦ ENNReal.ofReal (localDensity hP x)) ∧
      (∀ x ∉ P.support, localDensity hP x = 0) ∧
      ∀ x ∈ P.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        θ⁻¹ * localDensity hP x * r ^ d ≤ P.real (Metric.closedBall x r) ∧
          P.real (Metric.closedBall x r) ≤ θ * localDensity hP x * r ^ d :=
  Classical.choose_spec hP.2.2.2

/-- Measurability of `localDensity hP`. -/
lemma measurable_localDensity {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    Measurable (localDensity hP) := (localDensity_spec hP).1

/-- Nonnegativity of `localDensity hP`. -/
lemma localDensity_nonneg {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ localDensity hP x := ((localDensity_spec hP).2.1 x).1

/-- Upper bound `localDensity hP x ≤ D`. -/
lemma localDensity_le {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (x : EuclideanSpace ℝ (Fin d)) : localDensity hP x ≤ D := ((localDensity_spec hP).2.1 x).2

/-- `localDensity hP` vanishes outside `P.support`. -/
lemma localDensity_eq_zero_of_notMem_support {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ P.support) : localDensity hP x = 0 :=
  (localDensity_spec hP).2.2.2.1 x hx

/-- `P` equals `volume.withDensity` against `localDensity hP`. -/
lemma withDensity_localDensity {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P) :
    P = volume.withDensity (fun x ↦ ENNReal.ofReal (localDensity hP x)) :=
  (localDensity_spec hP).2.2.1

/-- Lower local-mass bound `θ⁻¹ * localDensity hP x * r ^ d ≤ P.real (Metric.closedBall x r)`
for `x ∈ P.support` and `r ∈ (0, 1]`. -/
lemma localMass_lower {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.support) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    θ⁻¹ * localDensity hP x * r ^ d ≤ P.real (Metric.closedBall x r) :=
  ((localDensity_spec hP).2.2.2.2 x hx r hr).1

/-- Upper local-mass bound `P.real (Metric.closedBall x r) ≤ θ * localDensity hP x * r ^ d`
for `x ∈ P.support` and `r ∈ (0, 1]`. -/
lemma localMass_upper {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.support) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    P.real (Metric.closedBall x r) ≤ θ * localDensity hP x * r ^ d :=
  ((localDensity_spec hP).2.2.2.2 x hx r hr).2

/-- Strict positivity of `localDensity hP` on `P.support`. -/
theorem localDensity_pos_of_mem_support {d : ℕ} {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.support) : 0 < localDensity hP x := by
  have := hP.isProbabilityMeasure
  have hball_pos : 0 < P (Metric.ball x 1) :=
    (Measure.mem_support_iff_forall x).mp hx (Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
  have hcb_pos : 0 < P (Metric.closedBall x 1) :=
    hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
  have hcb_real_pos : 0 < P.real (Metric.closedBall x 1) :=
    ENNReal.toReal_pos hcb_pos.ne' (measure_ne_top P _)
  have hup := localMass_upper hP hx ⟨zero_lt_one, le_rfl⟩
  simp only [one_pow, mul_one] at hup
  exact pos_of_mul_pos_right (hcb_real_pos.trans_le hup) hP.theta_pos.le

/-- `transferFn` written in terms of `localDensity hP` when `Q ≪ volume`. -/
theorem transferFn_eq_lintegral_localDensity {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) (γ : ℝ) :
    transferFn P Q γ = ∫⁻ x, (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ ∂Q :=
  transferFn_eq_lintegral_of_hasDensity (measurable_localDensity hP) (withDensity_localDensity hP)
    hQ γ

/-- `transferFn` written against Lebesgue measure in terms of `localDensity hP` and
`localDensity hQ`. -/
theorem transferFn_eq_lintegral_localDensity_two {d : ℕ} {D θ D' θ' : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : InLocalMassClass D' θ' Q) (γ : ℝ) :
    transferFn P Q γ =
      ∫⁻ x, ENNReal.ofReal (localDensity hQ x) *
        (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ ∂volume :=
  transferFn_eq_lintegral_withDensity_ofReal (measurable_localDensity hP)
    (withDensity_localDensity hP) (measurable_localDensity hQ) (withDensity_localDensity hQ) γ

/-- Positivity of `transferFn P Q γ` when `P ∈ InLocalMassClass D θ`, `Q` has a Lebesgue density,
and `0 ≤ γ`. -/
theorem transferFn_pos_of_inLocalMassClass {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : HasLebesgueDensity d Q) {γ : ℝ} (hγ : 0 ≤ γ) : 0 < transferFn P Q γ := by
  have := hQ.isProbabilityMeasure
  exact transferFn_pos_of_le_density (measurable_localDensity hP) (localDensity_le hP)
    hP.D_pos (withDensity_localDensity hP) hQ.absolutelyContinuous hγ

/-- The class $\underline{\mathcal{P}}(D, \theta, \gamma, s)$ of pairs $(P, Q) \in
\mathcal{P}(D, \theta)^2$ with integrability indices $\gamma^*(P, Q) \ge \gamma$ and
$\gamma^*(Q, Q) \ge s$. -/
def boundedIndicesClass (d : ℕ) (D θ γ s : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) :=
  {PQ | InLocalMassClass D θ PQ.1 ∧ InLocalMassClass D θ PQ.2 ∧
    ENNReal.ofReal γ ≤ integrabilityIndex PQ.1 PQ.2 ∧
    ENNReal.ofReal s ≤ integrabilityIndex PQ.2 PQ.2}

/-- Membership characterization for `boundedIndicesClass`. -/
@[simp, grind =]
lemma mem_boundedIndicesClass_iff {d : ℕ} {D θ γ s : ℝ}
    {PQ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))} :
    PQ ∈ boundedIndicesClass d D θ γ s ↔
      InLocalMassClass D θ PQ.1 ∧ InLocalMassClass D θ PQ.2 ∧
        ENNReal.ofReal γ ≤ integrabilityIndex PQ.1 PQ.2 ∧
        ENNReal.ofReal s ≤ integrabilityIndex PQ.2 PQ.2 := Iff.rfl

end LocalMassClass

/-! ### 5. Smoothness exponent, regimes, minimax rate, and non-vacuity -/

section MinimaxRate

/-- The nonparametric smoothness rate exponent $r_\beta = 2\beta / (2\beta + d)$. -/
noncomputable def smoothnessRate (d : ℕ) (β : ℝ) : ℝ := 2 * β / (2 * β + d)

/-- Definitional unfolding of `smoothnessRate`. -/
lemma smoothnessRate_def (d : ℕ) (β : ℝ) : smoothnessRate d β = 2 * β / (2 * β + d) := rfl

/-- Nonnegativity of `smoothnessRate d β` for `0 ≤ β`. -/
lemma smoothnessRate_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ smoothnessRate d β := by
  rw [smoothnessRate_def]; positivity

/-- Positivity of `smoothnessRate d β` for `0 < β`. -/
lemma smoothnessRate_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < smoothnessRate d β := by
  rw [smoothnessRate_def]; positivity

/-- For `0 < β` and `0 < d`, `smoothnessRate d β < 1`. -/
lemma smoothnessRate_lt_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    smoothnessRate d β < 1 := by
  rw [smoothnessRate_def, div_lt_one (by positivity)]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  linarith

/-- For `0 ≤ β`, `smoothnessRate d β ≤ 1`. -/
lemma smoothnessRate_le_one {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) : smoothnessRate d β ≤ 1 := by
  by_cases h0 : 2 * β + d = 0
  · rw [smoothnessRate_def, h0, div_zero]; exact zero_le_one
  · have hpos : 0 < 2 * β + (d : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [smoothnessRate_def, div_le_one hpos]
    linarith [Nat.cast_nonneg (α := ℝ) d]

/-- The acceleration regime predicate: positive indices `0 < γ, 0 < s`, supercriticality
`(γ - rBeta) * (s - rBeta) < 0`, and `m ∈ [n, n ^ (γ / s)]` (interpreted as `[n, n ^ (γ / s)]`
when `γ / s > 1` and `[n ^ (γ / s), n]` when `γ / s < 1`). Guarding `0 < γ ∧ 0 < s` prevents
unguarded division by `s = 0` in `γ / s`. -/
def isAccelRegime (rBeta γ s : ℝ) (n m : ℕ) : Prop :=
  0 < γ ∧ 0 < s ∧ (γ - rBeta) * (s - rBeta) < 0 ∧
    ((n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (γ / s)) ∨
      ((n : ℝ) ^ (γ / s) ≤ (m : ℝ) ∧ m ≤ n))

/-- Definitional unfolding of `isAccelRegime`. -/
lemma isAccelRegime_def (rBeta γ s : ℝ) (n m : ℕ) :
    isAccelRegime rBeta γ s n m ↔
      0 < γ ∧ 0 < s ∧ (γ - rBeta) * (s - rBeta) < 0 ∧
        ((n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (γ / s)) ∨
          ((n : ℝ) ^ (γ / s) ≤ (m : ℝ) ∧ m ≤ n)) := Iff.rfl

/-- Characterization of `isAccelRegime`. -/
@[simp, grind =]
lemma isAccelRegime_iff {rBeta γ s : ℝ} {n m : ℕ} :
    isAccelRegime rBeta γ s n m ↔
      0 < γ ∧ 0 < s ∧ (γ - rBeta) * (s - rBeta) < 0 ∧
        ((n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (γ / s)) ∨
          ((n : ℝ) ^ (γ / s) ≤ (m : ℝ) ∧ m ≤ n)) := Iff.rfl

/-- Classical decidability instance for `isAccelRegime`. -/
noncomputable instance instDecidableIsAccelRegime (rBeta γ s : ℝ) (n m : ℕ) :
    Decidable (isAccelRegime rBeta γ s n m) :=
  let _ := Classical.propDecidable
  inferInstanceAs (Decidable (isAccelRegime rBeta γ s n m))

/-- Under supercriticality `(γ - rBeta) * (s - rBeta) < 0`, `γ ≠ s`. -/
lemma ne_of_supercritical {rBeta γ s : ℝ} (h : (γ - rBeta) * (s - rBeta) < 0) : γ ≠ s := by
  rintro rfl
  nlinarith [sq_nonneg (γ - rBeta)]

/-- Under `isAccelRegime`, `γ ≠ s`. -/
lemma isAccelRegime.ne {rBeta γ s : ℝ} {n m : ℕ} (h : isAccelRegime rBeta γ s n m) : γ ≠ s :=
  ne_of_supercritical h.2.2.1

/-- Under supercriticality `(γ - rBeta) * (s - rBeta) < 0`, the interpolation weights
`(rBeta - s) / (γ - s)` and `(γ - rBeta) / (γ - s)` both lie strictly in `(0, 1)` and sum to
`1`. -/
theorem accelWeight_mem_Ioo {rBeta γ s : ℝ} (h : (γ - rBeta) * (s - rBeta) < 0) :
    0 < (rBeta - s) / (γ - s) ∧ (rBeta - s) / (γ - s) < 1 ∧
      0 < (γ - rBeta) / (γ - s) ∧ (γ - rBeta) / (γ - s) < 1 ∧
      (rBeta - s) / (γ - s) + (γ - rBeta) / (γ - s) = 1 := by
  have hne : γ - s ≠ 0 := sub_ne_zero.mpr (ne_of_supercritical h)
  have hsum : (rBeta - s) / (γ - s) + (γ - rBeta) / (γ - s) = 1 := by field_simp; ring
  have ha : 0 < (rBeta - s) / (γ - s) := by
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hb : 0 < (γ - rBeta) / (γ - s) := by
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  exact ⟨ha, by linarith, hb, by linarith, hsum⟩

/-- Characterization of `isAccelRegime` in the `s < rBeta < γ` branch (`0 < s`, `1 ≤ n`). -/
theorem isAccelRegime_iff_of_lt_gt {rBeta γ s : ℝ} {n m : ℕ}
    (hs : 0 < s) (hsr : s < rBeta) (hrγ : rBeta < γ) (hn : 1 ≤ n) :
    isAccelRegime rBeta γ s n m ↔ n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ (γ / s) := by
  have hγ : 0 < γ := hs.trans (hsr.trans hrγ)
  have hsup : (γ - rBeta) * (s - rBeta) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ (γ / s) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (γ / s) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge ((one_le_div hs).mpr (by linarith))
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hγ, hs, hsup, Or.inl h⟩⟩
  rcases h.2.2.2 with h1 | ⟨h1, h2⟩
  · exact h1
  · have hmn : m = n := Nat.cast_injective (le_antisymm (by exact_mod_cast h2) (hpow.trans h1))
    subst hmn; exact ⟨le_rfl, hpow⟩

/-- Characterization of `isAccelRegime` in the `γ < rBeta < s` branch (`0 < γ`, `1 ≤ n`). -/
theorem isAccelRegime_iff_of_gt_lt {rBeta γ s : ℝ} {n m : ℕ}
    (hγ : 0 < γ) (hγr : γ < rBeta) (hrs : rBeta < s) (hn : 1 ≤ n) :
    isAccelRegime rBeta γ s n m ↔ (n : ℝ) ^ (γ / s) ≤ (m : ℝ) ∧ m ≤ n := by
  have hsup : (γ - rBeta) * (s - rBeta) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hs : 0 < s := hγ.trans (hγr.trans hrs)
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (γ / s) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (γ / s) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge ((div_le_one hs).mpr (by linarith))
      _ = (n : ℝ) := Real.rpow_one _
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hγ, hs, hsup, Or.inr h⟩⟩
  rcases h.2.2.2 with ⟨h1, h2⟩ | h2
  · have hmn : m = n := Nat.cast_injective (le_antisymm (h2.trans hpow) (by exact_mod_cast h1))
    subst hmn; exact ⟨hpow, le_rfl⟩
  · exact h2

/-- Extended-real version of the minimax convergence rate $\mathcal{R}(n, m, \gamma, s)$. -/
noncomputable def minimaxRateENNReal {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) (n m : ℕ) : ℝ≥0∞ :=
  let rBeta := smoothnessRate d β
  let logTerm := Real.log ((n : ℝ) * m)
  if isAccelRegime rBeta γ s n m then
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    transferFn P Q γ ^ a * transferFn Q Q s ^ b *
      ENNReal.ofReal (logTerm / n) ^ (γ * a) *
      ENNReal.ofReal (logTerm / m) ^ (s * b)
  else
    min
      (transferFn P Q (min γ rBeta) * ENNReal.ofReal (logTerm / n) ^ (min γ rBeta))
      (transferFn Q Q (min s rBeta) * ENNReal.ofReal (logTerm / m) ^ (min s rBeta))

/-- Definitional unfolding of `minimaxRateENNReal`. -/
lemma minimaxRateENNReal_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) (n m : ℕ) :
    minimaxRateENNReal P Q β γ s n m =
      let rBeta := smoothnessRate d β
      let logTerm := Real.log ((n : ℝ) * m)
      if isAccelRegime rBeta γ s n m then
        let a := (rBeta - s) / (γ - s)
        let b := (γ - rBeta) / (γ - s)
        transferFn P Q γ ^ a * transferFn Q Q s ^ b *
          ENNReal.ofReal (logTerm / n) ^ (γ * a) *
          ENNReal.ofReal (logTerm / m) ^ (s * b)
      else
        min
          (transferFn P Q (min γ rBeta) * ENNReal.ofReal (logTerm / n) ^ (min γ rBeta))
          (transferFn Q Q (min s rBeta) * ENNReal.ofReal (logTerm / m) ^ (min s rBeta)) := rfl

/-- Real-valued minimax rate $\mathcal{R}(n, m, \gamma, s)$, guarded to `0` unless `2 ≤ n * m`
(where `0 < n`, `0 < m`, and `0 < Real.log (n * m)`). -/
noncomputable def minimaxRate {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) (n m : ℕ) : ℝ :=
  if 2 ≤ n * m then (minimaxRateENNReal P Q β γ s n m).toReal else 0

/-- Definitional unfolding of `minimaxRate`. -/
lemma minimaxRate_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) (n m : ℕ) :
    minimaxRate P Q β γ s n m =
      if 2 ≤ n * m then (minimaxRateENNReal P Q β γ s n m).toReal else 0 := rfl

/-- Nonnegativity of `minimaxRate`. -/
lemma minimaxRate_nonneg {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) (n m : ℕ) : 0 ≤ minimaxRate P Q β γ s n m := by
  rw [minimaxRate_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Outside the guard `2 ≤ n * m`, `minimaxRate` evaluates to `0`. -/
lemma minimaxRate_of_not_two_le_mul {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) {n m : ℕ} (hnm : ¬ 2 ≤ n * m) :
    minimaxRate P Q β γ s n m = 0 := by
  rw [minimaxRate_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnm

/-- When `2 ≤ n * m`, `minimaxRate` equals `(minimaxRateENNReal P Q β γ s n m).toReal`. -/
lemma minimaxRate_eq_toReal {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (β γ s : ℝ) {n m : ℕ} (hnm : 2 ≤ n * m) :
    minimaxRate P Q β γ s n m = (minimaxRateENNReal P Q β γ s n m).toReal := by
  rw [minimaxRate_def, ite_eq_left_iff]
  exact fun h ↦ absurd hnm h

/-- For `2 ≤ n * m`, both `log (n * m) / n` and `log (n * m) / m` are strictly positive. -/
lemma log_mul_div_pos {n m : ℕ} (hnm : 2 ≤ n * m) :
    0 < Real.log ((n : ℝ) * m) / n ∧ 0 < Real.log ((n : ℝ) * m) / m := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hnm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hnm
  have h1 : (1 : ℝ) < (n : ℝ) * m := by
    have : (2 : ℝ) ≤ (n : ℝ) * m := by exact_mod_cast hnm
    linarith
  have hlog : 0 < Real.log ((n : ℝ) * m) := Real.log_pos h1
  exact ⟨div_pos hlog (Nat.cast_pos.mpr hn_pos), div_pos hlog (Nat.cast_pos.mpr hm_pos)⟩

/-- Explicit real formula for `minimaxRate` in the acceleration regime when `2 ≤ n * m`. -/
theorem minimaxRate_of_isAccelRegime {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {β γ s : ℝ} {n m : ℕ} (hnm : 2 ≤ n * m)
    (hacc : isAccelRegime (smoothnessRate d β) γ s n m) :
    let rBeta := smoothnessRate d β
    let logTerm := Real.log ((n : ℝ) * m)
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    minimaxRate P Q β γ s n m =
      (transferFn P Q γ).toReal ^ a * (transferFn Q Q s).toReal ^ b *
        (logTerm / n) ^ (γ * a) * (logTerm / m) ^ (s * b) := by
  dsimp only
  have hlog := log_mul_div_pos hnm
  rw [minimaxRate_eq_toReal _ _ _ _ _ hnm, minimaxRateENNReal_def]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hacc h)]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hlog.1.le, ENNReal.toReal_ofReal hlog.2.le]

/-- Explicit real formula for `minimaxRate` in the wedge regime when `2 ≤ n * m` and both
transfer-function factors are finite. -/
theorem minimaxRate_of_not_isAccelRegime {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {β γ s : ℝ} {n m : ℕ} (hnm : 2 ≤ n * m)
    (hnot : ¬ isAccelRegime (smoothnessRate d β) γ s n m)
    (hP : transferFn P Q (min γ (smoothnessRate d β)) < ⊤)
    (hQ : transferFn Q Q (min s (smoothnessRate d β)) < ⊤) :
    let rBeta := smoothnessRate d β
    let logTerm := Real.log ((n : ℝ) * m)
    minimaxRate P Q β γ s n m =
      min
        ((transferFn P Q (min γ rBeta)).toReal * (logTerm / n) ^ (min γ rBeta))
        ((transferFn Q Q (min s rBeta)).toReal * (logTerm / m) ^ (min s rBeta)) := by
  dsimp only
  have hlog := log_mul_div_pos hnm
  rw [minimaxRate_eq_toReal _ _ _ _ _ hnm, minimaxRateENNReal_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have h1_ne : transferFn P Q (min γ (smoothnessRate d β)) *
      ENNReal.ofReal (Real.log ((n : ℝ) * m) / n) ^ (min γ (smoothnessRate d β)) ≠ ⊤ :=
    ENNReal.mul_ne_top hP.ne
      (ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr hlog.1) ENNReal.ofReal_ne_top)
  have h2_ne : transferFn Q Q (min s (smoothnessRate d β)) *
      ENNReal.ofReal (Real.log ((n : ℝ) * m) / m) ^ (min s (smoothnessRate d β)) ≠ ⊤ :=
    ENNReal.mul_ne_top hQ.ne
      (ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr hlog.2) ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_min h1_ne h2_ne]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hlog.1.le, ENNReal.toReal_ofReal hlog.2.le]

end MinimaxRate

/-! ### 6. Non-vacuity sanity checks -/

section NonVacuity

/-- Non-vacuity of `holderBall 1 2 (1 / 2)`: it contains `0` as well as a bounded, nonconstant
continuous clamped-ramp function. -/
theorem holderBall_one_two_half_nonempty_nontrivial :
    (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∈ holderBall 1 2 (1 / 2 : ℝ) ∧
      ∃ f ∈ holderBall 1 2 (1 / 2 : ℝ), Continuous f ∧ ∃ x y, f x ≠ f y := by
  refine ⟨zero_mem_holderBall (by norm_num), ?_⟩
  let g : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x 0)
  have hg_bounds : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_lip : ∀ s t : ℝ, |g s - g t| ≤ |s - t| := fun s t ↦ by
    have hmin : |min 1 s - min 1 t| ≤ |s - t| := by
      simpa using abs_min_sub_min_le_max 1 s 1 t
    have hmax : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |min 1 s - min 1 t| := by
      simpa using abs_max_sub_max_le_max 0 (min 1 s) 0 (min 1 t)
    exact hmax.trans hmin
  have hf_mem : f ∈ holderBall 1 2 (1 / 2 : ℝ) := by
    refine ⟨1, 1, zero_le_one, zero_le_one, by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [abs_of_nonneg (hg_bounds (x 0)).1]; exact (hg_bounds (x 0)).2
    · have h01 : |f x - f y| ≤ 1 := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [hg_bounds (x 0), hg_bounds (y 0)],
          by linarith [hg_bounds (x 0), hg_bounds (y 0)]⟩
      have hcoord : |x 0 - y 0| ≤ dist x y := by
        simpa [Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
      have hsq : |f x - f y| ^ 2 ≤ dist x y := by
        calc |f x - f y| ^ 2
            = |f x - f y| * |f x - f y| := sq _
          _ ≤ 1 * |x 0 - y 0| := mul_le_mul h01 (hg_lip (x 0) (y 0)) (abs_nonneg _) zero_le_one
          _ ≤ dist x y := by linarith
      calc |f x - f y| = √(|f x - f y| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ √(dist x y) := Real.sqrt_le_sqrt hsq
        _ = 1 * (dist x y) ^ (1 / 2 : ℝ) := by rw [one_mul, Real.sqrt_eq_rpow]
  refine ⟨f, hf_mem, continuous_of_mem_holderBall (by norm_num) hf_mem,
    0, WithLp.toLp 2 (fun _ ↦ 1), ?_⟩
  simp [f, g]

/-- Non-vacuity of `IsSubExpNoise` for arbitrary `α, ν > 0`. -/
theorem exists_isSubExpNoise {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ∃ μ : Measure ℝ, IsSubExpNoise α ν μ :=
  ⟨ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ν ^ 2)),
    isSubExpNoise_gaussianReal hα hν⟩

/-- Non-vacuity of `InLocalMassClass` and `boundedIndicesClass` via the uniform distribution on
`[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_inLocalMassClass_and_boundedIndicesClass (γ s : ℝ) :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1)),
      InLocalMassClass 1 2 P ∧ (P, P) ∈ boundedIndicesClass 1 1 2 γ s := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := Set.indicator S (fun _ ↦ 1)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hS_closed : IsClosed S :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hp_meas : Measurable p := measurable_const.indicator hS_meas
  have hP_eq_restrict : P = volume.restrict S := by
    dsimp [P, p]
    have hfn : (fun x ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) x)) = S.indicator 1 := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hfn, withDensity_indicator_one hS_meas]
  have hvol_S : volume S = 1 := by
    rw [show S = e ⁻¹' Set.Icc (0 : ℝ) 1 from rfl,
      he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet]; simp
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [hP_eq_restrict, Measure.restrict_apply_univ, hvol_S]⟩
  have hcb_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      Metric.closedBall x r = e ⁻¹' Set.Icc (x 0 - r) (x 0 + r) := fun x r ↦ by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage, Set.mem_Icc, e]
    have hnorm : ‖y - x‖ = |y 0 - x 0| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hP_ball : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      P (Metric.closedBall x r) = ENNReal.ofReal (min 1 (x 0 + r) - max 0 (x 0 - r)) := by
    intro x r
    rw [hP_eq_restrict, Measure.restrict_apply measurableSet_closedBall, hcb_eq,
      show S = e ⁻¹' Set.Icc (0 : ℝ) 1 from rfl, ← Set.preimage_inter, Set.inter_comm,
      Set.Icc_inter_Icc, he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
  have hwidth_ge_of : ∀ {x₀ r : ℝ}, 0 ≤ x₀ → x₀ ≤ 1 → 0 < r → r ≤ 1 →
      r ≤ min 1 (x₀ + r) - max 0 (x₀ - r) := fun {x₀ r} hx0 hx1 _ hr1 ↦ by
    rcases le_total (x₀ + r) 1 with hxr | hxr
    · rw [min_eq_right hxr]; linarith [max_le hx0 (by linarith : x₀ - r ≤ x₀)]
    · rw [min_eq_left hxr]
      linarith [max_le (by linarith : (0 : ℝ) ≤ 1 - r) (by linarith : x₀ - r ≤ 1 - r)]
  have hsupp : P.support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS_closed ?_
      rw [mem_ae_iff, hP_eq_restrict, Measure.restrict_apply hS_meas.compl]; simp
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
      set r := min (δ / 2) 1
      refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
        ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
      rw [hP_ball]
      exact ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (lt_min (half_pos hδ) zero_lt_one)
        (hwidth_ge_of hx.1 hx.2 (lt_min (half_pos hδ) zero_lt_one) (min_le_right _ _)))
  have hP_local : InLocalMassClass 1 2 P := by
    refine ⟨hP_prob, zero_lt_one, by norm_num, p, hp_meas, fun x ↦ ?_, rfl,
      fun x hx ↦ Set.indicator_of_notMem (by rwa [← hsupp]) _, fun x hx r hr ↦ ?_⟩
    · by_cases hx : x ∈ S <;> simp [p, hx]
    · have hxS : x ∈ S := by rwa [← hsupp]
      have hp1 : p x = 1 := Set.indicator_of_mem hxS _
      rw [hp1, pow_one, mul_one, mul_one, MeasureTheory.measureReal_def,
        hP_ball, ENNReal.toReal_ofReal']
      have hw_ge := hwidth_ge_of hxS.1 hxS.2 hr.1 hr.2
      have hw_le : min 1 (x 0 + r) - max 0 (x 0 - r) ≤ 2 * r := by
        linarith [min_le_right 1 (x 0 + r), le_max_right 0 (x 0 - r)]
      rw [max_eq_left (hr.1.le.trans hw_ge)]
      exact ⟨by linarith [hr.1], hw_le⟩
  have hind : integrabilityIndex P P = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_coe.mp hb with ⟨c, rfl, _⟩
    refine lt_integrabilityIndex_iff.mpr ⟨c + 1, ?_, ENNReal.coe_lt_coe.mpr (lt_add_one c)⟩
    have hT : transferFn P P ((c + 1 : ℝ≥0) : ℝ) = 1 := by
      rw [transferFn_eq_lintegral_withDensity_ofReal hp_meas rfl hp_meas rfl]
      have hint : (fun x ↦ ENNReal.ofReal (p x) *
          (ENNReal.ofReal (p x))⁻¹ ^ ((c + 1 : ℝ≥0) : ℝ)) = S.indicator 1 := by
        ext x; by_cases hx : x ∈ S <;> simp [p, hx]
      rw [hint, lintegral_indicator hS_meas]; simpa using hvol_S
    exact hT.symm ▸ ENNReal.one_lt_top
  refine ⟨P, hP_local, hP_local, hP_local, ?_, ?_⟩ <;> simp [hind]

end NonVacuity

end Papers.arxiv_2603_05897
