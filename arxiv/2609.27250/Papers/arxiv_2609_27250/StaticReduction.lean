module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Behjoo, "The Risk-Sensitive
   Schrödinger Bridge: Is Not a KL Projection", arXiv:2609.27250 (v1),
   https://arxiv.org/abs/2609.27250v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27250.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Projection
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Endpoint Regularity, Static Reduction, and the Point-Mass Limit

This module formalizes Section IV-B (Definition 2 `\label{def:endpoint-regular}` and Lemma 3
`\label{lem:static}`) of Hamidreza Behjoo, *The Risk-Sensitive Schrödinger Bridge Is Not a KL
Projection* (`arXiv:2609.27250v1`), together with:

1. Path-space endpoint evaluation maps on $C([0,1]; E)$ and the constrained path/static KL infima;
2. A counterexample showing that the literal joint-Lebesgue reading of Definition 2 cannot define
   a probability measure, justifying the conditional transition-density repair;
3. The repaired endpoint-regularity predicate (`IsEndpointRegular`) and a Gaussian non-vacuity
   witness on $C([0,1]; \mathbb{R})$;
4. Static reduction (`lemma_static_reduction`) and the point-mass limit
   (`lemma_point_mass_limit_single`, `lemma_point_mass_limit_sub`);
5. One-dimensional Gaussian second-moment and KL-density specialization helpers.

All results are proved under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_27250

/-! ### Path space $C([0,1]; E)$, endpoint maps, and constrained KL infima -/

section EndpointMaps

variable {E : Type*} [TopologicalSpace E]

/-- Initial endpoint evaluation $X_0(\omega) := \omega(0)$ on $C([0,1]; E)$. -/
def evalZero (ω : C(I, E)) : E := ω 0

/-- Definitional equality for `evalZero`. -/
lemma evalZero_def : (evalZero : C(I, E) → E) = fun ω ↦ ω 0 := by rfl

/-- Pointwise evaluation of `evalZero`. -/
@[simp] lemma evalZero_apply (ω : C(I, E)) : evalZero ω = ω 0 := by rfl

/-- Terminal endpoint evaluation $X_1(\omega) := \omega(1)$ on $C([0,1]; E)$. -/
def evalOne (ω : C(I, E)) : E := ω 1

/-- Definitional equality for `evalOne`. -/
lemma evalOne_def : (evalOne : C(I, E) → E) = fun ω ↦ ω 1 := by rfl

/-- Pointwise evaluation of `evalOne`. -/
@[simp] lemma evalOne_apply (ω : C(I, E)) : evalOne ω = ω 1 := by rfl

/-- Joint endpoint evaluation $(X_0, X_1)(\omega) := (\omega(0), \omega(1))$ on $C([0,1]; E)$. -/
def evalEndpoints (ω : C(I, E)) : E × E := (ω 0, ω 1)

/-- Definitional equality for `evalEndpoints`. -/
lemma evalEndpoints_def : (evalEndpoints : C(I, E) → E × E) = fun ω ↦ (ω 0, ω 1) := by rfl

/-- Pointwise evaluation of `evalEndpoints`. -/
@[simp] lemma evalEndpoints_apply (ω : C(I, E)) : evalEndpoints ω = (ω 0, ω 1) := by rfl

lemma continuous_evalZero : Continuous (evalZero : C(I, E) → E) := continuous_eval_const 0
lemma continuous_evalOne : Continuous (evalOne : C(I, E) → E) := continuous_eval_const 1

lemma continuous_evalEndpoints : Continuous (evalEndpoints : C(I, E) → E × E) :=
  continuous_evalZero.prodMk continuous_evalOne

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]

lemma measurable_evalZero : Measurable (evalZero : C(I, E) → E) := continuous_evalZero.measurable
lemma measurable_evalOne : Measurable (evalOne : C(I, E) → E) := continuous_evalOne.measurable

lemma measurable_evalEndpoints : Measurable (evalEndpoints : C(I, E) → E × E) :=
  measurable_evalZero.prodMk measurable_evalOne

end EndpointMaps

/-- Constrained dynamic KL infimum
$I_R(\mu_0, \mu_1) := \inf_{Q : Q_0 = \mu_0,\, Q_1 = \mu_1} \mathrm{KL}(Q \| R)$
over probability measures on path space $C([0,1]; E)$ (`letter.tex:486-487`). -/
noncomputable def pathKLInf {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace C(I, E)] (R : Measure C(I, E)) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (Q : Measure C(I, E)) (_ : IsProbabilityMeasure Q) (_ : Q.map evalZero = μ₀)
    (_ : Q.map evalOne = μ₁), klDiv Q R

/-- Definitional equality for `pathKLInf`. -/
lemma pathKLInf_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace C(I, E)] (R : Measure C(I, E)) (μ₀ μ₁ : Measure E) :
    pathKLInf R μ₀ μ₁ =
      ⨅ (Q : Measure C(I, E)) (_ : IsProbabilityMeasure Q) (_ : Q.map evalZero = μ₀)
        (_ : Q.map evalOne = μ₁), klDiv Q R := by rfl

/-- Constrained static KL infimum
$\inf_{\pi \in \Pi(\mu_0, \mu_1)} \mathrm{KL}(\pi \| R_{01})$
over couplings on $E \times E$ (`letter.tex:489`). -/
noncomputable def staticKLInf {E : Type*} [MeasurableSpace E]
    (R₀₁ : Measure (E × E)) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : IsProbabilityMeasure π) (_ : π.map Prod.fst = μ₀)
    (_ : π.map Prod.snd = μ₁), klDiv π R₀₁

/-- Definitional equality for `staticKLInf`. -/
lemma staticKLInf_def {E : Type*} [MeasurableSpace E]
    (R₀₁ : Measure (E × E)) (μ₀ μ₁ : Measure E) :
    staticKLInf R₀₁ μ₀ μ₁ =
      ⨅ (π : Measure (E × E)) (_ : IsProbabilityMeasure π) (_ : π.map Prod.fst = μ₀)
        (_ : π.map Prod.snd = μ₁), klDiv π R₀₁ := by rfl

/-- Monotonicity of KL under the initial-marginal projection:
$\mathrm{KL}(\mu_0 \| R_0) \le I_R(\mu_0, \mu_1)$. -/
theorem klDiv_fst_le_pathKLInf {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]
    (R : Measure C(I, E)) [IsFiniteMeasure R] (μ₀ μ₁ : Measure E) :
    klDiv μ₀ (R.map evalZero) ≤ pathKLInf R μ₀ μ₁ := by
  rw [pathKLInf_def]
  refine le_iInf fun Q ↦ le_iInf fun hQ ↦ le_iInf fun h0 ↦ le_iInf fun _ ↦ ?_
  have : IsProbabilityMeasure Q := hQ
  rw [← h0]; exact klDiv_map_le Q R measurable_evalZero

/-! ### Case-1 erratum counterexample for the literal joint-Lebesgue reading of Definition 2 -/

/-- **Counterexample to the literal joint-Lebesgue reading of Definition 2 (`letter.tex:469-477`)**:
any measurable function $r(x, y)$ on $\mathbb{R} \times \mathbb{R}$ satisfying the two-sided
Gaussian lower bound $r(x, y) \ge c^{-1} e^{-\Lambda (y - m_0(x))^2}$ has infinite integral against
two-dimensional Lebesgue measure and therefore cannot be the joint Lebesgue density of a
probability measure. -/
theorem not_exists_probMeasure_jointLebesgue_twoSidedGaussian
    {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (m₀ : ℝ → ℝ)
    {r : ℝ × ℝ → ℝ} (hr_meas : Measurable r)
    (hr_lb : ∀ x y, c⁻¹ * Real.exp (-Λ * (y - m₀ x) ^ 2) ≤ r (x, y)) :
    let μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
      (fun p ↦ ENNReal.ofReal (r p))
    μ Set.univ = ∞ ∧ ¬ IsProbabilityMeasure μ := by
  intro μ
  have hC_pos : 0 < ∫⁻ y : ℝ, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume := by
    have hlow : ENNReal.ofReal (c⁻¹ * Real.exp (-Λ)) ≤
        ∫⁻ y : ℝ, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume := by
      calc
        ENNReal.ofReal (c⁻¹ * Real.exp (-Λ))
          = ∫⁻ _ : ℝ in Icc (0 : ℝ) 1, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ)) ∂volume := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
        _ ≤ ∫⁻ y : ℝ in Icc (0 : ℝ) 1,
              ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Icc
              (Filter.Eventually.of_forall fun y hy ↦ ?_)
            have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hc.le))
        _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume :=
            setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hc) (Real.exp_pos _))) hlow
  have huniv : μ Set.univ = ∞ := by
    refine top_unique ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hr_meas.ennreal_ofReal.aemeasurable]
    calc
      (∞ : ℝ≥0∞) = (∫⁻ y : ℝ, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume) *
          (volume (Set.univ : Set ℝ)) := by rw [Real.volume_univ, ENNReal.mul_top hC_pos.ne']
      _ = ∫⁻ _ : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2)) ∂volume) ∂volume := by
          rw [lintegral_const]
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (r (x, y)) ∂volume ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [← lintegral_sub_right_eq_self
            (fun y : ℝ ↦ ENNReal.ofReal (c⁻¹ * Real.exp (-Λ * y ^ 2))) (m₀ x)]
          exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hr_lb x y)
  exact ⟨huniv, fun hprob ↦ ENNReal.top_ne_one (huniv.symm.trans hprob.measure_univ)⟩

/-! ### Definition 2: Repaired endpoint regularity -/

/-- **Definition 2 (`\label{def:endpoint-regular}`, repaired conditional-kernel formulation)**:
a probability measure $R$ on $C([0,1]; E)$ is *endpoint-regular* if its endpoint law
$R_{01} = \mathrm{Law}_R(X_0, X_1)$ has a continuous transition density $r(x, y)$ with respect to
$R_0 \otimes \mathrm{vol}$ satisfying $\int r(x, y)\,dy = 1$ and the two-sided Gaussian bounds
$c^{-1} e^{-\Lambda \|y - m_0(x)\|^2} \le r(x, y) \le c e^{-\Lambda^{-1} \|y - m_0(x)\|^2}$
for a continuous drift map $m_0$ of at most linear growth (`letter.tex:467-482`). -/
structure IsEndpointRegular {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [MeasurableSpace C(I, E)]
    (R : Measure C(I, E)) : Prop where
  isProb : IsProbabilityMeasure R
  exists_kernel :
    ∃ (r : E → E → ℝ) (m₀ : E → E) (c Λ A B : ℝ),
      0 < c ∧ 0 < Λ ∧ 0 ≤ A ∧ 0 ≤ B ∧
      Continuous (fun p : E × E ↦ r p.1 p.2) ∧
      Continuous m₀ ∧
      (∀ x, ‖m₀ x‖ ≤ A + B * ‖x‖) ∧
      (∀ x y, c⁻¹ * Real.exp (-Λ * ‖y - m₀ x‖ ^ 2) ≤ r x y ∧
              r x y ≤ c * Real.exp (-Λ⁻¹ * ‖y - m₀ x‖ ^ 2)) ∧
      (∀ x, ∫⁻ y, ENNReal.ofReal (r x y) ∂volume = 1) ∧
      R.map evalEndpoints =
        ((R.map evalZero).prod (volume : Measure E)).withDensity
          (fun p ↦ ENNReal.ofReal (r p.1 p.2))

/-- **Non-vacuity of `IsEndpointRegular`**: the law of linear paths connecting standard Gaussian
Brownian-motion endpoints $(X_0, X_1)$ with $X_0 \sim \mathcal{N}(0, 1)$ and
$X_1 \mid X_0 = x \sim \mathcal{N}(x, 1)$ is endpoint-regular on $C([0,1]; \mathbb{R})$. -/
theorem exists_isEndpointRegular_real :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    ∃ R : Measure C(I, ℝ), IsEndpointRegular R := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  let r : ℝ → ℝ → ℝ := fun x y ↦ gaussianPDFReal x 1 y
  have hr_cont : Continuous (fun p : ℝ × ℝ ↦ r p.1 p.2) := by
    have : (fun p : ℝ × ℝ ↦ r p.1 p.2) = fun p : ℝ × ℝ ↦
        (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (2 * (1 : ℝ≥0))) := by
      ext p; simp [r, gaussianPDFReal_def]
    rw [this]; fun_prop
  have hr_int : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (r x y) ∂volume = 1 := fun x ↦ by
    simpa [r] using lintegral_gaussianPDFReal_eq_one x one_ne_zero
  let P₀₁ : Measure (ℝ × ℝ) :=
    ((gaussianReal 0 1).prod (volume : Measure ℝ)).withDensity (fun p ↦ ENNReal.ofReal (r p.1 p.2))
  have hP₀₁_prob : IsProbabilityMeasure P₀₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hr_cont.measurable.ennreal_ofReal.aemeasurable]
    simp [hr_int]⟩
  have hP₀₁_fst : P₀₁.map Prod.fst = gaussianReal 0 1 := by
    refine Measure.ext fun s hs ↦ ?_
    have hm := hr_cont.measurable.ennreal_ofReal.indicator (measurable_fst hs)
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      ← lintegral_indicator (measurable_fst hs), lintegral_prod _ hm.aemeasurable]
    have hslice : ∀ x : ℝ,
        ∫⁻ y, (Prod.fst ⁻¹' s).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (r p.1 p.2)) (x, y)
          ∂volume = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ s
      · have h : ∀ y : ℝ, (x, y) ∈ Prod.fst ⁻¹' s := fun _ ↦ hx
        simp_rw [Set.indicator_of_mem (h _), Set.indicator_of_mem hx, hr_int x]
      · have h : ∀ y : ℝ, (x, y) ∉ Prod.fst ⁻¹' s := fun _ ↦ hx
        simp_rw [Set.indicator_of_notMem (h _), Set.indicator_of_notMem hx, lintegral_zero]
    simp_rw [hslice]; rw [lintegral_indicator hs, setLIntegral_one]
  let linPath : ℝ × ℝ → C(I, ℝ) := fun p ↦
    ⟨fun t ↦ (1 - (t : ℝ)) * p.1 + (t : ℝ) * p.2, by fun_prop⟩
  have hlin_meas : Measurable linPath :=
    (ContinuousMap.continuous_of_continuous_uncurry linPath (by
      change Continuous fun q : (ℝ × ℝ) × I ↦ (1 - (q.2 : ℝ)) * q.1.1 + (q.2 : ℝ) * q.1.2
      fun_prop)).measurable
  let R : Measure C(I, ℝ) := P₀₁.map linPath
  have hR_prob : IsProbabilityMeasure R := ⟨by
    rw [Measure.map_apply hlin_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hR_end : R.map evalEndpoints = P₀₁ := by
    rw [Measure.map_map measurable_evalEndpoints hlin_meas]
    exact (by ext ⟨x, y⟩ <;> simp [linPath] : evalEndpoints ∘ linPath = id) ▸ Measure.map_id
  have hR_zero : R.map evalZero = gaussianReal 0 1 := by
    rw [Measure.map_map measurable_evalZero hlin_meas]
    exact (by ext ⟨x, y⟩; simp [linPath] : evalZero ∘ linPath = Prod.fst) ▸ hP₀₁_fst
  refine ⟨R, hR_prob, r, id, √(2 * Real.pi), 2, 0, 1,
    Real.sqrt_pos.mpr (by positivity), by norm_num, le_rfl, zero_le_one,
    hr_cont, continuous_id, fun x ↦ by simp, fun x y ↦ ?_, hr_int, by rw [hR_end, hR_zero]⟩
  have hsqrt1 : 1 ≤ √(2 * Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hinv_le : (√(2 * Real.pi))⁻¹ ≤ √(2 * Real.pi) :=
    (inv_le_one_of_one_le₀ hsqrt1).trans hsqrt1
  have hr_eq : r x y = (√(2 * Real.pi))⁻¹ * Real.exp (-(y - x) ^ 2 / 2) := by
    simp [r, gaussianPDFReal_def]
  rw [hr_eq, show ‖y - id x‖ ^ 2 = (y - x) ^ 2 by rw [id_eq, Real.norm_eq_abs, sq_abs]]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - x)]))
      (by positivity),
    mul_le_mul hinv_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)⟩

/-! ### Lemma 3(i): Static reduction -/

/-- **Lemma 3(i) (`\label{lem:static}` — Static reduction, `letter.tex:484-490`)**:
for any probability measure $R$ on $C([0,1]; E)$ and probability marginals $\mu_0, \mu_1$ on $E$,
the dynamic path-space KL infimum equals the static Schrödinger infimum over couplings
$\pi \in \Pi(\mu_0, \mu_1)$ against the endpoint law $R_{01} = \mathrm{Law}_R(X_0, X_1)$. -/
theorem lemma_static_reduction {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]
    (R : Measure C(I, E)) [IsProbabilityMeasure R] (μ₀ μ₁ : Measure E) :
    pathKLInf R μ₀ μ₁ = staticKLInf (R.map evalEndpoints) μ₀ μ₁ := by
  refine le_antisymm ?_ ?_
  · rw [staticKLInf_def]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
    have : IsProbabilityMeasure π := hπ
    by_cases h_ac : π ≪ R.map evalEndpoints
    · let Q : Measure C(I, E) := R.fitLaw evalEndpoints π
      have hQ_map : Q.map evalEndpoints = π :=
        Measure.map_fitLaw_of_absolutelyContinuous measurable_evalEndpoints h_ac
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        have h : (Q.map evalEndpoints) Set.univ = π Set.univ := by rw [hQ_map]
        rw [Measure.map_apply measurable_evalEndpoints MeasurableSet.univ,
          Set.preimage_univ] at h
        exact h.trans measure_univ⟩
      have hQ0 : Q.map evalZero = μ₀ := by
        change Q.map (Prod.fst ∘ evalEndpoints) = μ₀
        rw [← Measure.map_map measurable_fst measurable_evalEndpoints, hQ_map, h0]
      have hQ1 : Q.map evalOne = μ₁ := by
        change Q.map (Prod.snd ∘ evalEndpoints) = μ₁
        rw [← Measure.map_map measurable_snd measurable_evalEndpoints, hQ_map, h1]
      calc
        pathKLInf R μ₀ μ₁ ≤ klDiv Q R :=
          iInf_le_of_le Q (iInf_le_of_le hQ_prob (iInf_le_of_le hQ0 (iInf_le _ hQ1)))
        _ = klDiv π (R.map evalEndpoints) := TauCeti.klDiv_fitLaw measurable_evalEndpoints h_ac
    · rw [klDiv_of_not_ac h_ac]; exact le_top
  · rw [pathKLInf_def]
    refine le_iInf fun Q ↦ le_iInf fun hQ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
    have : IsProbabilityMeasure Q := hQ
    let π : Measure (E × E) := Q.map evalEndpoints
    have hπ_prob : IsProbabilityMeasure π := ⟨by
      rw [Measure.map_apply measurable_evalEndpoints MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hπ0 : π.map Prod.fst = μ₀ := by
      rw [Measure.map_map measurable_fst measurable_evalEndpoints]; exact h0
    have hπ1 : π.map Prod.snd = μ₁ := by
      rw [Measure.map_map measurable_snd measurable_evalEndpoints]; exact h1
    calc
      staticKLInf (R.map evalEndpoints) μ₀ μ₁ ≤ klDiv π (R.map evalEndpoints) :=
        iInf_le_of_le π (iInf_le_of_le hπ_prob (iInf_le_of_le hπ0 (iInf_le _ hπ1)))
      _ ≤ klDiv Q R := klDiv_map_le Q R measurable_evalEndpoints

/-! ### Lemma 3(ii): Point-mass limit -/

private lemma prod_withDensity_right_prob {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (μ : Measure E) [SigmaFinite μ]
    {f : E → ℝ} (hf : Measurable f) (hf1 : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = 1) :
    ν.prod (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
      (ν.prod μ).withDensity (fun p : E × E ↦ ENNReal.ofReal (f p.2)) := by
  have : IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf1]⟩
  have hmeas : Measurable (fun p : E × E ↦ ENNReal.ofReal (f p.2)) :=
    (hf.comp measurable_snd).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hmeas.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  rw [withDensity_apply _ hsx, ← lintegral_indicator hsx]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hm : y ∈ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hm]
  · have hm : y ∉ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hm]

private lemma log_kernel_ratio_bound {E : Type*} [NormedAddCommGroup E]
    {r : E → E → ℝ} {m₀ : E → E} {c Λ A B : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    (hm₀_lin : ∀ x, ‖m₀ x‖ ≤ A + B * ‖x‖)
    (hr_bounds : ∀ x y, c⁻¹ * Real.exp (-Λ * ‖y - m₀ x‖ ^ 2) ≤ r x y ∧
      r x y ≤ c * Real.exp (-Λ⁻¹ * ‖y - m₀ x‖ ^ 2)) :
    (∀ x y, 0 < r x y) ∧
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ x y, |Real.log (r 0 y) - Real.log (r x y)| ≤ C₀ + C₁ * ‖x‖ ^ 2 + C₂ * ‖y‖ ^ 2 := by
  have hr_pos : ∀ x y, 0 < r x y := fun x y ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hc) (Real.exp_pos _)) (hr_bounds x y).1
  have hlog_abs : ∀ x y, |Real.log (r x y)| ≤ |Real.log c| + Λ * ‖y - m₀ x‖ ^ 2 := fun x y ↦ by
    have hlo := Real.log_le_log (mul_pos (inv_pos.mpr hc) (Real.exp_pos _)) (hr_bounds x y).1
    rw [Real.log_mul (inv_pos.mpr hc).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlo
    have hhi := Real.log_le_log (hr_pos x y) (hr_bounds x y).2
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hhi
    have h1 : 0 ≤ Λ⁻¹ * ‖y - m₀ x‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hΛ.le) (sq_nonneg _)
    have h2 : 0 ≤ Λ * ‖y - m₀ x‖ ^ 2 := mul_nonneg hΛ.le (sq_nonneg _)
    rw [abs_le]
    exact ⟨by linarith [neg_le_abs (Real.log c), le_abs_self (Real.log c)],
      by linarith [le_abs_self (Real.log c)]⟩
  have hsq : ∀ x y, ‖y - m₀ x‖ ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 := fun x y ↦ by
    have h1 : ‖y - m₀ x‖ ≤ ‖y‖ + A + B * ‖x‖ := by linarith [norm_sub_le y (m₀ x), hm₀_lin x]
    have h2 : ‖y - m₀ x‖ ^ 2 ≤ (‖y‖ + A + B * ‖x‖) ^ 2 := by gcongr
    nlinarith [h2, sq_nonneg (‖y‖ - A), sq_nonneg (‖y‖ - B * ‖x‖), sq_nonneg (A - B * ‖x‖)]
  refine ⟨hr_pos, 2 * |Real.log c| + 6 * Λ * A ^ 2, 3 * Λ * B ^ 2, 6 * Λ,
    by positivity, by positivity, by positivity, fun x y ↦ ?_⟩
  have h0 := hsq 0 y
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h0
  calc
    |Real.log (r 0 y) - Real.log (r x y)|
      ≤ |Real.log (r 0 y)| + |Real.log (r x y)| := abs_sub _ _
    _ ≤ (|Real.log c| + Λ * ‖y - m₀ 0‖ ^ 2) + (|Real.log c| + Λ * ‖y - m₀ x‖ ^ 2) :=
        add_le_add (hlog_abs 0 y) (hlog_abs x y)
    _ ≤ (|Real.log c| + Λ * (3 * A ^ 2 + 3 * ‖y‖ ^ 2)) +
        (|Real.log c| + Λ * (3 * A ^ 2 + 3 * B ^ 2 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2)) := by
        gcongr; exact hsq x y
    _ = 2 * |Real.log c| + 6 * Λ * A ^ 2 + 3 * Λ * B ^ 2 * ‖x‖ ^ 2 + 6 * Λ * ‖y‖ ^ 2 := by ring

private lemma klDiv_change_of_reference_endpoint {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)]
    {R₀ : Measure E} [IsProbabilityMeasure R₀]
    {r : E → E → ℝ} (hr_cont : Continuous (fun p : E × E ↦ r p.1 p.2))
    (hr_pos : ∀ x y, 0 < r x y) (hr_int : ∀ x, ∫⁻ y, ENNReal.ofReal (r x y) ∂volume = 1)
    {C₀ C₁ C₂ : ℝ} (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hΔ_bound : ∀ x y, |Real.log (r 0 y) - Real.log (r x y)| ≤ C₀ + C₁ * ‖x‖ ^ 2 + C₂ * ‖y‖ ^ 2)
    {π : Measure (E × E)} [IsProbabilityMeasure π]
    (hπ1 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (π.map Prod.fst))
    (hπ2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) (π.map Prod.snd)) :
    let ρ₀ := (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
    let R₀₁ := (R₀.prod (volume : Measure E)).withDensity (fun p ↦ ENNReal.ofReal (r p.1 p.2))
    let Δ : E × E → ℝ := fun p ↦ Real.log (r 0 p.2) - Real.log (r p.1 p.2)
    Integrable Δ π ∧
    (klDiv π R₀₁ ≠ ∞ ↔ klDiv π (R₀.prod ρ₀) ≠ ∞) ∧
    (klDiv π R₀₁ ≠ ∞ → (klDiv π R₀₁).toReal = (klDiv π (R₀.prod ρ₀)).toReal + ∫ p, Δ p ∂π) := by
  intro ρ₀ R₀₁ Δ
  have hr0_cont : Continuous (fun y : E ↦ r 0 y) :=
    hr_cont.comp (continuous_const.prodMk continuous_id)
  have : IsProbabilityMeasure ρ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hr_int 0]⟩
  have : IsProbabilityMeasure R₀₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hr_cont.measurable.ennreal_ofReal.aemeasurable]
    simp [hr_int]⟩
  have hP_eq := prod_withDensity_right_prob R₀ volume hr0_cont.measurable (hr_int 0)
  let w : E × E → ℝ := fun p ↦ Real.log (r p.1 p.2) - Real.log (r 0 p.2)
  have hw_cont : Continuous w :=
    (Continuous.log hr_cont fun p ↦ (hr_pos p.1 p.2).ne').sub
      (Continuous.log (hr0_cont.comp continuous_snd) fun p ↦ (hr_pos 0 p.2).ne')
  have hmr0 : Measurable (fun p : E × E ↦ ENNReal.ofReal (r 0 p.2)) :=
    (hr0_cont.comp continuous_snd).measurable.ennreal_ofReal
  have hmw : Measurable (fun p : E × E ↦ ENNReal.ofReal (Real.exp (w p))) :=
    hw_cont.measurable.exp.ennreal_ofReal
  have hmwn : Measurable (fun p : E × E ↦ ENNReal.ofReal (Real.exp (-w p))) :=
    (hw_cont.neg).measurable.exp.ennreal_ofReal
  have hR₀₁_eq : R₀₁ = (R₀.prod ρ₀).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (w p))) := by
    rw [hP_eq, ← withDensity_mul _ hmr0 hmw]
    dsimp only [R₀₁]; congr 1; ext p
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hr_pos 0 p.2).le, Real.exp_sub,
      Real.exp_log (hr_pos p.1 p.2), Real.exp_log (hr_pos 0 p.2),
      mul_div_cancel₀ _ (hr_pos 0 p.2).ne']
  have hP_eq_R₀₁ : R₀.prod ρ₀ = R₀₁.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-w p))) := by
    rw [hR₀₁_eq, ← withDensity_mul _ hmw hmwn]
    have h1 : (fun p ↦ ENNReal.ofReal (Real.exp (w p))) *
        (fun p ↦ ENNReal.ofReal (Real.exp (-w p))) = 1 := by
      ext p
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
    rw [h1, withDensity_one]
  have hR₀₁_ac : R₀₁ ≪ R₀.prod ρ₀ := hR₀₁_eq ▸ withDensity_absolutelyContinuous _ _
  have hP_ac : R₀.prod ρ₀ ≪ R₀₁ := hP_eq_R₀₁ ▸ withDensity_absolutelyContinuous _ _
  have hπ1' : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) π :=
    (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hπ1
  have hπ2' : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) π :=
    (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hπ2
  have hΔ_int : Integrable Δ π := by
    refine (((integrable_const C₀).add (hπ1'.const_mul C₁)).add (hπ2'.const_mul C₂)).mono'
      (by have : Δ = -w := by ext p; simp [Δ, w]
          rw [this]; exact hw_cont.neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΔ_bound p.1 p.2)
  have hllr_eq : ∀ (hπP : π ≪ R₀.prod ρ₀),
      llr π R₀₁ =ᵐ[π] fun p ↦ llr π (R₀.prod ρ₀) p + Δ p := fun hπP ↦ by
    have h1 : llr R₀₁ (R₀.prod ρ₀) =ᵐ[R₀.prod ρ₀] w :=
      hR₀₁_eq ▸ TauCeti.llr_withDensity_exp hw_cont.measurable.aemeasurable
    filter_upwards [hπP h1, TauCeti.llr_add_llr (hπP.trans hP_ac) hπP] with p hp2 hp3
    have hp3' : llr π R₀₁ p + llr R₀₁ (R₀.prod ρ₀) p = llr π (R₀.prod ρ₀) p := hp3
    simp only [Δ, w] at hp2 ⊢; linarith
  have hiff : klDiv π R₀₁ ≠ ∞ ↔ klDiv π (R₀.prod ρ₀) ≠ ∞ := by
    rw [klDiv_ne_top_iff, klDiv_ne_top_iff]
    refine ⟨fun ⟨hπQ, hintQ⟩ ↦ ?_, fun ⟨hπP, hintP⟩ ↦
      ⟨hπP.trans hP_ac, (hintP.add hΔ_int).congr (hllr_eq hπP).symm⟩⟩
    have hπP : π ≪ R₀.prod ρ₀ := hπQ.trans hR₀₁_ac
    refine ⟨hπP, (hintQ.sub hΔ_int).congr ?_⟩
    filter_upwards [hllr_eq hπP] with p hp; simp only [Pi.sub_apply]; linarith
  refine ⟨hΔ_int, hiff, fun hfin ↦ ?_⟩
  have ⟨hπQ, _⟩ := klDiv_ne_top_iff.mp hfin
  have ⟨hπP, hintP⟩ := klDiv_ne_top_iff.mp (hiff.mp hfin)
  rw [toReal_klDiv_of_measure_eq hπQ (by simp), toReal_klDiv_of_measure_eq hπP (by simp),
    integral_congr_ae (hllr_eq hπP), integral_add hintP hΔ_int]

private lemma uniform_log_ratio_integral_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : E → E → ℝ} (hr_cont : Continuous (fun p : E × E ↦ r p.1 p.2)) (hr_pos : ∀ x y, 0 < r x y)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΔ_bound : ∀ x y, |Real.log (r 0 y) - Real.log (r x y)| ≤ C₀ + C₁ * ‖x‖ ^ 2 + C₂ * ‖y‖ ^ 2)
    {μ₀ : ℝ → Measure E}
    (hμ₀_prob : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (μ₀ ε))
    (hμ₀_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ ‖x‖ ^ 2) (μ₀ ε))
    (hμ₀_sq : Tendsto (fun ε ↦ ∫ x, ‖x‖ ^ 2 ∂(μ₀ ε)) (𝓝[>] 0) (𝓝 0))
    {μ₁ : Measure E} [IsProbabilityMeasure μ₁] (hμ₁_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ₁)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (π : Measure (E × E)), IsProbabilityMeasure π →
        π.map Prod.fst = μ₀ ε → π.map Prod.snd = μ₁ →
        |∫ p, (Real.log (r 0 p.2) - Real.log (r p.1 p.2)) ∂π| ≤ η := by
  let Δ : E → E → ℝ := fun x y ↦ Real.log (r 0 y) - Real.log (r x y)
  have hΔ_cont : Continuous (fun p : E × E ↦ Δ p.1 p.2) :=
    (Continuous.log (hr_cont.comp (continuous_const.prodMk continuous_snd))
      fun p ↦ (hr_pos 0 p.2).ne').sub (Continuous.log hr_cont fun p ↦ (hr_pos p.1 p.2).ne')
  let tail : ℕ → E → ℝ := fun n y ↦
    {y : E | (n : ℝ) < ‖y‖}.indicator (fun y ↦ C₀ + C₂ * ‖y‖ ^ 2) y
  have htail_meas : ∀ n : ℕ, Measurable (tail n) := fun n ↦
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).measurable.indicator
      (isOpen_lt continuous_const continuous_norm).measurableSet
  have htail_bounds : ∀ (n : ℕ) (y : E), 0 ≤ tail n y ∧ tail n y ≤ C₀ + C₂ * ‖y‖ ^ 2 :=
    fun n y ↦ by
      by_cases hy : (n : ℝ) < ‖y‖
      · simp only [tail, Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte]
        exact ⟨by positivity, le_rfl⟩
      · simp only [tail, Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte]
        exact ⟨le_rfl, by positivity⟩
  have htail_dom : Integrable (fun y : E ↦ C₀ + C₂ * ‖y‖ ^ 2) μ₁ :=
    (integrable_const C₀).add (hμ₁_int.const_mul C₂)
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∫ y, tail n y ∂μ₁) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ C₀ + C₂ * ‖y‖ ^ 2)
      (fun n ↦ (htail_meas n).aestronglyMeasurable) htail_dom
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (htail_bounds n y).1]; exact (htail_bounds n y).2)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : ¬ (n : ℝ) < ‖y‖ := not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))
    simp only [tail, Set.indicator, Set.mem_ofPred_eq, hle, ↓reduceIte]
  obtain ⟨M, hM_int⟩ :=
    (htail_tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))).exists
  let S : Set (E × E) := Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : E) (M : ℝ)
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : E) M)
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hS_comp.uniformContinuousOn_of_continuous hΔ_cont.continuousOn) (η / 3) (by linarith)
  let δ : ℝ := min 1 (δ' / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ'_pos)
  have hsmall : ∀ x y : E, ‖x‖ ≤ δ → ‖y‖ ≤ (M : ℝ) → |Δ x y| ≤ η / 3 := fun x y hx hy ↦ by
    have hxyS : (x, y) ∈ S := ⟨by simpa using hx.trans (min_le_left _ _), by simpa using hy⟩
    have h0yS : (0, y) ∈ S := ⟨by simp, by simpa using hy⟩
    have hdist : dist (x, y) (0, y) < δ' := by
      rw [Prod.dist_eq, dist_zero_right, dist_self, max_eq_left (norm_nonneg x)]
      exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ'_pos))
    have hres := hδ' (x, y) hxyS (0, y) h0yS hdist
    have hΔ0 : Δ 0 y = 0 := sub_self _
    rw [hΔ0, Real.dist_eq, sub_zero] at hres; exact hres.le
  let K : ℝ := (C₀ + C₂ * (M : ℝ) ^ 2) / δ ^ 2 + C₁
  have hK_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ∫ x, ‖x‖ ^ 2 ∂(μ₀ ε) ≤ η / 3 := by
    have hmul : Tendsto (fun ε ↦ K * ∫ x, ‖x‖ ^ 2 ∂(μ₀ ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hμ₀_sq.const_mul K
    exact hmul.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hμ₀_prob, hμ₀_int, hK_ev] with ε hprob hε_int hKε
  intro π hπ hπ0 hπ1
  have : IsProbabilityMeasure π := hπ
  have hpt : ∀ p : E × E, |Δ p.1 p.2| ≤ η / 3 + K * ‖p.1‖ ^ 2 + tail M p.2 := fun ⟨x, y⟩ ↦ by
    by_cases hy : (M : ℝ) < ‖y‖
    · have hty : tail M y = C₀ + C₂ * ‖y‖ ^ 2 := by
        simp only [tail, Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte]
      have hC1 : C₁ * ‖x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right
        (by simp only [K, le_add_iff_nonneg_left]; positivity) (sq_nonneg _)
      linarith [hΔ_bound x y]
    · push Not at hy
      by_cases hx : ‖x‖ ≤ δ
      · linarith [hsmall x y hx hy, (htail_bounds M y).1,
          mul_nonneg (by positivity : 0 ≤ K) (sq_nonneg ‖x‖)]
      · push Not at hx
        have h1 : 1 ≤ ‖x‖ ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ_pos)]; nlinarith [norm_nonneg x]
        have hy2 : ‖y‖ ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [norm_nonneg y]
        have hstep : C₀ + C₂ * ‖y‖ ^ 2 ≤ (C₀ + C₂ * (M : ℝ) ^ 2) / δ ^ 2 * ‖x‖ ^ 2 := by
          calc
            C₀ + C₂ * ‖y‖ ^ 2 ≤ (C₀ + C₂ * (M : ℝ) ^ 2) * 1 := by rw [mul_one]; gcongr
            _ ≤ (C₀ + C₂ * (M : ℝ) ^ 2) * (‖x‖ ^ 2 / δ ^ 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (C₀ + C₂ * (M : ℝ) ^ 2) / δ ^ 2 * ‖x‖ ^ 2 := by ring
        have hK_eq : K * ‖x‖ ^ 2 = (C₀ + C₂ * (M : ℝ) ^ 2) / δ ^ 2 * ‖x‖ ^ 2 + C₁ * ‖x‖ ^ 2 := by
          simp only [K]; ring
        linarith [hΔ_bound x y, (htail_bounds M y).1]
  have hπ1_int : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) π :=
    (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp (hπ0 ▸ hε_int)
  have htail_int : Integrable (tail M) μ₁ :=
    htail_dom.mono' (htail_meas M).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (htail_bounds M y).1]; exact (htail_bounds M y).2)
  have hπ2_tail : Integrable (fun p : E × E ↦ tail M p.2) π :=
    (integrable_map_measure (htail_meas M).aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hπ1 ▸ htail_int)
  have hsum_int : Integrable (fun p : E × E ↦ η / 3 + K * ‖p.1‖ ^ 2) π :=
    (integrable_const (η / 3)).add (hπ1_int.const_mul K)
  have hΔ_abs_int : Integrable (fun p : E × E ↦ |Δ p.1 p.2|) π :=
    (hsum_int.add hπ2_tail).mono' hΔ_cont.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt p)
  have hmap1 : ∫ p, ‖p.1‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂(μ₀ ε) := by
    rw [← hπ0, integral_map measurable_fst.aemeasurable (f := fun x : E ↦ ‖x‖ ^ 2) (by fun_prop)]
  have hmap2 : ∫ p, tail M p.2 ∂π = ∫ y, tail M y ∂μ₁ := by
    rw [← hπ1, integral_map measurable_snd.aemeasurable (htail_meas M).aestronglyMeasurable]
  calc
    |∫ p, Δ p.1 p.2 ∂π| ≤ ∫ p, |Δ p.1 p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, (η / 3 + K * ‖p.1‖ ^ 2 + tail M p.2) ∂π :=
        integral_mono hΔ_abs_int (hsum_int.add hπ2_tail) hpt
    _ = η / 3 + K * (∫ x, ‖x‖ ^ 2 ∂(μ₀ ε)) + ∫ y, tail M y ∂μ₁ := by
        rw [integral_add hsum_int hπ2_tail, integral_add (integrable_const _) (hπ1_int.const_mul K),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, hmap1, hmap2]
    _ ≤ η := by linarith

section PointMassLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
  [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]
  (R : Measure C(I, E)) [IsProbabilityMeasure R]
  {r : E → E → ℝ} {m₀ : E → E} {c Λ A B : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
  (hr_cont : Continuous (fun p : E × E ↦ r p.1 p.2))
  (hm₀_lin : ∀ x, ‖m₀ x‖ ≤ A + B * ‖x‖)
  (hr_bounds : ∀ x y, c⁻¹ * Real.exp (-Λ * ‖y - m₀ x‖ ^ 2) ≤ r x y ∧
    r x y ≤ c * Real.exp (-Λ⁻¹ * ‖y - m₀ x‖ ^ 2))
  (hr_int : ∀ x, ∫⁻ y, ENNReal.ofReal (r x y) ∂volume = 1)
  (hR_end : R.map evalEndpoints =
    ((R.map evalZero).prod (volume : Measure E)).withDensity
      (fun p ↦ ENNReal.ofReal (r p.1 p.2)))
  {μ₀ : ℝ → Measure E}
  (hμ₀_prob : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (μ₀ ε))
  (hμ₀_kl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), klDiv (μ₀ ε) (R.map evalZero) ≠ ∞)
  (hμ₀_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ ‖x‖ ^ 2) (μ₀ ε))
  (hμ₀_sq : Tendsto (fun ε ↦ ∫ x, ‖x‖ ^ 2 ∂(μ₀ ε)) (𝓝[>] 0) (𝓝 0))

include hc hΛ hr_cont hm₀_lin hr_bounds hr_int hR_end hμ₀_prob hμ₀_kl hμ₀_int hμ₀_sq

/-- **Lemma 3(ii) — Single-target point-mass limit (`\label{lem:static}`, `letter.tex:491-509`)**:
for an endpoint-regular reference law $R$ on $C([0,1]; E)$ with transition density $r(x, y)$ and
pinned terminal law $\rho_0(dy) = r(0, y)\,dy$, if $\mu_0^\varepsilon$ concentrates at $0$ in $L^2$
with $\mathrm{KL}(\mu_0^\varepsilon \| R_0) < \infty$, and $\mu_1$ has finite second moment and
$\mathrm{KL}(\mu_1 \| \rho_0) < \infty$, then
$I_R(\mu_0^\varepsilon, \mu_1) - \mathrm{KL}(\mu_0^\varepsilon \| R_0) \to
\mathrm{KL}(\mu_1 \| \rho_0)$ as $\varepsilon \downarrow 0$. -/
theorem lemma_point_mass_limit_single
    (μ₁ : Measure E) [IsProbabilityMeasure μ₁]
    (hμ₁_kl : klDiv μ₁ ((volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))) ≠ ∞)
    (hμ₁_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ₁) :
    let ρ₀ := (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
    Tendsto (fun ε ↦ (pathKLInf R (μ₀ ε) μ₁).toReal - (klDiv (μ₀ ε) (R.map evalZero)).toReal)
      (𝓝[>] 0) (𝓝 (klDiv μ₁ ρ₀).toReal) := by
  let R₀ := R.map evalZero
  let ρ₀ := (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
  have : IsProbabilityMeasure R₀ := ⟨by
    rw [Measure.map_apply measurable_evalZero MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hr_int 0]⟩
  obtain ⟨hr_pos, C₀, C₁, C₂, hC₀, hC₁, hC₂, hΔ_bound⟩ :=
    log_kernel_ratio_bound hc hΛ hm₀_lin hr_bounds
  rw [Metric.tendsto_nhds]
  intro η hη
  have hbound := uniform_log_ratio_integral_bound hr_cont hr_pos hC₀ hC₁ hC₂ hΔ_bound
    hμ₀_prob hμ₀_int hμ₀_sq hμ₁_int (half_pos hη)
  filter_upwards [hμ₀_prob, hμ₀_kl, hμ₀_int, hbound] with ε hprob hklε hintε hηε
  have : IsProbabilityMeasure (μ₀ ε) := hprob
  have hred := lemma_static_reduction R (μ₀ ε) μ₁
  let π₀ := (μ₀ ε).prod μ₁
  have hπ₀_fst : π₀.map Prod.fst = μ₀ ε := by simp [π₀, Measure.map_fst_prod]
  have hπ₀_snd : π₀.map Prod.snd = μ₁ := by simp [π₀, Measure.map_snd_prod]
  have hcor₀ := klDiv_change_of_reference_endpoint (R₀ := R₀) hr_cont hr_pos hr_int
    hC₀ hC₁ hC₂ hΔ_bound (π := π₀) (hπ₀_fst ▸ hintε) (hπ₀_snd ▸ hμ₁_int)
  have hprod_kl : klDiv π₀ (R₀.prod ρ₀) = klDiv (μ₀ ε) R₀ + klDiv μ₁ ρ₀ := by
    rw [klDiv_prod_eq_mutualInfo_add, Measure.fst, Measure.snd, hπ₀_fst, hπ₀_snd]
    have : mutualInfo π₀ = 0 := by
      rw [mutualInfo_def, Measure.fst, Measure.snd, hπ₀_fst, hπ₀_snd, klDiv_self]
    rw [this, zero_add]
  have hπ₀_fin : klDiv π₀ (R.map evalEndpoints) ≠ ∞ := by
    rw [hR_end]; exact hcor₀.2.1.mpr (by rw [hprod_kl]; exact ENNReal.add_ne_top.mpr ⟨hklε, hμ₁_kl⟩)
  have hpath_le : pathKLInf R (μ₀ ε) μ₁ ≤ klDiv π₀ (R.map evalEndpoints) := by
    rw [hred, staticKLInf_def]
    exact iInf_le_of_le π₀ (iInf_le_of_le inferInstance
      (iInf_le_of_le hπ₀_fst (iInf_le _ hπ₀_snd)))
  have hpath_fin : pathKLInf R (μ₀ ε) μ₁ ≠ ∞ := ne_top_of_le_ne_top hπ₀_fin hpath_le
  have hupper : (pathKLInf R (μ₀ ε) μ₁).toReal ≤
      (klDiv (μ₀ ε) R₀).toReal + (klDiv μ₁ ρ₀).toReal + η / 2 := by
    have h1 := ENNReal.toReal_mono hπ₀_fin hpath_le
    have h2 : (klDiv π₀ (R.map evalEndpoints)).toReal =
        (klDiv (μ₀ ε) R₀).toReal + (klDiv μ₁ ρ₀).toReal +
          ∫ p, (Real.log (r 0 p.2) - Real.log (r p.1 p.2)) ∂π₀ := by
      rw [hR_end, hcor₀.2.2 (hR_end ▸ hπ₀_fin), hprod_kl, ENNReal.toReal_add hklε hμ₁_kl]
    linarith [(abs_le.mp (hηε π₀ inferInstance hπ₀_fst hπ₀_snd)).2]
  have hlower : (klDiv (μ₀ ε) R₀).toReal + (klDiv μ₁ ρ₀).toReal - η / 2 ≤
      (pathKLInf R (μ₀ ε) μ₁).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hpath_fin, hred, staticKLInf_def]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
    have : IsProbabilityMeasure π := hπ
    by_cases hfin : klDiv π (R.map evalEndpoints) = ∞
    · rw [hfin]; exact le_top
    · have hcor := klDiv_change_of_reference_endpoint (R₀ := R₀) hr_cont hr_pos hr_int
        hC₀ hC₁ hC₂ hΔ_bound (π := π) (h0 ▸ hintε) (h1 ▸ hμ₁_int)
      have hge_real : (klDiv (μ₀ ε) R₀).toReal + (klDiv μ₁ ρ₀).toReal ≤
          (klDiv π (R₀.prod ρ₀)).toReal := by
        rw [← ENNReal.toReal_add hklε hμ₁_kl]
        refine ENNReal.toReal_mono (hcor.2.1.mp (hR_end ▸ hfin)) ?_
        rw [klDiv_prod_eq_mutualInfo_add, Measure.fst, Measure.snd, h0, h1, add_assoc]
        exact le_add_self
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr (by
        rw [hR_end, hcor.2.2 (hR_end ▸ hfin)]
        linarith [(abs_le.mp (hηε π hπ h0 h1)).1])
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Lemma 3(ii) (`\label{lem:static}`, `\eqref{eq:pm-limit}`, `letter.tex:491-499`)**:
for two targets $\mu_1, \mu_1^*$ with finite second moment and finite KL relative to the pinned
terminal law $\rho_0(dy) = r(0, y)\,dy$, the initial-marginal KL cancels upon subtraction:
$I_R(\mu_0^\varepsilon, \mu_1) - I_R(\mu_0^\varepsilon, \mu_1^*) \to
\mathrm{KL}(\mu_1 \| \rho_0) - \mathrm{KL}(\mu_1^* \| \rho_0)$ as $\varepsilon \downarrow 0$. -/
theorem lemma_point_mass_limit_sub
    (μ₁ μ₁' : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₁']
    (hμ₁_kl : klDiv μ₁ ((volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))) ≠ ∞)
    (hμ₁_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ₁)
    (hμ₁'_kl : klDiv μ₁' ((volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))) ≠ ∞)
    (hμ₁'_int : Integrable (fun y ↦ ‖y‖ ^ 2) μ₁') :
    let ρ₀ := (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
    Tendsto (fun ε ↦ (pathKLInf R (μ₀ ε) μ₁).toReal - (pathKLInf R (μ₀ ε) μ₁').toReal)
      (𝓝[>] 0) (𝓝 ((klDiv μ₁ ρ₀).toReal - (klDiv μ₁' ρ₀).toReal)) := by
  have h1 := lemma_point_mass_limit_single R hc hΛ hr_cont hm₀_lin hr_bounds hr_int hR_end
    hμ₀_prob hμ₀_kl hμ₀_int hμ₀_sq μ₁ hμ₁_kl hμ₁_int
  have h2 := lemma_point_mass_limit_single R hc hΛ hr_cont hm₀_lin hr_bounds hr_int hR_end
    hμ₀_prob hμ₀_kl hμ₀_int hμ₀_sq μ₁' hμ₁'_kl hμ₁'_int
  exact (h1.sub h2).congr fun _ ↦ by ring

end PointMassLimit

/-! ### One-dimensional Gaussian specialization helpers -/

/-- Every real Gaussian measure $\mathcal{N}(m, v)$ has an integrable squared norm. -/
theorem integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (gaussianReal m v) :=
  (InformationTheory.integrable_sub_sq_of_memLp_two
    (P := gaussianReal m v) (memLp_id_gaussianReal 2) 0).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- The second moment of a centred real Gaussian $\mathcal{N}(0, v)$ equals $v$. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, ‖x‖ ^ 2 ∂(gaussianReal 0 v) = v := by
  have hrew : (fun x : ℝ ↦ ‖x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [hrew, TauCeti.Probability.integral_sq_gaussianReal]; simp

/-- **Gaussian-vs-density KL identity (`letter.tex:581-583`)**:
for any $m \in \mathbb{R}$, $s^2 > 0$, and positive continuous probability density $\rho$ on
$\mathbb{R}$ with at most quadratic $|\log \rho|$, $\mathrm{KL}(\mathcal{N}(m, s^2) \| \rho)$ is
finite and equals
$-\frac{1}{2}\log(2\pi s^2) - \frac{1}{2} - \mathbb{E}_{\mathcal{N}(m, s^2)}[\log \rho(Y)]$. -/
theorem klDiv_gaussianReal_withDensity_eq (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ y, 0 < ρ y) (hρ_cont : Continuous ρ)
    (hρ_int : ∫⁻ y, ENNReal.ofReal (ρ y) ∂volume = 1)
    (hρ_bound : ∃ A B : ℝ, ∀ y, |Real.log (ρ y)| ≤ A + B * y ^ 2) :
    let v : ℝ≥0 := ⟨sSq, hsSq.le⟩
    let ρ₀ : Measure ℝ := (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (ρ y))
    klDiv (gaussianReal m v) ρ₀ ≠ ∞ ∧
    (klDiv (gaussianReal m v) ρ₀).toReal =
      -2⁻¹ * Real.log (2 * Real.pi * sSq) - 2⁻¹ - ∫ y, Real.log (ρ y) ∂(gaussianReal m v) := by
  intro v ρ₀
  have hv_coe : (v : ℝ) = sSq := rfl
  have hv_ne : v ≠ 0 := fun hv0 ↦ hsSq.ne' (by rw [← hv_coe, hv0]; rfl)
  have : IsProbabilityMeasure ρ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hρ_int]⟩
  let f : ℝ → ℝ := fun y ↦ Real.log (gaussianPDFReal m v y) - Real.log (ρ y)
  have hf_meas : Measurable f :=
    ((measurable_gaussianPDFReal m v).log).sub (hρ_cont.measurable.log)
  have hμ_eq : gaussianReal m v = ρ₀.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (f y))) := by
    rw [gaussianReal_of_var_ne_zero m hv_ne, gaussianPDF_def,
      ← withDensity_mul _ hρ_cont.measurable.ennreal_ofReal hf_meas.exp.ennreal_ofReal]
    congr 1; ext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ_pos y).le, Real.exp_sub,
      Real.exp_log (gaussianPDFReal_pos m v y hv_ne), Real.exp_log (hρ_pos y),
      mul_div_cancel₀ _ (hρ_pos y).ne']
  have hμ_ac : gaussianReal m v ≪ ρ₀ := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hllr_ae : llr (gaussianReal m v) ρ₀ =ᵐ[gaussianReal m v] f :=
    hμ_ac (hμ_eq ▸ TauCeti.llr_withDensity_exp hf_meas.aemeasurable)
  have hlog_gauss : ∀ y : ℝ,
      Real.log (gaussianPDFReal m v y) =
        -2⁻¹ * Real.log (2 * Real.pi * sSq) - (y - m) ^ 2 / (2 * sSq) := fun y ↦ by
    have hpos : 0 < 2 * Real.pi * sSq := by positivity
    rw [gaussianPDFReal_def, hv_coe,
      Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt hpos.le, Real.log_exp]
    ring
  have hsub_int : Integrable (fun y : ℝ ↦ (y - m) ^ 2 / (2 * sSq)) (gaussianReal m v) :=
    (InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m).div_const _
  have hlog_ρ_int : Integrable (fun y : ℝ ↦ Real.log (ρ y)) (gaussianReal m v) := by
    obtain ⟨A, B, hAB⟩ := hρ_bound
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal m v) := by
      simpa [Real.norm_eq_abs, sq_abs] using integrable_sq_gaussianReal m v
    refine ((integrable_const |A|).add (hsq.const_mul |B|)).mono'
      (Continuous.log hρ_cont fun y ↦ (hρ_pos y).ne').aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hAB y).trans (add_le_add (le_abs_self A)
      (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg y)))
  have hf_eq : f = fun y ↦
      -2⁻¹ * Real.log (2 * Real.pi * sSq) - (y - m) ^ 2 / (2 * sSq) - Real.log (ρ y) := by
    ext y; simp [f, hlog_gauss]
  have hleft_int : Integrable
      (fun y : ℝ ↦ -2⁻¹ * Real.log (2 * Real.pi * sSq) - (y - m) ^ 2 / (2 * sSq))
      (gaussianReal m v) := (integrable_const _).sub hsub_int
  have hf_int : Integrable f (gaussianReal m v) := hf_eq ▸ hleft_int.sub hlog_ρ_int
  refine ⟨klDiv_ne_top hμ_ac (hf_int.congr hllr_ae.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hμ_ac (by simp), integral_congr_ae hllr_ae, hf_eq]
  dsimp only
  rw [integral_sub hleft_int hlog_ρ_int, integral_sub (integrable_const _) hsub_int,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_div]
  have hvar : ∫ y : ℝ, (y - m) ^ 2 ∂(gaussianReal m v) = sSq := by
    simpa [hv_coe] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
  rw [hvar, show sSq / (2 * sSq) = 2⁻¹ by field_simp [hsSq.ne']]

end Papers.arxiv_2609_27250
