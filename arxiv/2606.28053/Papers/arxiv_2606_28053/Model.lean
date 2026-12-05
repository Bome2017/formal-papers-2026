module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajita Chandak, Kathryn Dullerud, "Global
   convergence analysis of mixtures of Exponential densities", arXiv:2606.28053 (v1),
   https://arxiv.org/abs/2606.28053v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Hyperexponential.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Balanced Two-Component Exponential Mixture Model and Closed-Form EM Updates

This module formalizes the data-generating model, latent-variable joint distribution, Bayes
posterior responsibility, complete-data log-likelihood, expected complete-data log-likelihood
($Q$-function), and closed-form Expectation-Maximization (EM) updates for a balanced two-component
mixture of exponential densities
$$P_{\beta^*} = \tfrac{1}{2}\mathrm{Exp}(\beta^*) + \tfrac{1}{2}\mathrm{Exp}(\beta^*/\alpha)$$
with scale parameter $\beta^* > 0$ and separation ratio $\alpha > 1$.

## Main declarations

* `balancedSimplex`, `expMixRates`, `expMixMeasure`, `jointExpMixMeasure`, `jointMixDensityReal`:
  canonical `TauCeti.Probability.hyperexponentialMeasure` and `Measure.bind` representations of the
  marginal and joint distributions of $(X, Z)$.
* `IsExpMixSample`, `IsExpMixStream`: i.i.d. data-generating model (`Assumption` DGP).
* `bayesResponsibility`, `condExp_latent_ae_eq_bayesResponsibility`: E-step posterior
  $\mathbb{P}_{\beta}(Z = 1 \mid X = x) = (1 + \alpha e^{(1-\alpha)x/\beta})^{-1}$ verified both
  as a density ratio and as a `MeasureTheory.condExp` conditional expectation.
* `completeLogLik`, `emQFunction`, `emKernel`, `empiricalEMStep`, `empiricalEMIterate`,
  `emAlgorithm`, `popEMOperator`, `popEMIterate`, `kappaAlpha`, `alphaMax`: EM objective,
  algorithmic recursion, population operator, and contraction threshold.
* `prop_closed_form_maximizer`, `prop_closed_form_as_limit`: unique global maximization of the
  $Q$-function at the closed-form M-step update and almost-sure strong-law convergence of the
  finite-sample EM operator to the population EM operator (`Proposition prop:closed_form`).

## Source correspondence

* `main.tex` (`arXiv:2606.28053v1`):
  * `\label{sec:fmms}`, `\label{eq:mix_density}`: `balancedSimplex`,
    `expMixRates`, `expMixMeasure`, `jointExpMixMeasure`, `jointMixDensityReal`.
  * `\label{sec:em}`, `\label{alg:EM}`: `completeLogLik`, `emQFunction`, `empiricalEMIterate`,
    `emAlgorithm`.
  * `\label{as:dgp}`: `IsExpMixSample`, `IsExpMixStream`.
  * `\label{prop:closed_form}`, `\label{eq:beta_pop}`: `empiricalEMStep`,
    `popEMOperator`, `prop_closed_form_maximizer`, `prop_closed_form_as_limit`.
  * `\label{thm:pop_recursion}`, `\label{cor:pop_conv}`: `kappaAlpha`, `alphaMax`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity Function MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28053

/-! ### Balanced Two-Component Exponential Mixture Carrier -/

/-- Balanced mixing weights $(1/2, 1/2)$ on `Bool` (`true` for the component of scale $\beta$,
`false` for the component of scale $\beta / \alpha$). -/
def balancedSimplex : StdSimplex ℝ≥0 Bool where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : ℝ≥0))
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_bool]
    norm_num

/-- Evaluation of `balancedSimplex.weights` at any component label. -/
@[simp, grind =]
lemma balancedSimplex_weights (z : Bool) : balancedSimplex.weights z = (1 / 2 : ℝ≥0) := rfl

/-- Rate parameters $(1/\beta, \alpha/\beta)$ corresponding to exponential scale parameters
$(\beta, \beta/\alpha)$ on `Bool`. -/
def expMixRates (α β : ℝ) : Bool → ℝ :=
  fun z ↦ if z then β⁻¹ else α * β⁻¹

/-- Definitional expansion of `expMixRates`. -/
lemma expMixRates_def (α β : ℝ) (z : Bool) :
    expMixRates α β z = if z then β⁻¹ else α * β⁻¹ := rfl

/-- Rate of the first component (`true`, scale $\beta$). -/
@[simp, grind =]
lemma expMixRates_true (α β : ℝ) : expMixRates α β true = β⁻¹ := rfl

/-- Rate of the second component (`false`, scale $\beta/\alpha$). -/
@[simp, grind =]
lemma expMixRates_false (α β : ℝ) : expMixRates α β false = α * β⁻¹ := rfl

/-- Positivity of all component rates when $\alpha > 0$ and $\beta > 0$. -/
lemma expMixRates_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : Bool) :
    0 < expMixRates α β z := by
  cases z
  · simp only [expMixRates_false]; positivity
  · simp only [expMixRates_true, inv_pos]; exact hβ

/-- Marginal distribution $P_\beta = \frac{1}{2}\mathrm{Exp}(\beta) +
\frac{1}{2}\mathrm{Exp}(\beta/\alpha)$ realized via
`TauCeti.Probability.hyperexponentialMeasure`. -/
def expMixMeasure (α β : ℝ) : Measure ℝ :=
  TauCeti.Probability.hyperexponentialMeasure balancedSimplex (expMixRates α β)

/-- Definitional expansion of `expMixMeasure`. -/
lemma expMixMeasure_def (α β : ℝ) :
    expMixMeasure α β =
      TauCeti.Probability.hyperexponentialMeasure balancedSimplex (expMixRates α β) := rfl

/-- Explicit weighted-sum decomposition of `expMixMeasure` for $\alpha > 0$ and $\beta > 0$. -/
lemma expMixMeasure_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    expMixMeasure α β =
      (1 / 2 : ℝ≥0∞) • expMeasure β⁻¹ + (1 / 2 : ℝ≥0∞) • expMeasure (α * β⁻¹) := by
  rw [expMixMeasure_def,
    TauCeti.Probability.hyperexponentialMeasure_of_pos (fun z _ ↦ expMixRates_pos hα hβ z),
    Fintype.sum_bool]
  simp only [balancedSimplex_weights, expMixRates_true, expMixRates_false]
  norm_num

/-- `expMixMeasure α β` is a probability measure whenever $\alpha > 0$ and $\beta > 0$. -/
theorem isProbabilityMeasure_expMixMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (expMixMeasure α β) :=
  TauCeti.Probability.isProbabilityMeasure_hyperexponentialMeasure
    (fun z _ ↦ expMixRates_pos hα hβ z)

/-- Samples from `expMixMeasure α β` are almost surely strictly positive. -/
theorem ae_pos_expMixMeasure (α β : ℝ) : ∀ᵐ x ∂expMixMeasure α β, 0 < x :=
  TauCeti.Probability.ae_pos_hyperexponentialMeasure balancedSimplex (expMixRates α β)

/-- First moment $\mathbb{E}_\beta[X] = \frac{(\alpha + 1)\beta}{2\alpha}$. -/
theorem integral_id_expMixMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂expMixMeasure α β = (α + 1) * β / (2 * α) := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α β z :=
    fun z _ ↦ expMixRates_pos hα hβ z
  have hint : Integrable (fun x : ℝ ↦ x) (expMixMeasure α β) := by
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
  rw [expMixMeasure_def, TauCeti.Probability.integral_hyperexponentialMeasure hr hint,
    Fintype.sum_bool]
  simp only [balancedSimplex_weights, expMixRates_true, expMixRates_false, smul_eq_mul]
  rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hβ),
    TauCeti.Probability.integral_id_expMeasure (mul_pos hα (inv_pos.mpr hβ))]
  push_cast
  field_simp [hα.ne', hβ.ne']

/-- Second moment $\mathbb{E}_\beta[X^2] = \beta^2 (1 + \alpha^{-2})$. -/
theorem integral_sq_expMixMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ^ 2 ∂expMixMeasure α β = β ^ 2 * (1 + α⁻¹ ^ 2) := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α β z :=
    fun z _ ↦ expMixRates_pos hα hβ z
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (expMixMeasure α β) := by
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    exact TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 2
  rw [expMixMeasure_def, TauCeti.Probability.integral_hyperexponentialMeasure hr hint,
    Fintype.sum_bool]
  simp only [balancedSimplex_weights, expMixRates_true, expMixRates_false, smul_eq_mul]
  rw [TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr hβ),
    TauCeti.Probability.integral_sq_expMeasure (mul_pos hα (inv_pos.mpr hβ))]
  push_cast
  field_simp [hα.ne', hβ.ne']

/-! ### Latent-Variable Joint Model and Bayes Posterior Responsibility -/

/-- Joint density $p_\beta(x, z) = (e^{-x/\beta}/\beta)^z (\alpha e^{-x\alpha/\beta}/\beta)^{1-z}$
for $x > 0$ (and $0$ for $x \le 0$). -/
def jointMixDensityReal (α β x : ℝ) (z : Bool) : ℝ :=
  if 0 < x then
    if z then Real.exp (-x / β) / β else α * Real.exp (-x * α / β) / β
  else 0

/-- Definitional expansion of `jointMixDensityReal`. -/
lemma jointMixDensityReal_def (α β x : ℝ) (z : Bool) :
    jointMixDensityReal α β x z =
      if 0 < x then
        if z then Real.exp (-x / β) / β else α * Real.exp (-x * α / β) / β
      else 0 := rfl

/-- Joint distribution of $(Z, X)$ generated by $Z \sim \mathrm{Ber}(1/2)$ and
$X \mid (Z = z) \sim \mathrm{Exp}(\mathrm{rate}(z))$ via `Measure.bind`. -/
def jointExpMixMeasure (α β : ℝ) : Measure (Bool × ℝ) :=
  (TauCeti.Probability.categoricalMeasure balancedSimplex).bind
    (fun z ↦ (expMeasure (expMixRates α β z)).map (fun x ↦ (z, x)))

/-- Definitional expansion of `jointExpMixMeasure`. -/
lemma jointExpMixMeasure_def (α β : ℝ) :
    jointExpMixMeasure α β =
      (TauCeti.Probability.categoricalMeasure balancedSimplex).bind
        (fun z ↦ (expMeasure (expMixRates α β z)).map (fun x ↦ (z, x))) := rfl

/-- `jointExpMixMeasure α β` is a probability measure when $\alpha > 0$ and $\beta > 0$. -/
theorem isProbabilityMeasure_jointExpMixMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (jointExpMixMeasure α β) := by
  constructor
  rw [jointExpMixMeasure_def, Measure.bind_apply MeasurableSet.univ
    Measurable.of_discrete.aemeasurable, lintegral_fintype, Fintype.sum_bool]
  simp only [TauCeti.Probability.categoricalMeasure_singleton, balancedSimplex_weights]
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (expMixRates_pos hα hβ true)
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (expMixRates_pos hα hβ false)
  simp only [measure_univ, one_mul, one_div]
  exact_mod_cast (by norm_num : (2⁻¹ + 2⁻¹ : ℝ≥0) = 1)

/-- The second marginal of `jointExpMixMeasure α β` is `expMixMeasure α β`. -/
theorem jointExpMixMeasure_map_snd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (jointExpMixMeasure α β).map Prod.snd = expMixMeasure α β := by
  rw [jointExpMixMeasure_def,
    Measure.map_bind Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable,
    expMixMeasure_def,
    TauCeti.Probability.hyperexponentialMeasure_eq_bind (fun z _ ↦ expMixRates_pos hα hβ z)]
  congr 1
  ext z : 1
  rw [Measure.map_map (measurable_snd : Measurable (Prod.snd : Bool × ℝ → ℝ))
    (measurable_prodMk_left : Measurable (fun x : ℝ ↦ (z, x)))]
  simp [Function.comp_def]

/-- Bayes posterior responsibility $\mathbb{P}_\beta(Z = 1 \mid X = x) =
(1 + \alpha e^{(1-\alpha)x/\beta})^{-1}$. -/
def bayesResponsibility (α β x : ℝ) : ℝ :=
  (1 + α * Real.exp ((1 - α) * x / β))⁻¹

/-- Definitional expansion of `bayesResponsibility`. -/
lemma bayesResponsibility_def (α β x : ℝ) :
    bayesResponsibility α β x = (1 + α * Real.exp ((1 - α) * x / β))⁻¹ := rfl

/-- Density-ratio form of Bayes' formula:
$$\mathbb{P}_\beta(Z=1 \mid X=x) =
\frac{\frac{1}{2}\frac{e^{-x/\beta}}{\beta}}
{\frac{1}{2}\frac{e^{-x/\beta}}{\beta} + \frac{1}{2}\frac{\alpha e^{-x\alpha/\beta}}{\beta}}.$$ -/
theorem bayesResponsibility_eq_density_ratio {α β x : ℝ} (hβ : 0 < β) :
    bayesResponsibility α β x =
      (Real.exp (-x / β) / (2 * β)) /
        (Real.exp (-x / β) / (2 * β) + α * Real.exp (-x * α / β) / (2 * β)) := by
  rw [bayesResponsibility_def]
  have hhexp : Real.exp (-x / β) ≠ 0 := Real.exp_ne_zero _
  have h2β : (2 * β : ℝ) ≠ 0 := by positivity
  have hexp_split : Real.exp (-x * α / β) = Real.exp (-x / β) * Real.exp ((1 - α) * x / β) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  field_simp [hhexp, h2β]

/-- `bayesResponsibility α β x` lies strictly in $(0, 1)$ whenever $\alpha > 0$. -/
theorem bayesResponsibility_mem_Ioo {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    bayesResponsibility α β x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bayesResponsibility_def]
  have hpos : 0 < α * Real.exp ((1 - α) * x / β) := mul_pos hα (Real.exp_pos _)
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [inv_lt_one_iff₀]
  exact Or.inr (by linarith)

/-- For $\alpha > 1$, $\beta > 0$, and $x \ge 0$,
$(1 + \alpha)^{-1} \le \mathbb{P}_\beta(Z=1 \mid X=x) \le 1$. -/
theorem bayesResponsibility_bounds {α β x : ℝ} (hα : 1 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    (1 + α)⁻¹ ≤ bayesResponsibility α β x ∧ bayesResponsibility α β x ≤ 1 := by
  refine ⟨?_, (bayesResponsibility_mem_Ioo (by linarith) β x).2.le⟩
  rw [bayesResponsibility_def]
  have hnonpos : (1 - α) * x / β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) hβ.le
  have hexp : Real.exp ((1 - α) * x / β) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
  have hpos : 0 < 1 + α * Real.exp ((1 - α) * x / β) := by
    have := mul_pos (by linarith : 0 < α) (Real.exp_pos ((1 - α) * x / β))
    linarith
  exact inv_anti₀ hpos (by nlinarith)

private lemma setIntegral_snd_preimage_jointExpMixMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {B : Set ℝ} (hB : MeasurableSet B) (φ : Bool × ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bdd : ∀ p, |φ p| ≤ 1) :
    ∫ p in Prod.snd ⁻¹' B, φ p ∂jointExpMixMeasure α β =
      (1 / 2 : ℝ) * ∫ x in B, φ (true, x) ∂expMeasure β⁻¹ +
        (1 / 2 : ℝ) * ∫ x in B, φ (false, x) ∂expMeasure (α * β⁻¹) := by
  let _ : IsProbabilityMeasure (jointExpMixMeasure α β) :=
    isProbabilityMeasure_jointExpMixMeasure hα hβ
  have hφ_int : Integrable φ (jointExpMixMeasure α β) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd p)
  rw [← integral_indicator (measurable_snd hB)]
  have hmeas_bind : AEMeasurable (fun z : Bool ↦
      (expMeasure (expMixRates α β z)).map (fun x ↦ (z, x)))
      (TauCeti.Probability.categoricalMeasure balancedSimplex) :=
    Measurable.of_discrete.aemeasurable
  rw [jointExpMixMeasure_def,
    Measure.integral_bind hmeas_bind (hφ_int.indicator (measurable_snd hB)),
    TauCeti.Probability.integral_categoricalMeasure, Fintype.sum_bool]
  simp only [balancedSimplex_weights, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    smul_eq_mul, expMixRates_true, expMixRates_false]
  congr 1
  · congr 1
    rw [integral_map measurable_prodMk_left.aemeasurable
      ((hφ_meas.indicator (measurable_snd hB)).aestronglyMeasurable)]
    have hind : (fun x ↦ (Prod.snd ⁻¹' B).indicator φ (true, x)) =
        B.indicator (fun x ↦ φ (true, x)) := by
      ext x; by_cases hx : x ∈ B <;> simp [hx]
    rw [hind, integral_indicator hB]
  · congr 1
    rw [integral_map measurable_prodMk_left.aemeasurable
      ((hφ_meas.indicator (measurable_snd hB)).aestronglyMeasurable)]
    have hind : (fun x ↦ (Prod.snd ⁻¹' B).indicator φ (false, x)) =
        B.indicator (fun x ↦ φ (false, x)) := by
      ext x; by_cases hx : x ∈ B <;> simp [hx]
    rw [hind, integral_indicator hB]

/-- Measure-theoretic conditional expectation characterization of the E-step responsibility:
under `jointExpMixMeasure α β`, `condExp` of $\mathbf{1}_{Z=\mathrm{true}}$ given $X$ agrees
almost everywhere with `bayesResponsibility α β X`. -/
theorem condExp_latent_ae_eq_bayesResponsibility {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (jointExpMixMeasure α β)[fun p : Bool × ℝ ↦ if p.1 then (1 : ℝ) else 0 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[jointExpMixMeasure α β]
      fun p ↦ bayesResponsibility α β p.2 := by
  let _ : IsProbabilityMeasure (jointExpMixMeasure α β) :=
    isProbabilityMeasure_jointExpMixMeasure hα hβ
  have h1_meas : Measurable (fun x : ℝ ↦ bayesResponsibility α β x) :=
    Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).div_const β))))
  have hmX : MeasurableSpace.comap (Prod.snd : Bool × ℝ → ℝ) inferInstance ≤
      Prod.instMeasurableSpace :=
    (measurable_snd (α := Bool) (β := ℝ)).comap_le
  have hmeas_g : StronglyMeasurable[MeasurableSpace.comap (Prod.snd : Bool × ℝ → ℝ) inferInstance]
      (fun p : Bool × ℝ ↦ bayesResponsibility α β p.2) :=
    (h1_meas.comp (@Measurable.of_comap_le (Bool × ℝ) ℝ
      (MeasurableSpace.comap (Prod.snd : Bool × ℝ → ℝ) inferInstance) inferInstance
      Prod.snd le_rfl)).stronglyMeasurable
  have hint_f : Integrable (fun p : Bool × ℝ ↦ if p.1 then (1 : ℝ) else 0)
      (jointExpMixMeasure α β) :=
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        measurable_fst).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by split_ifs <;> simp)
  have hint_g : Integrable (fun p : Bool × ℝ ↦ bayesResponsibility α β p.2)
      (jointExpMixMeasure α β) :=
    Integrable.of_bound (hmeas_g.mono hmX).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        have hb := bayesResponsibility_mem_Ioo hα β p.2
        rw [Real.norm_eq_abs, abs_of_pos hb.1]
        exact hb.2.le)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmX hint_f
    (fun s _ _ ↦ hint_g.integrableOn) ?_ hmeas_g.aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ _
  rw [setIntegral_snd_preimage_jointExpMixMeasure hα hβ hB
      (fun p ↦ bayesResponsibility α β p.2) (h1_meas.comp measurable_snd)
      (fun p ↦ by
        have hb := bayesResponsibility_mem_Ioo hα β p.2
        rw [abs_of_pos hb.1]; exact hb.2.le),
    setIntegral_snd_preimage_jointExpMixMeasure hα hβ hB
      (fun p ↦ if p.1 then (1 : ℝ) else 0)
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        measurable_fst)
      (fun p ↦ by split_ifs <;> simp)]
  simp only [Bool.false_eq_true, ↓reduceIte, integral_zero, mul_zero, add_zero]
  have hr1 : 0 < β⁻¹ := inv_pos.mpr hβ
  have hr0 : 0 < α * β⁻¹ := mul_pos hα hr1
  have hpdf_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
      exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
    have h1 : ENNReal.ofReal (exponentialPDFReal r x) =
        ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-(r * x)) else 0) := by
      rw [← exponentialPDF, exponentialPDF_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (ProbabilityTheory.exponentialPDFReal_nonneg hr x)
      (by split_ifs <;> positivity)).mp h1
  have h1 : ∫ x in B, bayesResponsibility α β x ∂expMeasure β⁻¹ =
      ∫ x in B, exponentialPDFReal β⁻¹ x * bayesResponsibility α β x := by
    rw [← integral_indicator hB, TauCeti.Probability.integral_expMeasure_eq hr1,
      ← integral_indicator hB]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp [hx, smul_eq_mul]
  have h0 : ∫ x in B, bayesResponsibility α β x ∂expMeasure (α * β⁻¹) =
      ∫ x in B, exponentialPDFReal (α * β⁻¹) x * bayesResponsibility α β x := by
    rw [← integral_indicator hB, TauCeti.Probability.integral_expMeasure_eq hr0,
      ← integral_indicator hB]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp [hx, smul_eq_mul]
  have h1_rhs : ∫ x in B, (1 : ℝ) ∂expMeasure β⁻¹ =
      ∫ x in B, exponentialPDFReal β⁻¹ x := by
    rw [← integral_indicator hB, TauCeti.Probability.integral_expMeasure_eq hr1,
      ← integral_indicator hB]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp [hx, smul_eq_mul]
  rw [h1, h0, h1_rhs, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hint_lhs1 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (exponentialPDFReal β⁻¹ x * bayesResponsibility α β x)) B volume := by
    let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr1
    have hbase : Integrable (fun x ↦ exponentialPDFReal β⁻¹ x) volume := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff hr1).mp (integrable_const (1 : ℝ))
    refine (hbase.const_mul (1 / 2 : ℝ)).integrableOn.mono' ?_ ?_
    · exact ((ProbabilityTheory.measurable_exponentialPDFReal β⁻¹).mul h1_meas).const_mul
        (1 / 2 : ℝ) |>.aestronglyMeasurable
    · filter_upwards with x
      have hb := bayesResponsibility_mem_Ioo hα β x
      have hp : 0 ≤ exponentialPDFReal β⁻¹ x :=
        ProbabilityTheory.exponentialPDFReal_nonneg hr1 x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hp hb.1.le))]
      nlinarith [hb.2]
  have hint_lhs0 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (exponentialPDFReal (α * β⁻¹) x * bayesResponsibility α β x))
      B volume := by
    let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr0
    have hbase : Integrable (fun x ↦ exponentialPDFReal (α * β⁻¹) x) volume := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff hr0).mp (integrable_const (1 : ℝ))
    refine (hbase.const_mul (1 / 2 : ℝ)).integrableOn.mono' ?_ ?_
    · exact ((ProbabilityTheory.measurable_exponentialPDFReal (α * β⁻¹)).mul h1_meas).const_mul
        (1 / 2 : ℝ) |>.aestronglyMeasurable
    · filter_upwards with x
      have hb := bayesResponsibility_mem_Ioo hα β x
      have hp : 0 ≤ exponentialPDFReal (α * β⁻¹) x :=
        ProbabilityTheory.exponentialPDFReal_nonneg hr0 x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hp hb.1.le))]
      nlinarith [hb.2]
  rw [← integral_add hint_lhs1 hint_lhs0]
  refine setIntegral_congr_fun hB fun x _ ↦ ?_
  rw [hpdf_eq hr1 x, hpdf_eq hr0 x]
  by_cases hx : 0 ≤ x
  · simp only [ite_eq_left hx, bayesResponsibility_def]
    have hden : 1 + α * Real.exp ((1 - α) * x / β) ≠ 0 := by
      have := mul_pos hα (Real.exp_pos ((1 - α) * x / β)); linarith
    have hexp_eq : Real.exp (-(α * β⁻¹ * x)) =
        Real.exp (-(β⁻¹ * x)) * Real.exp ((1 - α) * x / β) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    field_simp [hden]
  · simp [hx]

/-! ### Data-Generating Process (`Assumption` DGP) -/

/-- Assumption (`as:dgp`): $(X_1, \dots, X_n)$ are i.i.d. observations from
`expMixMeasure α βstar` with true scale parameter $\beta^* > 0$ and separation ratio
$\alpha > 1$. -/
structure IsExpMixSample (α βstar : ℝ) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] : Prop where
  /-- Positivity of the true exponential scale parameter $\beta^* > 0$. -/
  beta_pos : 0 < βstar
  /-- Separation ratio $\alpha > 1$. -/
  alpha_gt_one : 1 < α
  /-- Mutual independence of the sample variables $X_1, \dots, X_n$. -/
  indep : iIndepFun X P
  /-- Each observation $X_i$ follows `expMixMeasure α βstar`. -/
  hasLaw : ∀ i : Fin n, HasLaw (X i) (expMixMeasure α βstar) P

/-- Infinite i.i.d. data stream from `expMixMeasure α βstar` used for the asymptotic
$n \to \infty$ strong-law limit in `Proposition prop:closed_form`. -/
structure IsExpMixStream (α βstar : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] : Prop where
  /-- Positivity of the true exponential scale parameter $\beta^* > 0$. -/
  beta_pos : 0 < βstar
  /-- Separation ratio $\alpha > 1$. -/
  alpha_gt_one : 1 < α
  /-- Mutual independence of the sequence $(X_i)_{i \in \mathbb{N}}$. -/
  indep : iIndepFun X P
  /-- Each observation $X_i$ follows `expMixMeasure α βstar`. -/
  hasLaw : ∀ i : ℕ, HasLaw (X i) (expMixMeasure α βstar) P

/-! ### Complete-Data Log-Likelihood, $Q$-Function, and Closed-Form EM Operators -/

/-- Complete-data log-likelihood $\ell_\beta(X, Z)$ (up to $\beta$-independent constants):
$$\ell_\beta(X, Z) = -n \log \beta + \sum_{i=1}^n \left(\frac{Z_i(\alpha - 1)X_i}{\beta}
- \frac{\alpha X_i}{\beta}\right).$$ -/
def completeLogLik {n : ℕ} (α β : ℝ) (x : Fin n → ℝ) (z : Fin n → Bool) : ℝ :=
  -(n : ℝ) * Real.log β +
    ∑ i : Fin n, ((if z i then (1 : ℝ) else 0) * (α - 1) * x i / β - α * x i / β)

/-- Definitional expansion of `completeLogLik`. -/
lemma completeLogLik_def {n : ℕ} (α β : ℝ) (x : Fin n → ℝ) (z : Fin n → Bool) :
    completeLogLik α β x z =
      -(n : ℝ) * Real.log β +
        ∑ i : Fin n, ((if z i then (1 : ℝ) else 0) * (α - 1) * x i / β - α * x i / β) := rfl

/-- Exact relation between `completeLogLik` and the sum of log joint densities
$\sum_{i=1}^n \log p_\beta(x_i, z_i)$ for $x_i > 0$, $\alpha > 0$, and $\beta > 0$. -/
theorem sum_log_jointMixDensityReal_eq {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (z : Fin n → Bool) :
    ∑ i : Fin n, Real.log (jointMixDensityReal α β (x i) (z i)) =
      completeLogLik α β x z +
        (∑ i : Fin n, if z i then (0 : ℝ) else 1) * Real.log α := by
  rw [completeLogLik_def, Finset.sum_mul]
  have hcard : -(n : ℝ) * Real.log β = ∑ _i : Fin n, (-Real.log β) := by
    simp [neg_mul]
  rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointMixDensityReal_def, ite_eq_left (hx i)]
  cases z i
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_div, zero_sub, one_mul]
    rw [Real.log_div (mul_ne_zero hα.ne' (Real.exp_ne_zero _)) hβ.ne',
      Real.log_mul hα.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  · simp only [↓reduceIte, one_mul, zero_mul, add_zero]
    rw [Real.log_div (Real.exp_ne_zero _) hβ.ne', Real.log_exp]
    ring

/-- Expected complete-data log-likelihood ($Q$-function) at candidate $\beta$ given current
iterate $\beta'$:
$$Q(\beta \mid \beta') = -n \log \beta - \frac{\alpha}{\beta}\sum_{i=1}^n x_i
+ \frac{\alpha - 1}{\beta}\sum_{i=1}^n x_i (1 + \alpha e^{(1-\alpha)x_i/\beta'})^{-1}.$$ -/
def emQFunction {n : ℕ} (α β β' : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(n : ℝ) * Real.log β - (α / β) * ∑ i : Fin n, x i +
    ((α - 1) / β) * ∑ i : Fin n, x i * bayesResponsibility α β' (x i)

/-- Definitional expansion of `emQFunction`. -/
lemma emQFunction_def {n : ℕ} (α β β' : ℝ) (x : Fin n → ℝ) :
    emQFunction α β β' x =
      -(n : ℝ) * Real.log β - (α / β) * ∑ i : Fin n, x i +
        ((α - 1) / β) * ∑ i : Fin n, x i * bayesResponsibility α β' (x i) := rfl

/-- Single-observation EM kernel
$g(x, \beta) = \alpha x - (\alpha - 1) x (1 + \alpha e^{(1-\alpha)x/\beta})^{-1}$. -/
def emKernel (α β x : ℝ) : ℝ :=
  α * x - (α - 1) * x * bayesResponsibility α β x

/-- Definitional expansion of `emKernel`. -/
lemma emKernel_def (α β x : ℝ) :
    emKernel α β x = α * x - (α - 1) * x * bayesResponsibility α β x := rfl

/-- Pointwise bounds $x \le g(x, \beta) \le \alpha x$ for $\alpha > 1$, $\beta > 0$, $x \ge 0$
(strict when $x > 0$). -/
theorem emKernel_bounds {α β x : ℝ} (hα : 1 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    x ≤ emKernel α β x ∧ emKernel α β x ≤ α * x := by
  have hb := bayesResponsibility_bounds hα hβ hx
  rw [emKernel_def]
  have h1 : 0 ≤ (α - 1) * x := mul_nonneg (by linarith) hx
  have h2 : 0 ≤ bayesResponsibility α β x := le_trans (by positivity) hb.1
  refine ⟨?_, ?_⟩
  · nlinarith [hb.2]
  · nlinarith

/-- Strict positivity of `emKernel α β x` for $\alpha > 1$, $\beta > 0$, and $x > 0$. -/
theorem emKernel_pos {α β x : ℝ} (hα : 1 < α) (hβ : 0 < β) (hx : 0 < x) :
    0 < emKernel α β x :=
  lt_of_lt_of_le hx (emKernel_bounds hα hβ hx.le).1

/-- Closed-form finite-sample EM update (`eq:beta_hat`):
$$\hat{\beta}_{t+1} = \frac{\alpha}{n}\sum_{i=1}^n X_i
- \frac{\alpha - 1}{n}\sum_{i=1}^n X_i (1 + \alpha e^{(1-\alpha)X_i/\hat{\beta}_t})^{-1}.$$ -/
def empiricalEMStep {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (x i)

/-- Definitional expansion of `empiricalEMStep`. -/
lemma empiricalEMStep_def {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β : ℝ) :
    empiricalEMStep α x β = (n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (x i) := rfl

/-- Expanded form of `empiricalEMStep` matching (`eq:beta_hat`). -/
theorem empiricalEMStep_eq_split {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β : ℝ) :
    empiricalEMStep α x β =
      (α / n) * ∑ i : Fin n, x i -
        ((α - 1) / n) * ∑ i : Fin n, x i * bayesResponsibility α β (x i) := by
  rw [empiricalEMStep_def]
  have hsum : ∑ i : Fin n, emKernel α β (x i) =
      α * ∑ i : Fin n, x i - (α - 1) * ∑ i : Fin n, x i * bayesResponsibility α β (x i) := by
    simp only [emKernel_def, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hsum]
  ring

/-- Sequence of finite-sample EM iterates $(\hat{\beta}_t)_{t \ge 0}$ initialized at $\beta_0$. -/
def empiricalEMIterate {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | t + 1 => empiricalEMStep α x (empiricalEMIterate α x β₀ t)

/-- Base step of `empiricalEMIterate`. -/
@[simp, grind =]
lemma empiricalEMIterate_zero {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β₀ : ℝ) :
    empiricalEMIterate α x β₀ 0 = β₀ := rfl

/-- Recursive step of `empiricalEMIterate`. -/
@[simp, grind =]
lemma empiricalEMIterate_succ {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β₀ : ℝ) (t : ℕ) :
    empiricalEMIterate α x β₀ (t + 1) =
      empiricalEMStep α x (empiricalEMIterate α x β₀ t) := rfl

/-- Stopping-time execution of `Algorithm alg:EM` with tolerance $r_{\mathrm{tol}}$ and loss
function $L$: returns the first iterate $\hat{\beta}_t$ ($t \ge 1$) satisfying
$L(\hat{\beta}_t, \hat{\beta}_{t-1}) < r_{\mathrm{tol}}$ when such a step exists, and $\beta_0$
otherwise. -/
def emAlgorithm {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (β₀ rTol : ℝ)
    (L : ℝ → ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, L (empiricalEMIterate α x β₀ (k + 1))
      (empiricalEMIterate α x β₀ k) < rTol then
    empiricalEMIterate α x β₀ (Nat.find h + 1)
  else β₀

/-- Population EM operator $f(\beta, \mu) = \mathbb{E}_\mu[g(X, \beta)]$ (`eq:beta_pop`, `eq:f`). -/
def popEMOperator (α β μ : ℝ) : ℝ :=
  ∫ x, emKernel α β x ∂expMixMeasure α μ

/-- Definitional expansion of `popEMOperator`. -/
lemma popEMOperator_def (α β μ : ℝ) :
    popEMOperator α β μ = ∫ x, emKernel α β x ∂expMixMeasure α μ := rfl

/-- Expanded form of `popEMOperator` matching (`eq:beta_pop`). -/
theorem popEMOperator_eq_split {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    popEMOperator α β μ =
      α * (∫ x, x ∂expMixMeasure α μ) -
        (α - 1) * (∫ x, x * bayesResponsibility α β x ∂expMixMeasure α μ) := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α μ z :=
    fun z _ ↦ expMixRates_pos (by linarith) hμ z
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMixMeasure α μ) := by
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
  have hint_resp : Integrable (fun x : ℝ ↦ x * bayesResponsibility α β x) (expMixMeasure α μ) := by
    refine hint_id.norm.mono' ?_ ?_
    · refine (measurable_id.mul (Measurable.inv (measurable_const.add
        (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_const.mul measurable_id).div_const β)))))).aestronglyMeasurable
    · filter_upwards [ae_pos_expMixMeasure α μ] with x hx
      have hb := bayesResponsibility_bounds hα hβ hx.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hx,
        abs_of_nonneg (le_trans (by positivity) hb.1)]
      exact mul_le_of_le_one_right hx.le hb.2
  rw [popEMOperator_def]
  have hfn : emKernel α β = fun x ↦ α * x - (α - 1) * (x * bayesResponsibility α β x) := by
    ext x; rw [emKernel_def]; ring
  rw [hfn, integral_sub (hint_id.const_mul α) (hint_resp.const_mul (α - 1)),
    integral_const_mul, integral_const_mul]

/-- Sequence of population EM iterates $(\beta_t)_{t \ge 0}$ initialized at $\beta_0$. -/
def popEMIterate (α βstar β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | t + 1 => popEMOperator α (popEMIterate α βstar β₀ t) βstar

/-- Base step of `popEMIterate`. -/
@[simp, grind =]
lemma popEMIterate_zero (α βstar β₀ : ℝ) : popEMIterate α βstar β₀ 0 = β₀ := rfl

/-- Recursive step of `popEMIterate`. -/
@[simp, grind =]
lemma popEMIterate_succ (α βstar β₀ : ℝ) (t : ℕ) :
    popEMIterate α βstar β₀ (t + 1) =
      popEMOperator α (popEMIterate α βstar β₀ t) βstar := rfl

/-- Contraction rate parameter
$\kappa_\alpha = \frac{\alpha + 1}{2} -
\frac{\alpha - 1}{2}\left(\frac{3}{e} + \frac{1}{\alpha}\right)$
from `Theorem thm:pop_recursion`. -/
def kappaAlpha (α : ℝ) : ℝ :=
  (α + 1) / 2 - (α - 1) / 2 * (3 / Real.exp 1 + α⁻¹)

/-- Definitional expansion of `kappaAlpha`. -/
lemma kappaAlpha_def (α : ℝ) :
    kappaAlpha α = (α + 1) / 2 - (α - 1) / 2 * (3 / Real.exp 1 + α⁻¹) := rfl

/-- Upper admissibility threshold
$\alpha_{\max} = \frac{3 + \sqrt{9 + 4(3 - e)e}}{2(3 - e)} \approx 11.49$
above which $\kappa_\alpha \le 0$. -/
def alphaMax : ℝ :=
  (3 + Real.sqrt (9 + 4 * (3 - Real.exp 1) * Real.exp 1)) / (2 * (3 - Real.exp 1))

/-- Definitional expansion of `alphaMax`. -/
lemma alphaMax_def :
    alphaMax =
      (3 + Real.sqrt (9 + 4 * (3 - Real.exp 1) * Real.exp 1)) / (2 * (3 - Real.exp 1)) := rfl

/-! ### Closed-Form M-Step Maximization and Strong-Law Limit (`Proposition prop:closed_form`) -/

private lemma neg_mul_log_sub_div_le {n : ℕ} {S β : ℝ} (hn : 1 ≤ n) (hS : 0 < S) (hβ : 0 < β) :
    -(n : ℝ) * Real.log β - S / β ≤
      -(n : ℝ) * Real.log (S / n) - S / (S / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hopt_pos : 0 < S / n := div_pos hS hn_pos
  have hlog : Real.log ((S / n) / β) ≤ (S / n) / β - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hopt_pos hβ)
  rw [Real.log_div hopt_pos.ne' hβ.ne'] at hlog
  have hmul : (n : ℝ) * (Real.log (S / n) - Real.log β) ≤ (n : ℝ) * ((S / n) / β - 1) :=
    mul_le_mul_of_nonneg_left hlog hn_pos.le
  have h_id : (n : ℝ) * ((S / n) / β - 1) = S / β - S / (S / n) := by
    field_simp [hn_pos.ne', hS.ne', hβ.ne']
  linarith

private lemma neg_mul_log_sub_div_eq_iff {n : ℕ} {S β : ℝ} (hn : 1 ≤ n) (hS : 0 < S) (hβ : 0 < β) :
    -(n : ℝ) * Real.log β - S / β = -(n : ℝ) * Real.log (S / n) - S / (S / n) ↔
      β = S / n := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hopt_pos : 0 < S / n := div_pos hS hn_pos
  have hlog : Real.log ((S / n) / β) ≤ (S / n) / β - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hopt_pos hβ)
  rw [Real.log_div hopt_pos.ne' hβ.ne'] at hlog
  have h_id : (n : ℝ) * ((S / n) / β - 1) = S / β - S / (S / n) := by
    field_simp [hn_pos.ne', hS.ne', hβ.ne']
  have hlog_ge : (S / n) / β - 1 ≤ Real.log ((S / n) / β) := by
    rw [Real.log_div hopt_pos.ne' hβ.ne']
    nlinarith
  have hlog_eq : Real.log ((S / n) / β) = (S / n) / β - 1 := by
    refine le_antisymm ?_ hlog_ge
    rw [Real.log_div hopt_pos.ne' hβ.ne']
    exact hlog
  have hexp_eq : (S / n) / β = Real.exp ((S / n) / β - 1) := by
    rw [← hlog_eq, Real.exp_log (div_pos hopt_pos hβ)]
  by_cases hne : (S / n) / β = 1
  · rw [div_eq_one_iff_eq hβ.ne'] at hne
    exact hne.symm
  · exfalso
    have hsub_ne : (S / n) / β - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt := Real.add_one_lt_exp hsub_ne
    linarith

/-- **Proposition (`prop:closed_form`, finite-sample M-step characterization)**:
For $n \ge 1$, $\alpha > 1$, $\beta_t > 0$, and positive observations $x_1, \dots, x_n > 0$,
the closed-form iterate $\hat{\beta}_{t+1} = \mathrm{empiricalEMStep}(\alpha, x, \beta_t)$ is
strictly positive and is the unique global maximizer of $\beta \mapsto Q(\beta \mid \beta_t)$ on
$(0, \infty)$. -/
theorem prop_closed_form_maximizer {n : ℕ} (hn : 1 ≤ n) {α βt : ℝ} (hα : 1 < α) (hβt : 0 < βt)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < empiricalEMStep α x βt ∧
      (∀ β > 0, emQFunction α β βt x ≤ emQFunction α (empiricalEMStep α x βt) βt x) ∧
      (∀ β > 0, emQFunction α β βt x = emQFunction α (empiricalEMStep α x βt) βt x ↔
        β = empiricalEMStep α x βt) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_pos : 0 < ∑ i : Fin n, emKernel α βt (x i) :=
    Finset.sum_pos (fun i _ ↦ emKernel_pos hα hβt (hx i)) hne
  have hstep_pos : 0 < empiricalEMStep α x βt := by
    rw [empiricalEMStep_def]
    positivity
  have hstep_eq : empiricalEMStep α x βt = (∑ i : Fin n, emKernel α βt (x i)) / n := by
    rw [empiricalEMStep_def, inv_mul_eq_div]
  have hQ_rewrite (β : ℝ) :
      emQFunction α β βt x =
        -(n : ℝ) * Real.log β - (∑ i : Fin n, emKernel α βt (x i)) / β := by
    rw [emQFunction_def]
    have hsum : ∑ i : Fin n, emKernel α βt (x i) =
        α * ∑ i : Fin n, x i - (α - 1) * ∑ i : Fin n, x i * bayesResponsibility α βt (x i) := by
      simp only [emKernel_def, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsum]
    ring
  refine ⟨hstep_pos, ?_, ?_⟩
  · intro β hβ
    rw [hQ_rewrite β, hQ_rewrite (empiricalEMStep α x βt), hstep_eq]
    exact neg_mul_log_sub_div_le hn hS_pos hβ
  · intro β hβ
    rw [hQ_rewrite β, hQ_rewrite (empiricalEMStep α x βt), hstep_eq]
    exact neg_mul_log_sub_div_eq_iff hn hS_pos hβ

/-- **Proposition (`prop:closed_form`, population limit as $n \to \infty$)**:
Under `IsExpMixStream α βstar X P`, for every fixed $\beta > 0$, the finite-sample EM update
converges $P$-almost surely as $n \to \infty$ to the population EM update
`popEMOperator α β βstar`. -/
theorem prop_closed_form_as_limit {α βstar β : ℝ} (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstream : IsExpMixStream α βstar X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, emKernel α β (X i ω))
      atTop (𝓝 (popEMOperator α β βstar)) := by
  have hα : 1 < α := hstream.alpha_gt_one
  have hβstar : 0 < βstar := hstream.beta_pos
  have hmeas_g : Measurable (emKernel α β) :=
    (measurable_const.mul measurable_id).sub ((measurable_const.mul measurable_id).mul
      (Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).div_const β))))))
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α βstar z :=
    fun z _ ↦ expMixRates_pos (by linarith) hβstar z
  have hint_law : Integrable (emKernel α β) (expMixMeasure α βstar) := by
    have hint_id : Integrable (fun x : ℝ ↦ x) (expMixMeasure α βstar) := by
      rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
      intro z _
      simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
    refine (hint_id.norm.const_mul α).mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_pos_expMixMeasure α βstar] with x hx
    have hb := emKernel_bounds hα hβ hx.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hx hb.1), abs_of_pos hx]
    exact hb.2
  have hint0 : Integrable (fun ω ↦ emKernel α β (X 0 ω)) P :=
    (hstream.hasLaw 0).integrable_comp hint_law
  have hindep_g : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ emKernel α β (X i ω)) := by
    intro i j hij
    exact (hstream.indep.indepFun hij).comp hmeas_g hmeas_g
  have hident_g : ∀ i : ℕ,
      IdentDistrib (fun ω ↦ emKernel α β (X i ω)) (fun ω ↦ emKernel α β (X 0 ω)) P P :=
    fun i ↦ ((hstream.hasLaw i).identDistrib (hstream.hasLaw 0)).comp hmeas_g
  have hmean : ∫ ω, emKernel α β (X 0 ω) ∂P = popEMOperator α β βstar := by
    rw [← Function.comp_def (emKernel α β),
      (hstream.hasLaw 0).integral_comp hmeas_g.aestronglyMeasurable, popEMOperator_def]
  have hslln := ProbabilityTheory.strong_law_ae_real
    (fun i ω ↦ emKernel α β (X i ω)) hint0 hindep_g hident_g
  filter_upwards [hslln] with ω hω
  simpa [div_eq_inv_mul, hmean] using hω

end Papers.arxiv_2606_28053
