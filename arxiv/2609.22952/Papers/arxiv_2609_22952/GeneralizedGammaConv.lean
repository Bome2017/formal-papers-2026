module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22952.StableDistribution
public import PaperLib.Probability.Distributions.GeneralizedGammaConv
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Probability.Density

/-!
# Generalised Gamma Convolutions: Generic and Stable Commutative Diagrams

Formalizes Section 4 (`sec:GGC`) and Table 3 (`table:GGCCD`), cases `genGGC` (Row 1) and
`stableGGC` (Row 2), of Sibisi and Sibisi, *Representation-free Densities of Ratios and Powers of
Stable Variables* (`arXiv:2609.22952`), under standard Lean axioms.

## Main declarations

* Generic GGC (`genGGC`): `thorinMeasureOfDensity`, `ggcCanonicalDensity`, `ggcExponent`,
  `genGGCLaw`, `representsThorinBernstein_ggcExponent`, `hasDerivAt_ggcExponent`,
  `laplace_ggcCanonicalDensity`, `levyKhintchine_ggcExponent`, `logDeriv_laplace_genGGCLaw`,
  `isProbabilityMeasure_genGGCLaw`, `laplace_genGGCLaw`, `isGGC_genGGCLaw`.
* Stable GGC (`stableGGC`): `stableThorinDensity`, `stableCanonicalDensity`,
  `laplace_stableThorinDensity`, `laplace_stableCanonicalDensity`, `stieltjes_stableThorinDensity`,
  `integrableOn_thorinWeight_stableThorinDensity`, `representsThorinBernstein_stableExponent`,
  `tendsto_stable_steutel_van_harn`, `isGGC_stableLaw`.

## Source correspondence

* `Stable_rv_Products_2026.tex`: Section 4 (`sec:GGC`), Table 3
  Rows 1–2 (`genGGC`, `stableGGC`, L941–978, L1032–1040).
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Row 1 (`genGGC`): Generic GGC Commutative Diagram -/

/-- Thorin measure on `ℝ≥0` induced by a nonnegative density `τ` supported on `(0, ∞)`. -/
def thorinMeasureOfDensity (τ : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume : Measure ℝ).withDensity
    (fun t ↦ ENNReal.ofReal (if 0 < t then τ t else 0))).map Real.toNNReal

/-- Definitional unfolding of `thorinMeasureOfDensity`. -/
lemma thorinMeasureOfDensity_def (τ : ℝ → ℝ) :
    thorinMeasureOfDensity τ = ((volume : Measure ℝ).withDensity
      (fun t ↦ ENNReal.ofReal (if 0 < t then τ t else 0))).map Real.toNNReal := by rfl

/-- Evaluation lemma for `thorinMeasureOfDensity`. -/
@[simp] lemma thorinMeasureOfDensity_apply (τ : ℝ → ℝ) :
    thorinMeasureOfDensity τ = ((volume : Measure ℝ).withDensity
      (fun t ↦ ENNReal.ofReal (if 0 < t then τ t else 0))).map Real.toNNReal := by rfl

/-- Canonical Steutel–van Harn density $\rho(x) = \int_0^\infty e^{-xt}\tau(t)\,dt$ (`x > 0`,
`0` for `x ≤ 0`). -/
def ggcCanonicalDensity (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then ∫ t in Ioi 0, Real.exp (-(x * t)) * τ t else 0

/-- Definitional unfolding of `ggcCanonicalDensity`. -/
lemma ggcCanonicalDensity_def (τ : ℝ → ℝ) (x : ℝ) :
    ggcCanonicalDensity τ x =
      if 0 < x then ∫ t in Ioi 0, Real.exp (-(x * t)) * τ t else 0 := by rfl

/-- Evaluation lemma for `ggcCanonicalDensity`. -/
@[simp] lemma ggcCanonicalDensity_apply (τ : ℝ → ℝ) (x : ℝ) :
    ggcCanonicalDensity τ x =
      if 0 < x then ∫ t in Ioi 0, Real.exp (-(x * t)) * τ t else 0 := by rfl

/-- Thorin–Bernstein Laplace exponent $\psi(s) = \int_0^\infty \log(1 + s/t)\,\tau(t)\,dt$. -/
def ggcExponent (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  TauCeti.thorinTransform (thorinMeasureOfDensity τ) 0 0 s

/-- Definitional unfolding of `ggcExponent`. -/
lemma ggcExponent_def (τ : ℝ → ℝ) (s : ℝ) :
    ggcExponent τ s = TauCeti.thorinTransform (thorinMeasureOfDensity τ) 0 0 s := by rfl

/-- Evaluation lemma for `ggcExponent`. -/
@[simp] lemma ggcExponent_apply (τ : ℝ → ℝ) (s : ℝ) :
    ggcExponent τ s = TauCeti.thorinTransform (thorinMeasureOfDensity τ) 0 0 s := by rfl

/-- Generalized gamma convolution law with Thorin density `τ` and scale parameter `μ`. -/
def genGGCLaw (τ : ℝ → ℝ) (μ : ℝ) : Measure ℝ :=
  (TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-μ * ggcExponent τ s))).map ((↑) : ℝ≥0 → ℝ)

/-- Definitional unfolding of `genGGCLaw`. -/
lemma genGGCLaw_def (τ : ℝ → ℝ) (μ : ℝ) :
    genGGCLaw τ μ =
      (TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-μ * ggcExponent τ s))).map
        ((↑) : ℝ≥0 → ℝ) := by
  rfl

/-- Evaluation lemma for `genGGCLaw`. -/
@[simp] lemma genGGCLaw_apply (τ : ℝ → ℝ) (μ : ℝ) :
    genGGCLaw τ μ =
      (TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-μ * ggcExponent τ s))).map
        ((↑) : ℝ≥0 → ℝ) := by
  rfl

/-- `thorinMeasureOfDensity τ` has no atom at `0`. -/
lemma thorinMeasureOfDensity_singleton_zero (τ : ℝ → ℝ) :
    thorinMeasureOfDensity τ {0} = 0 := by
  rw [thorinMeasureOfDensity_apply,
    Measure.map_apply continuous_real_toNNReal.measurable (measurableSet_singleton 0),
    withDensity_apply _ (continuous_real_toNNReal.measurable (measurableSet_singleton 0))]
  refine (setLIntegral_congr_fun (continuous_real_toNNReal.measurable (measurableSet_singleton 0))
    (g := fun _ ↦ 0) fun t ht ↦ ?_).trans lintegral_zero
  have hle : t ≤ 0 := Real.toNNReal_eq_zero.mp (by simpa using ht)
  rw [ite_eq_right (not_lt.mpr hle), ENNReal.ofReal_zero]

/-- Integrability criterion against `thorinMeasureOfDensity τ`. -/
lemma integrable_thorinMeasureOfDensity_iff {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t) {φ : ℝ≥0 → ℝ} (hφ_meas : Measurable φ) :
    Integrable φ (thorinMeasureOfDensity τ) ↔
      IntegrableOn (fun t : ℝ ↦ φ t.toNNReal * τ t) (Ioi 0) := by
  have hτ_pos_meas : Measurable fun t : ℝ ↦ if 0 < t then τ t else 0 :=
    Measurable.ite measurableSet_Ioi hτ_meas measurable_const
  have hτ_pos_nn : 0 ≤ᵐ[(volume : Measure ℝ)] fun t : ℝ ↦ if 0 < t then τ t else 0 :=
    ae_of_all _ fun t ↦ by dsimp; split_ifs <;> [exact hτ_nn t; exact le_rfl]
  rw [thorinMeasureOfDensity_apply,
    integrable_map_measure hφ_meas.aestronglyMeasurable
      continuous_real_toNNReal.measurable.aemeasurable,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hτ_pos_meas.aemeasurable hτ_pos_nn,
    ← integrable_indicator_iff measurableSet_Ioi]
  refine integrable_congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 < t <;> simp [ht, smul_eq_mul, mul_comm]

/-- Evaluation of integrals against `thorinMeasureOfDensity τ` on `(0, ∞)`. -/
lemma integral_thorinMeasureOfDensity_eq {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t) {φ : ℝ≥0 → ℝ} (hφ_meas : Measurable φ) :
    ∫ x : ℝ≥0, φ x ∂(thorinMeasureOfDensity τ) = ∫ t in Ioi 0, φ t.toNNReal * τ t := by
  have hτ_pos_meas : Measurable fun t : ℝ ↦ if 0 < t then τ t else 0 :=
    Measurable.ite measurableSet_Ioi hτ_meas measurable_const
  have hτ_pos_nn : 0 ≤ᵐ[(volume : Measure ℝ)] fun t : ℝ ↦ if 0 < t then τ t else 0 :=
    ae_of_all _ fun t ↦ by dsimp; split_ifs <;> [exact hτ_nn t; exact le_rfl]
  rw [thorinMeasureOfDensity_apply,
    integral_map continuous_real_toNNReal.measurable.aemeasurable hφ_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal hτ_pos_meas.aemeasurable hτ_pos_nn,
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext t; by_cases ht : 0 < t <;> simp [ht, smul_eq_mul, mul_comm]

/-- Integrability of `TauCeti.thorinWeight` against `thorinMeasureOfDensity τ`. -/
lemma integrable_thorinWeight_thorinMeasureOfDensity {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0)) :
    Integrable TauCeti.thorinWeight (thorinMeasureOfDensity τ) := by
  rw [integrable_thorinMeasureOfDensity_iff hτ_meas hτ_nn TauCeti.measurable_thorinWeight]
  refine hτ_wt.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  rw [TauCeti.thorinWeight_of_ne_zero hne, Real.coe_toNNReal t ht.le]

/-- Thorin–Bernstein representation of `ggcExponent τ`. -/
theorem representsThorinBernstein_ggcExponent {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0)) :
    TauCeti.RepresentsThorinBernstein (thorinMeasureOfDensity τ) 0 0 (ggcExponent τ) :=
  TauCeti.representsThorinBernstein_thorinTransform (thorinMeasureOfDensity_singleton_zero τ)
    (integrable_thorinWeight_thorinMeasureOfDensity hτ_meas hτ_nn hτ_wt)

private lemma integrableOn_inv_add_mul_tau {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ (s + t)⁻¹ * τ t) (Ioi 0) := by
  have hst := TauCeti.integrable_stieltjesWeight_of_integrable_thorinWeight
    (thorinMeasureOfDensity_singleton_zero τ)
    (integrable_thorinWeight_thorinMeasureOfDensity hτ_meas hτ_nn hτ_wt)
  have hint := (TauCeti.integrable_inv_add hst hs)
  rw [integrable_thorinMeasureOfDensity_iff hτ_meas hτ_nn (by fun_prop)] at hint
  refine hint.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.coe_toNNReal t ht.le]

/-- Derivative of `ggcExponent τ` at `s > 0` equals the Stieltjes transform of `τ` on `(0, ∞)`. -/
theorem hasDerivAt_ggcExponent {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (ggcExponent τ) (∫ t in Ioi 0, (s + t)⁻¹ * τ t) s := by
  have hd := TauCeti.hasDerivAt_thorinTransform (a := 0) (b := 0)
    (thorinMeasureOfDensity_singleton_zero τ)
    (integrable_thorinWeight_thorinMeasureOfDensity hτ_meas hτ_nn hτ_wt) hs
  have heq : ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂(thorinMeasureOfDensity τ) =
      ∫ t in Ioi 0, (s + t)⁻¹ * τ t := by
    rw [integral_thorinMeasureOfDensity_eq hτ_meas hτ_nn (by fun_prop)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [Real.coe_toNNReal t ht.le]
  rw [NNReal.coe_zero, zero_add] at hd
  exact (hd.congr_deriv heq).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (ggcExponent_apply _ _).symm)

private lemma exp_neg_mul_le_max_mul_thorinWeight {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.exp (-(x * t)) ≤ max 1 x⁻¹ * Real.log (1 + t⁻¹) := by
  have h1 : Real.exp (-(x * t)) ≤ (1 + x * t)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (x * t)])
  have h2 : 1 + t ≤ max 1 x⁻¹ * (1 + x * t) := by
    rcases le_total 1 x with hx1 | hx1
    · rw [max_eq_left ((inv_le_one_of_one_le₀ hx1).trans le_rfl), one_mul]
      nlinarith [ht.le]
    · have hmax : x⁻¹ ≤ max 1 x⁻¹ := le_max_right _ _
      calc 1 + t = x⁻¹ * (x + x * t) := by field_simp [hx.ne']
        _ ≤ x⁻¹ * (1 + x * t) := by gcongr
        _ ≤ max 1 x⁻¹ * (1 + x * t) := by gcongr
  have h3 : (1 + x * t)⁻¹ ≤ max 1 x⁻¹ * (1 + t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + x * t)⁻¹ * (1 + t) ≤ (1 + x * t)⁻¹ * (max 1 x⁻¹ * (1 + x * t)) := by gcongr
      _ = max 1 x⁻¹ := by field_simp [(by positivity : 0 < 1 + x * t).ne']
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left
    (TauCeti.inv_one_add_le_log_one_add_inv ht).2 (by positivity)))

/-- Nonnegativity of `ggcCanonicalDensity`. -/
lemma ggcCanonicalDensity_nonneg {τ : ℝ → ℝ} (hτ_nn : ∀ t, 0 ≤ τ t) (x : ℝ) :
    0 ≤ ggcCanonicalDensity τ x := by
  rw [ggcCanonicalDensity_apply]; split_ifs
  · exact integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hτ_nn t)
  · exact le_rfl

/-- Vanishing of `ggcCanonicalDensity` on `(-∞, 0]`. -/
lemma ggcCanonicalDensity_of_nonpos {τ : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    ggcCanonicalDensity τ x = 0 := by
  rw [ggcCanonicalDensity_apply, ite_eq_right (not_lt.mpr hx)]

/-- Measurability of `x ↦ ggcCanonicalDensity τ x`. -/
@[fun_prop] lemma measurable_ggcCanonicalDensity {τ : ℝ → ℝ} (hτ_meas : Measurable τ) :
    Measurable (ggcCanonicalDensity τ) := by
  rw [funext (ggcCanonicalDensity_apply τ)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((show StronglyMeasurable (Function.uncurry fun x t : ℝ ↦ Real.exp (-(x * t)) * τ t)
    from ((Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg).mul
      (hτ_meas.comp measurable_snd)).stronglyMeasurable).integral_prod_right
    (ν := volume.restrict (Ioi 0))).measurable

private lemma integrableOn_exp_neg_mul_tau {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * τ t) (Ioi 0) := by
  refine (hτ_wt.const_mul (max 1 x⁻¹)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      hτ_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hτ_nn t))]
  calc Real.exp (-(x * t)) * τ t ≤ (max 1 x⁻¹ * Real.log (1 + t⁻¹)) * τ t :=
      mul_le_mul_of_nonneg_right (exp_neg_mul_le_max_mul_thorinWeight hx ht) (hτ_nn t)
    _ = max 1 x⁻¹ * (Real.log (1 + t⁻¹) * τ t) := by ring

/-- Laplace transform of `ggcCanonicalDensity τ` equals the Stieltjes transform of `τ` for `s > 0`
(Table 3 Row 1 arrow $\uparrow^u$). -/
theorem laplace_ggcCanonicalDensity {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * ggcCanonicalDensity τ x =
      ∫ t in Ioi 0, (s + t)⁻¹ * τ t := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal (Real.exp (-(s * x)) * (Real.exp (-(x * t)) * τ t))
  have hF_meas : Measurable (Function.uncurry F) := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      ((Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg).mul
        (hτ_meas.comp measurable_snd)))
  have hswap : ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, F x t = ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, F x t :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hlhs : ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, F x t =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-(s * x)) * ggcCanonicalDensity τ x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hm_t : Measurable fun t : ℝ ↦ Real.exp (-(x * t)) * τ t :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul hτ_meas
    have hpull : ∫⁻ t in Ioi 0, F x t =
        ENNReal.ofReal (Real.exp (-(s * x))) * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (Real.exp (-(x * t)) * τ t) := by
      rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [F]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_tau hτ_meas hτ_nn
        hτ_wt hx) (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (hτ_nn t)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ggcCanonicalDensity_apply, ite_eq_left hx]
  have hrhs : ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, F x t =
      ∫⁻ t in Ioi 0, ENNReal.ofReal ((s + t)⁻¹ * τ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hm_x : Measurable fun x : ℝ ↦ Real.exp (-((s + t) * x)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id).neg
    have hpull : ∫⁻ x in Ioi 0, F x t =
        ENNReal.ofReal (τ t) * ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-((s + t) * x))) := by
      rw [← lintegral_const_mul _ hm_x.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp [F]; rw [← ENNReal.ofReal_mul (hτ_nn t)]
      congr 1; rw [mul_comm (τ t), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hst : 0 < s + t := add_pos hs ht
    have hint_x := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hst) 0
    have heval_x : ∫ x in Ioi 0, Real.exp (-((s + t) * x)) = (s + t)⁻¹ := by
      have hi := integral_exp_mul_Ioi (neg_lt_zero.mpr hst) 0
      simp only [mul_zero, Real.exp_zero] at hi
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [show -((s + t) * x) = -(s + t) * x by ring]).trans (hi.trans ?_)
      rw [neg_div, div_eq_inv_mul, mul_one, neg_inv, neg_neg]
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal
        (hint_x.congr_fun (fun x _ ↦ by dsimp only; ring_nf) measurableSet_Ioi)
        (ae_of_all _ fun x ↦ (Real.exp_pos _).le), heval_x,
      ← ENNReal.ofReal_mul (hτ_nn t), mul_comm (τ t)]
  rw [hlhs, hrhs] at hswap
  have hst_int := integrableOn_inv_add_mul_tau hτ_meas hτ_nn hτ_wt hs
  have hlin_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-(s * x)) * ggcCanonicalDensity τ x) =
      ENNReal.ofReal (∫ t in Ioi 0, (s + t)⁻¹ * τ t) :=
    hswap.trans (ofReal_integral_eq_lintegral_ofReal hst_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (inv_nonneg.mpr (by linarith [ht.out])) (hτ_nn t))).symm
  have hlhs_aesm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x)) * ggcCanonicalDensity τ x)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_ggcCanonicalDensity hτ_meas)).aestronglyMeasurable
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ ↦ Real.exp (-(s * x)) * ggcCanonicalDensity τ x :=
    ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (ggcCanonicalDensity_nonneg hτ_nn x)
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hlhs_aesm, hlin_fin,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (inv_nonneg.mpr (by linarith [ht.out])) (hτ_nn t))]

/-- Lévy–Khintchine formula for `ggcExponent τ` for all `s ≥ 0`:
$\int_0^\infty (1 - e^{-sx}) (\rho(x) / x)\,dx = \psi(s)$ (Table 3 Row 1 arrow $\uparrow^u$). -/
theorem levyKhintchine_ggcExponent {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Ioi 0, (1 - Real.exp (-(s * x))) * (ggcCanonicalDensity τ x / x) = ggcExponent τ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hwt_m := integrable_thorinWeight_thorinMeasureOfDensity hτ_meas hτ_nn hτ_wt
  have hlog_int : IntegrableOn (fun t : ℝ ↦ Real.log (1 + s / t) * τ t) (Ioi 0) := by
    have h1 := (TauCeti.integrable_log_one_add_div_iff
      (thorinMeasureOfDensity_singleton_zero τ) hs_pos).mpr hwt_m
    rw [integrable_thorinMeasureOfDensity_iff hτ_meas hτ_nn (by fun_prop)] at h1
    exact h1.congr_fun (fun t (ht : 0 < t) ↦ by dsimp only; rw [Real.coe_toNNReal t ht.le])
      measurableSet_Ioi
  have hexp_eq : ggcExponent τ s = ∫ t in Ioi 0, Real.log (1 + s / t) * τ t := by
    rw [ggcExponent_apply, TauCeti.thorinTransform_apply, NNReal.coe_zero, zero_mul, zero_add,
      zero_add, integral_thorinMeasureOfDensity_eq hτ_meas hτ_nn
        (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    simp [hne, Real.coe_toNNReal t ht.le]
  have hinner_t (t : ℝ) (ht : 0 < t) :
      ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t))) =
        ENNReal.ofReal (Real.log (1 + s / t)) := by
    let G : ℝ → ℝ → ℝ≥0∞ := fun x r ↦ ENNReal.ofReal (Real.exp (-((t + r) * x)))
    have hG_meas : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.add measurable_snd).mul measurable_fst).neg)
    have hswap1 : ∫⁻ x in Ioi 0, ∫⁻ r in Ioo 0 s, G x r =
        ∫⁻ r in Ioo 0 s, ∫⁻ x in Ioi 0, G x r := lintegral_lintegral_swap hG_meas.aemeasurable
    have hlhs1 : ∫⁻ x in Ioi 0, ∫⁻ r in Ioo 0 s, G x r =
        ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun r ↦ -(Real.exp (-((t + r) * x)) / x)) (Real.exp (-((t + r) * x))) r := by
        intro r _
        have h1 : HasDerivAt (fun r : ℝ ↦ -((t + r) * x)) (-x) r :=
          ((((hasDerivAt_id' r).const_add t).mul_const (-x)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (one_mul (-x))
        exact ((h1.exp.div_const x).neg).congr_deriv (by field_simp [hx.ne'])
      have hint_r : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-((t + r) * x))) volume 0 s :=
        (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-((t + r) * x))).intervalIntegrable 0 s
      have heval_r : ∫ r in Ioo 0 s, Real.exp (-((t + r) * x)) =
          (1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_pos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r]
        have hadd : Real.exp (-((t + s) * x)) = Real.exp (-(s * x)) * Real.exp (-(x * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [add_zero, hadd, mul_comm t x]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_r.1.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun r ↦ (Real.exp_pos _).le), heval_r]
    have hrhs1 : ∫⁻ r in Ioo 0 s, ∫⁻ x in Ioi 0, G x r =
        ENNReal.ofReal (Real.log (1 + s / t)) := by
      have h1 : ∫⁻ r in Ioo 0 s, ∫⁻ x in Ioi 0, G x r =
          ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((t + r)⁻¹) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r (hr : r ∈ Ioo 0 s) ↦ ?_
        have htr : 0 < t + r := add_pos ht hr.1
        have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-((t + r) * x))) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr htr) 0).congr_fun
            (fun x _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi
        have heval_x : ∫ x in Ioi 0, Real.exp (-((t + r) * x)) = (t + r)⁻¹ := by
          have hi := integral_exp_mul_Ioi (neg_lt_zero.mpr htr) 0
          simp only [mul_zero, Real.exp_zero] at hi
          refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
            rw [show -((t + r) * x) = -(t + r) * x by ring]).trans (hi.trans ?_)
          rw [neg_div, div_eq_inv_mul, mul_one, neg_inv, neg_neg]
        simp only [G]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_of_all _ fun x ↦ (Real.exp_pos _).le), heval_x]
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r ↦ Real.log (t + r)) (t + r)⁻¹ r := by
        intro r hr
        rw [uIcc_of_le hs_pos.le] at hr
        exact (((hasDerivAt_id' r).const_add t).log (by dsimp; linarith [hr.1])).congr_deriv
          (by simp)
      have hcont : ContinuousOn (fun r : ℝ ↦ (t + r)⁻¹) (uIcc 0 s) := fun r hr ↦ by
        rw [uIcc_of_le hs_pos.le] at hr
        exact ((continuous_const.add continuous_id).continuousAt.inv₀
          (by dsimp; linarith [hr.1])).continuousWithinAt
      have hint_r : IntervalIntegrable (fun r : ℝ ↦ (t + r)⁻¹) volume 0 s :=
        hcont.intervalIntegrable
      have heval_r : ∫ r in Ioo 0 s, (t + r)⁻¹ = Real.log (1 + s / t) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_pos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r, add_zero,
          ← Real.log_div (by positivity) ht.ne', add_div, div_self ht.ne', add_comm (1 : ℝ)]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint_r.1.mono_set Ioo_subset_Ioc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          inv_nonneg.mpr (add_pos ht hr.1).le), heval_r]
    rw [← hlhs1, hswap1, hrhs1]
  let H : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal ((1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t)) * τ t)
  have hH_meas : Measurable (Function.uncurry H) := ENNReal.measurable_ofReal.comp
    ((((measurable_const.sub (Real.measurable_exp.comp
        (measurable_const.mul measurable_fst).neg)).div measurable_fst).mul
      (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg)).mul
      (hτ_meas.comp measurable_snd))
  have hswap2 : ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, H x t = ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, H x t :=
    lintegral_lintegral_swap hH_meas.aemeasurable
  have hlhs2 : ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, H x t = ∫⁻ x in Ioi 0,
      ENNReal.ofReal ((1 - Real.exp (-(s * x))) * (ggcCanonicalDensity τ x / x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hm_t : Measurable fun t : ℝ ↦ Real.exp (-(x * t)) * τ t :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul hτ_meas
    have hpull : ∫⁻ t in Ioi 0, H x t =
        ENNReal.ofReal ((1 - Real.exp (-(s * x))) / x) *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(x * t)) * τ t) := by
      rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        have hnn : 0 ≤ (1 - Real.exp (-(s * x))) / x :=
          div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hx.le
        dsimp [H]; rw [mul_assoc, ENNReal.ofReal_mul hnn]
    have hnn_f : 0 ≤ (1 - Real.exp (-(s * x))) / x :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hx.le
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_tau hτ_meas hτ_nn
        hτ_wt hx) (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (hτ_nn t)),
      ← ENNReal.ofReal_mul hnn_f, ggcCanonicalDensity_apply, ite_eq_left hx]
    congr 1; ring
  have hrhs2 : ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, H x t =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.log (1 + s / t) * τ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hm_x : Measurable fun x : ℝ ↦ (1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t)) :=
      ((measurable_const.sub (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg)).div measurable_id).mul
        (Real.measurable_exp.comp (measurable_id.mul measurable_const).neg)
    have hpull : ∫⁻ x in Ioi 0, H x t =
        ENNReal.ofReal (τ t) * ∫⁻ x in Ioi 0,
          ENNReal.ofReal ((1 - Real.exp (-(s * x))) / x * Real.exp (-(x * t))) := by
      rw [← lintegral_const_mul _ hm_x.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp [H]; rw [← ENNReal.ofReal_mul (hτ_nn t), mul_comm (τ t)]
    rw [hpull, hinner_t t ht, ← ENNReal.ofReal_mul (hτ_nn t), mul_comm (τ t)]
  rw [hlhs2, hrhs2] at hswap2
  have hlin_fin : ∫⁻ x in Ioi 0,
        ENNReal.ofReal ((1 - Real.exp (-(s * x))) * (ggcCanonicalDensity τ x / x)) =
      ENNReal.ofReal (∫ t in Ioi 0, Real.log (1 + s / t) * τ t) :=
    hswap2.trans (ofReal_integral_eq_lintegral_ofReal hlog_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.log_nonneg (by linarith [div_nonneg hs_pos.le ht.out.le]))
          (hτ_nn t))).symm
  have hlhs_aesm : AEStronglyMeasurable
      (fun x : ℝ ↦ (1 - Real.exp (-(s * x))) * (ggcCanonicalDensity τ x / x))
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.sub (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg)).mul
      ((measurable_ggcCanonicalDensity hτ_meas).div measurable_id)).aestronglyMeasurable
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ ↦ (1 - Real.exp (-(s * x))) * (ggcCanonicalDensity τ x / x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (div_nonneg (ggcCanonicalDensity_nonneg hτ_nn x) hx.le)
  rw [integral_eq_lintegral_of_nonneg_ae hlhs_nn hlhs_aesm, hlin_fin,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.log_nonneg (by linarith [div_nonneg hs_pos.le ht.out.le])) (hτ_nn t)),
    hexp_eq]

/-- Log-derivative of the `genGGCLaw τ μ` Laplace transform at `s > 0`
(Table 3 Row 1 arrow $\downarrow_d$). -/
theorem logDeriv_laplace_genGGCLaw {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    -deriv (fun u ↦ Real.exp (-μ * ggcExponent τ u)) s / Real.exp (-μ * ggcExponent τ s) =
      μ * deriv (ggcExponent τ) s := by
  have hgd := hasDerivAt_ggcExponent hτ_meas hτ_nn hτ_wt hs
  have hφd : HasDerivAt (fun u ↦ Real.exp (-μ * ggcExponent τ u))
      (-μ * deriv (ggcExponent τ) s * Real.exp (-μ * ggcExponent τ s)) s := by
    have h1 : HasDerivAt (fun u ↦ -μ * ggcExponent τ u) (-μ * deriv (ggcExponent τ) s) s :=
      (HasDerivAt.congr_deriv hgd hgd.deriv.symm).const_mul (-μ)
    simpa [mul_comm] using h1.exp
  rw [hφd.deriv]
  have hpos : Real.exp (-μ * ggcExponent τ s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpos]

/-- `genGGCLaw τ μ` is a probability measure for `μ ≥ 0`. -/
theorem isProbabilityMeasure_genGGCLaw {τ : ℝ → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    IsProbabilityMeasure (genGGCLaw τ μ) := by
  have hbf := (representsThorinBernstein_ggcExponent hτ_meas hτ_nn hτ_wt).isBernsteinFunction
  have hccm := hbf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul hμ
  have hprob := TauCeti.isProbabilityMeasure_bernsteinMeasure hccm (by simp)
  rw [genGGCLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    NNReal.continuous_coe.measurable.aemeasurable).mpr hprob

/-- Laplace transform of `genGGCLaw τ μ` at `s ≥ 0`: $\mathbb{E}[e^{-s X}] = e^{-\mu \psi(s)}$. -/
theorem laplace_genGGCLaw {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(genGGCLaw τ μ) = Real.exp (-μ * ggcExponent τ s) := by
  have hbf := (representsThorinBernstein_ggcExponent hτ_meas hτ_nn hτ_wt).isBernsteinFunction
  have hccm := hbf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul hμ
  rw [genGGCLaw_apply, integral_map NNReal.continuous_coe.measurable.aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(s * x))).aestronglyMeasurable]
  exact (TauCeti.laplaceTransform_apply _ s).symm.trans
    (TauCeti.laplaceTransform_bernsteinMeasure hccm hs)

/-- `genGGCLaw τ μ` is a generalized gamma convolution for `μ ≥ 0` (Table 3 Row 1 `genGGC`). -/
theorem isGGC_genGGCLaw {τ : ℝ → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hτ_wt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * τ t) (Ioi 0))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ProbabilityTheory.IsGGC (genGGCLaw τ μ) := by
  let _ := isProbabilityMeasure_genGGCLaw hτ_meas hτ_nn hτ_wt hμ
  have hsupp : genGGCLaw τ μ (Iio 0) = 0 := by
    rw [genGGCLaw_apply, Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio]
    have hempty : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext y; simp [not_lt.mpr y.coe_nonneg]
    rw [hempty, measure_empty]
  refine ProbabilityTheory.isGGC_of_isThorinBernsteinFunction hsupp ?_
  have htb : TauCeti.IsThorinBernsteinFunction (ggcExponent τ) :=
    TauCeti.isThorinBernsteinFunction_iff.mpr
      ⟨0, 0, thorinMeasureOfDensity τ, representsThorinBernstein_ggcExponent hτ_meas hτ_nn hτ_wt⟩
  refine (htb.smul hμ).congr fun s (hs : 0 ≤ s) ↦ ?_
  rw [laplace_genGGCLaw hτ_meas hτ_nn hτ_wt hμ hs, Real.log_exp, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Row 2 (`stableGGC`): Positive Stable Distribution as a GGC -/

/-- Stable Thorin density $\tau_\alpha(t) = \frac{\alpha \sin(\pi\alpha)}{\pi} t^{\alpha - 1}$
for $t > 0$ and $0$ for $t \le 0$. -/
def stableThorinDensity (α t : ℝ) : ℝ :=
  if 0 < t then (α * Real.sin (Real.pi * α) / Real.pi) * t ^ (α - 1) else 0

/-- Definitional unfolding of `stableThorinDensity`. -/
lemma stableThorinDensity_def (α t : ℝ) :
    stableThorinDensity α t =
      if 0 < t then (α * Real.sin (Real.pi * α) / Real.pi) * t ^ (α - 1) else 0 := by rfl

/-- Evaluation lemma for `stableThorinDensity`. -/
@[simp] lemma stableThorinDensity_apply (α t : ℝ) :
    stableThorinDensity α t =
      if 0 < t then (α * Real.sin (Real.pi * α) / Real.pi) * t ^ (α - 1) else 0 := by rfl

/-- Canonical Steutel–van Harn density of the positive stable law:
$\rho_\alpha(x) = \frac{\alpha}{\Gamma(1 - \alpha)} x^{-\alpha}$ for $x > 0$ ($0$ for
$x \le 0$). -/
def stableCanonicalDensity (α x : ℝ) : ℝ :=
  if 0 < x then (α / Real.Gamma (1 - α)) * x ^ (-α) else 0

/-- Definitional unfolding of `stableCanonicalDensity`. -/
lemma stableCanonicalDensity_def (α x : ℝ) :
    stableCanonicalDensity α x =
      if 0 < x then (α / Real.Gamma (1 - α)) * x ^ (-α) else 0 := by rfl

/-- Evaluation lemma for `stableCanonicalDensity`. -/
@[simp] lemma stableCanonicalDensity_apply (α x : ℝ) :
    stableCanonicalDensity α x =
      if 0 < x then (α / Real.Gamma (1 - α)) * x ^ (-α) else 0 := by rfl

/-- Nonnegativity of `stableThorinDensity` for `0 < α < 1`. -/
lemma stableThorinDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    0 ≤ stableThorinDensity α t := by
  rw [stableThorinDensity_apply]; split_ifs with ht
  · have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)
    positivity
  · exact le_rfl

/-- Measurability of `t ↦ stableThorinDensity α t`. -/
@[fun_prop] lemma measurable_stableThorinDensity (α : ℝ) :
    Measurable (stableThorinDensity α) := by
  rw [funext (stableThorinDensity_apply α)]
  exact Measurable.ite measurableSet_Ioi (measurable_const.mul (measurable_id.pow_const _))
    measurable_const

/-- Nonnegativity of `stableCanonicalDensity` for `0 < α < 1`. -/
lemma stableCanonicalDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 ≤ stableCanonicalDensity α x := by
  rw [stableCanonicalDensity_apply]; split_ifs with hx
  · have := Real.Gamma_pos_of_pos (sub_pos.mpr hα1); positivity
  · exact le_rfl

/-- Measurability of `x ↦ stableCanonicalDensity α x`. -/
@[fun_prop] lemma measurable_stableCanonicalDensity (α : ℝ) :
    Measurable (stableCanonicalDensity α) := by
  rw [funext (stableCanonicalDensity_apply α)]
  exact Measurable.ite measurableSet_Ioi (measurable_const.mul (measurable_id.pow_const _))
    measurable_const

/-- Laplace transform of $z \tau_\alpha(t)$ equals $z \rho_\alpha(x)$ for $x > 0$
(Table 3 Row 2). -/
theorem laplace_stableThorinDensity {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * (z * stableThorinDensity α t) =
      z * stableCanonicalDensity α x := by
  have hcongr : ∫ t in Ioi 0, Real.exp (-(x * t)) * (z * stableThorinDensity α t) =
      (z * (α * Real.sin (Real.pi * α) / Real.pi)) *
        ∫ t in Ioi 0, t ^ (α - 1) * Real.exp (-(x * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [stableThorinDensity_apply, ite_eq_left ht]; ring
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 hx
  have hrefl := Real.Gamma_mul_Gamma_one_sub α
  have hsin : Real.sin (Real.pi * α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'
  have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [hcongr, hint, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
    stableCanonicalDensity_apply, ite_eq_left hx]
  have hrefl' : Real.sin (Real.pi * α) / Real.pi * Real.Gamma α = (Real.Gamma (1 - α))⁻¹ := by
    have hmul := (eq_div_iff hsin).mp hrefl
    field_simp [Real.pi_pos.ne', hsin, hΓ1]; linarith [hmul]
  calc z * (α * Real.sin (Real.pi * α) / Real.pi) * (x ^ (-α) * Real.Gamma α)
      = z * α * (Real.sin (Real.pi * α) / Real.pi * Real.Gamma α) * x ^ (-α) := by ring
    _ = z * ((α / Real.Gamma (1 - α)) * x ^ (-α)) := by rw [hrefl']; ring

/-- Laplace transform of $z \rho_\alpha(x)$ equals $z \alpha s^{\alpha - 1}$ for $s > 0$
(Table 3 Row 2). -/
theorem laplace_stableCanonicalDensity {α z s : ℝ} (hα1 : α < 1) (hs : 0 < s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * (z * stableCanonicalDensity α x) =
      z * α * s ^ (α - 1) := by
  have hcongr : ∫ x in Ioi 0, Real.exp (-(s * x)) * (z * stableCanonicalDensity α x) =
      (z * (α / Real.Gamma (1 - α))) *
        ∫ x in Ioi 0, x ^ ((1 - α) - 1) * Real.exp (-(s * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [stableCanonicalDensity_apply, ite_eq_left hx, show (1 - α) - 1 = -α by ring]; ring
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi h1α hs, one_div, Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le, show -(1 - α) = α - 1 by ring]
  field_simp [hΓ1]

/-- Integrability of $\log(1 + t^{-1}) \cdot \tau_\alpha(t)$ on `(0, ∞)` for `0 < α < 1`. -/
lemma integrableOn_thorinWeight_stableThorinDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * stableThorinDensity α t) (Ioi 0) := by
  let c : ℝ := α * Real.sin (Real.pi * α) / Real.pi
  have hc : 0 ≤ c := by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)
    positivity
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log (1 + t⁻¹) * stableThorinDensity α t)
      (volume.restrict (Ioi 0)) :=
    ((Real.measurable_log.comp (measurable_const.add measurable_id.inv)).mul
      (measurable_stableThorinDensity α)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * stableThorinDensity α t)
      (Ioc 0 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ (c * (2 / α) * 2 ^ (α / 2)) * t ^ (α / 2 - 1))
        (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α / 2 - 1)).1.const_mul _
    refine hpow.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    have ht_inv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1
    have h1t : 0 < 1 + t⁻¹ := add_pos one_pos (inv_pos.mpr ht0)
    have hlog : Real.log (1 + t⁻¹) ≤ (2 / α) * 2 ^ (α / 2) * t ^ (-α / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1t (α / 2))
      have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 / α by positivity)
      rw [Real.log_rpow h1t, ← mul_assoc, show 2 / α * (α / 2) = 1 by field_simp [hα0.ne'],
        one_mul] at hmul
      have h2t : (1 + t⁻¹) ^ (α / 2) ≤ (2 * t⁻¹) ^ (α / 2) :=
        Real.rpow_le_rpow h1t.le (by linarith) (by positivity)
      rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le,
        ← Real.rpow_neg ht0.le, show -(α / 2) = -α / 2 by ring] at h2t
      nlinarith [show 0 ≤ 2 / α by positivity]
    have hnn : 0 ≤ Real.log (1 + t⁻¹) * stableThorinDensity α t := mul_nonneg
      (Real.log_nonneg (by linarith [inv_nonneg.mpr ht0.le]))
      (stableThorinDensity_nonneg hα0 hα1 t)
    rw [Real.norm_of_nonneg hnn, stableThorinDensity_apply, ite_eq_left ht0]
    calc Real.log (1 + t⁻¹) * (c * t ^ (α - 1))
        ≤ ((2 / α) * 2 ^ (α / 2) * t ^ (-α / 2)) * (c * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right hlog (mul_nonneg hc (Real.rpow_nonneg ht0.le _))
      _ = (c * (2 / α) * 2 ^ (α / 2)) * (t ^ (-α / 2) * t ^ (α - 1)) := by ring
      _ = (c * (2 / α) * 2 ^ (α / 2)) * t ^ (α / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * stableThorinDensity α t) (Ioi 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ c * t ^ (α - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) zero_lt_one).const_mul c
    refine hpow.mono' (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one)
      le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht1 : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog : Real.log (1 + t⁻¹) ≤ t⁻¹ := by
      simpa using Real.log_le_sub_one_of_pos (add_pos one_pos (inv_pos.mpr ht0))
    have hnn : 0 ≤ Real.log (1 + t⁻¹) * stableThorinDensity α t := mul_nonneg
      (Real.log_nonneg (by linarith [inv_nonneg.mpr ht0.le]))
      (stableThorinDensity_nonneg hα0 hα1 t)
    rw [Real.norm_of_nonneg hnn, stableThorinDensity_apply, ite_eq_left ht0]
    calc Real.log (1 + t⁻¹) * (c * t ^ (α - 1)) ≤ t⁻¹ * (c * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right hlog (mul_nonneg hc (Real.rpow_nonneg ht0.le _))
      _ = c * (t ^ (-1 : ℝ) * t ^ (α - 1)) := by rw [Real.rpow_neg_one]; ring
      _ = c * t ^ (α - 2) := by rw [← Real.rpow_add ht0]; congr 2; ring
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

/-- Stieltjes transform of $z \tau_\alpha(t)$ equals $z \alpha s^{\alpha - 1}$ for $s > 0$
(Table 3 Row 2). -/
theorem stieltjes_stableThorinDensity {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z)
    (hs : 0 < s) :
    ∫ t in Ioi 0, (s + t)⁻¹ * (z * stableThorinDensity α t) = z * α * s ^ (α - 1) := by
  have hwt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * (z * stableThorinDensity α t))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_thorinWeight_stableThorinDensity hα0 hα1).const_mul z)
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hmeas : Measurable (fun t : ℝ ↦ z * stableThorinDensity α t) :=
    measurable_const.mul (measurable_stableThorinDensity α)
  have hnn : ∀ t, 0 ≤ z * stableThorinDensity α t :=
    fun t ↦ mul_nonneg hz (stableThorinDensity_nonneg hα0 hα1 t)
  rw [← laplace_ggcCanonicalDensity hmeas hnn hwt hs]
  have hcongr : ∫ x in Ioi 0, Real.exp (-(s * x)) * ggcCanonicalDensity
        (fun t ↦ z * stableThorinDensity α t) x =
      ∫ x in Ioi 0, Real.exp (-(s * x)) * (z * stableCanonicalDensity α x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [ggcCanonicalDensity_apply, ite_eq_left hx, laplace_stableThorinDensity hα0 hα1 hx]
  exact hcongr.trans (laplace_stableCanonicalDensity hα1 hs)

/-- Thorin–Bernstein representation of $s \mapsto z s^\alpha$ on $[0, \infty)$ by
$z \tau_\alpha(t)\,dt$. -/
theorem representsThorinBernstein_stableExponent {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 ≤ z) :
    TauCeti.RepresentsThorinBernstein
      (thorinMeasureOfDensity (fun t ↦ z * stableThorinDensity α t)) 0 0
      (fun s : ℝ ↦ z * s ^ α) := by
  have hwt : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t⁻¹) * (z * stableThorinDensity α t))
      (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_thorinWeight_stableThorinDensity hα0 hα1).const_mul z)
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hmeas : Measurable (fun t : ℝ ↦ z * stableThorinDensity α t) :=
    measurable_const.mul (measurable_stableThorinDensity α)
  have hnn : ∀ t, 0 ≤ z * stableThorinDensity α t :=
    fun t ↦ mul_nonneg hz (stableThorinDensity_nonneg hα0 hα1 t)
  refine TauCeti.representsThorinBernstein_iff.mpr ⟨thorinMeasureOfDensity_singleton_zero _,
    integrable_thorinWeight_thorinMeasureOfDensity hmeas hnn hwt, fun s (hs : 0 ≤ s) ↦ ?_⟩
  let g : ℝ → ℝ := ggcExponent (fun t ↦ z * stableThorinDensity α t)
  have hrep : TauCeti.RepresentsThorinBernstein
      (thorinMeasureOfDensity (fun t ↦ z * stableThorinDensity α t)) 0 0 g :=
    representsThorinBernstein_ggcExponent hmeas hnn hwt
  have hg_cont : ContinuousOn g (Ici 0) :=
    TauCeti.continuousOn_thorinTransform hrep.measure_singleton_zero hrep.integrable_weight
  have hf_cont : ContinuousOn (fun u : ℝ ↦ z * u ^ α) (Ici 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)
  have hconst : ∀ u ∈ Ioi (0 : ℝ), (z * u ^ α - g u) = (z * 1 ^ α - g 1) := by
    let h : ℝ → ℝ := fun u ↦ z * u ^ α - g u
    intro u hu
    refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := h)
      (fun v (hv : 0 < v) ↦ ?_) (fun v (hv : 0 < v) ↦ ?_) hu one_pos
    · exact (((Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul z).sub
        (hasDerivAt_ggcExponent hmeas hnn hwt hv)).differentiableAt.differentiableWithinAt
    · have hdv := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hv.ne')).const_mul z).sub
        (hasDerivAt_ggcExponent hmeas hnn hwt hv))
      rw [stieltjes_stableThorinDensity hα0 hα1 hz hv, mul_assoc] at hdv
      exact (hdv.congr_deriv (sub_self _)).deriv
  have hc0 : z * 1 ^ α - g 1 = 0 := by
    have hlim : Tendsto (fun u : ℝ ↦ z * u ^ α - g u) (𝓝[>] 0)
        (𝓝 (z * (0 : ℝ) ^ α - g 0)) :=
      (hf_cont.sub hg_cont 0 (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim' : Tendsto (fun u : ℝ ↦ z * u ^ α - g u) (𝓝[>] 0) (𝓝 (z * 1 ^ α - g 1)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ (hconst u hu).symm)
    have heq0 := tendsto_nhds_unique hlim' hlim
    rwa [Real.zero_rpow hα0.ne', mul_zero, hrep.apply_zero, NNReal.coe_zero, sub_self] at heq0
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · dsimp only
    rw [Real.zero_rpow hα0.ne', mul_zero, TauCeti.thorinTransform_zero, NNReal.coe_zero]
  · have hdiff := hconst s hs_pos
    rw [hc0] at hdiff; exact sub_eq_zero.mp hdiff

/-- Steutel–van Harn limit for the positive stable density (Table 3 Row 2 arrow $\downarrow_\ell$):
$\lim_{n \to \infty} n x f_\alpha(x \mid z / n) = z \rho_\alpha(x)$ for $x > 0$. -/
theorem tendsto_stable_steutel_van_harn {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * x * fα α (z / ((n : ℝ) + 1)) x)
      atTop (𝓝 (z * stableCanonicalDensity α x)) := by
  have hrewrite : ∀ n : ℕ, ((n : ℝ) + 1) * x * fα α (z / ((n : ℝ) + 1)) x =
      (α * z * x ^ (-α)) * Real.mWright α ((z / ((n : ℝ) + 1)) * x ^ (-α)) := fun n ↦ by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [fα_eq_rpow_mul_mWright hα0 hα1 (div_pos hz hn) hx,
      show -(α + 1) = (-1 : ℝ) + (-α) by ring, Real.rpow_add hx, Real.rpow_neg_one]
    field_simp [hn.ne', hx.ne']
  simp_rw [hrewrite]
  have h0 : Tendsto (fun n : ℕ ↦ (z / ((n : ℝ) + 1)) * x ^ (-α)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ z / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.mul_const (x ^ (-α))
  have hm := ((Real.continuous_mWright hα0 hα1).continuousAt.tendsto.comp h0).const_mul
    (α * z * x ^ (-α))
  have heq : (α * z * x ^ (-α)) * Real.mWright α 0 = z * stableCanonicalDensity α x := by
    rw [Real.mWright_zero]
    have hsin : Real.sin (Real.pi * α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'
    have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have hmul := (eq_div_iff hsin).mp (Real.Gamma_mul_Gamma_one_sub α)
    have hrefl : Real.pi⁻¹ * (Real.Gamma α * Real.sin (Real.pi * α)) = (Real.Gamma (1 - α))⁻¹ := by
      field_simp [Real.pi_pos.ne', hsin, hΓ1]; linarith [hmul]
    rw [hrefl, stableCanonicalDensity_apply, ite_eq_left hx]; ring
  rwa [heq] at hm

/-- Every positive stable law `stableLaw α z` (`0 < α < 1`, `0 < z`) is a generalized gamma
convolution (Table 3 Row 2 `stableGGC`). -/
theorem isGGC_stableLaw {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ProbabilityTheory.IsGGC (stableLaw α z) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  refine ProbabilityTheory.isGGC_of_isThorinBernsteinFunction
    (stableLaw_Iio_zero hα0 hα1 z) ?_
  have htb : TauCeti.IsThorinBernsteinFunction (fun s : ℝ ↦ z * s ^ α) :=
    TauCeti.isThorinBernsteinFunction_iff.mpr
      ⟨0, 0, thorinMeasureOfDensity (fun t ↦ z * stableThorinDensity α t),
        representsThorinBernstein_stableExponent hα0 hα1 hz.le⟩
  refine htb.congr fun s (hs : 0 ≤ s) ↦ ?_
  rw [laplace_stableLaw hα0 hα1 hz hs, Real.log_exp, neg_neg]

end

end Papers.arxiv_2609_22952
