module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_10949.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.SubExponential

/-!
# Gaussian Lyapunov Integral and Frullani Representation

Analytic integral representation of the Gaussian Lyapunov exponent `I(d, α₁, α₂)` and `I(d, α)`
for Constantin Kogler, Tassilo Schwarz, and Samuel Kittle, *Optimal Initialization in Depth:
Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`),
formalized under standard Lean axioms.

- **Main declarations**: `integrable_exp_mul_sq_genLeakyReLU`, `integral_exp_mul_sq_genLeakyReLU`,
  `integrableOn_frullani_log`, `frullani_log_eq`, `integrableOn_lyapunovIntegralGen`,
  `integrableOn_lyapunovIntegral`, `lyapunovIntegralGen_comm`, `lyapunovIntegralGen_abs`,
  `lyapunovIntegralGen_mul_left`, `stdGaussianVecMeasure`, `ae_pos_sum_sq_genLeakyReLU`,
  `integrable_sum_sq_genLeakyReLU`, `integrable_and_integral_log_sum_sq_genLeakyReLU`,
  `integrable_log_norm_applyActivation_genLeakyReLU`,
  `integral_log_norm_applyActivation_genLeakyReLU_eq`,
  `integral_log_norm_applyActivation_leakyReLU_eq`,
  `integral_log_norm_matAct_eq`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{GaussianFormula}` (`main.tex:339`),
  `\label{LyapunovGaussianFormula}` (`main.tex:336-341`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ

/-! ### 1. Moment Generating Function, Frullani's Identity, and Analytic Gaussian Integral -/

theorem comp_sq_genLeakyReLU_add_neg (F : ℝ → ℝ) (α₁ α₂ z : ℝ) :
    F ((genLeakyReLU α₁ α₂ z) ^ 2) + F ((genLeakyReLU α₁ α₂ (-z)) ^ 2) =
      F (α₁ ^ 2 * z ^ 2) + F (α₂ ^ 2 * z ^ 2) := by
  by_cases h : α₁ * z ≤ α₂ * z
  · have hneg : α₂ * (-z) ≤ α₁ * (-z) := by linarith
    have h1 : genLeakyReLU α₁ α₂ z = α₂ * z := by rw [genLeakyReLU_apply, max_eq_right h]
    have h2 : genLeakyReLU α₁ α₂ (-z) = α₁ * (-z) := by rw [genLeakyReLU_apply, max_eq_left hneg]
    rw [h1, h2]
    ring_nf
  · push Not at h
    have hle : α₂ * z ≤ α₁ * z := h.le
    have hneg : α₁ * (-z) ≤ α₂ * (-z) := by linarith
    have h1 : genLeakyReLU α₁ α₂ z = α₁ * z := by rw [genLeakyReLU_apply, max_eq_left hle]
    have h2 : genLeakyReLU α₁ α₂ (-z) = α₂ * (-z) := by rw [genLeakyReLU_apply, max_eq_right hneg]
    rw [h1, h2]
    ring_nf

theorem sq_genLeakyReLU_eq_or (α₁ α₂ z : ℝ) :
    (genLeakyReLU α₁ α₂ z) ^ 2 = α₁ ^ 2 * z ^ 2 ∨
      (genLeakyReLU α₁ α₂ z) ^ 2 = α₂ ^ 2 * z ^ 2 := by
  simp only [genLeakyReLU_apply]
  rcases max_choice (α₁ * z) (α₂ * z) with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

theorem integrable_and_integral_comp_sq_genLeakyReLU_of_map_neg_eq {ν : Measure ℝ}
    (hν : ν.map (fun z : ℝ ↦ -z) = ν) {F : ℝ → ℝ} (hFm : Measurable F) (α₁ α₂ : ℝ)
    (h₁ : Integrable (fun z : ℝ ↦ F (α₁ ^ 2 * z ^ 2)) ν)
    (h₂ : Integrable (fun z : ℝ ↦ F (α₂ ^ 2 * z ^ 2)) ν) :
    Integrable (fun z : ℝ ↦ F ((genLeakyReLU α₁ α₂ z) ^ 2)) ν ∧
      ∫ z, F ((genLeakyReLU α₁ α₂ z) ^ 2) ∂ν =
        (1 / 2 : ℝ) * ((∫ z, F (α₁ ^ 2 * z ^ 2) ∂ν) + ∫ z, F (α₂ ^ 2 * z ^ 2) ∂ν) := by
  have hint : Integrable (fun z : ℝ ↦ F ((genLeakyReLU α₁ α₂ z) ^ 2)) ν := by
    refine (h₁.norm.add h₂.norm).mono'
      ((hFm.comp ((continuous_genLeakyReLU α₁ α₂).pow 2).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rcases sq_genLeakyReLU_eq_or α₁ α₂ z with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨hint, ?_⟩
  have hneg_eq : ∫ z, F ((genLeakyReLU α₁ α₂ (-z)) ^ 2) ∂ν =
      ∫ z, F ((genLeakyReLU α₁ α₂ z) ^ 2) ∂ν := by
    have hmap := integral_map (μ := ν) (φ := fun z : ℝ ↦ -z) measurable_neg.aemeasurable
      (f := fun z : ℝ ↦ F ((genLeakyReLU α₁ α₂ z) ^ 2))
      (hν.symm ▸ hint.aestronglyMeasurable)
    simpa [hν] using hmap.symm
  have hsum : (∫ z, F ((genLeakyReLU α₁ α₂ z) ^ 2) ∂ν) +
      (∫ z, F ((genLeakyReLU α₁ α₂ (-z)) ^ 2) ∂ν) =
      (∫ z, F (α₁ ^ 2 * z ^ 2) ∂ν) + ∫ z, F (α₂ ^ 2 * z ^ 2) ∂ν := by
    have hint_neg : Integrable (fun z : ℝ ↦ F ((genLeakyReLU α₁ α₂ (-z)) ^ 2)) ν :=
      (integrable_map_measure (hν.symm ▸ hint.aestronglyMeasurable)
        measurable_neg.aemeasurable).mp (hν.symm ▸ hint)
    rw [← integral_add hint hint_neg, ← integral_add h₁ h₂]
    exact integral_congr_ae (Filter.Eventually.of_forall (comp_sq_genLeakyReLU_add_neg F α₁ α₂))
  linarith

private lemma gaussianReal_zero_map_neg (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
  simpa using (gaussianReal_map_neg (μ := 0) (v := v))

/-- Integrability of `exp (t * (genLeakyReLU α₁ α₂ z)^2)` under the standard normal law
`gaussianReal 0 1` whenever `2 * α₁^2 * t < 1` and `2 * α₂^2 * t < 1`. -/
theorem integrable_exp_mul_sq_genLeakyReLU' {α₁ α₂ t : ℝ}
    (ht₁ : 2 * α₁ ^ 2 * t < 1) (ht₂ : 2 * α₂ ^ 2 * t < 1) :
    Integrable (fun z : ℝ ↦ Real.exp (t * (genLeakyReLU α₁ α₂ z) ^ 2)) (gaussianReal 0 1) := by
  have h₁ : t ∈ integrableExpSet (fun z : ℝ ↦ α₁ ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (α₁ ^ 2) t).mpr (by linarith)
  have h₂ : t ∈ integrableExpSet (fun z : ℝ ↦ α₂ ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (α₂ ^ 2) t).mpr (by linarith)
  exact (integrable_and_integral_comp_sq_genLeakyReLU_of_map_neg_eq (gaussianReal_zero_map_neg 1)
    (F := fun u ↦ Real.exp (t * u)) (by fun_prop) α₁ α₂ h₁ h₂).1

/-- Integrability of `exp (t * (genLeakyReLU α₁ α₂ z)^2)` under `gaussianReal 0 1` for nonzero
slopes `α₁, α₂` and `t < min (1 / (2 * α₁^2)) (1 / (2 * α₂^2))`. -/
theorem integrable_exp_mul_sq_genLeakyReLU {α₁ α₂ t : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (ht : t < min (1 / (2 * α₁ ^ 2)) (1 / (2 * α₂ ^ 2))) :
    Integrable (fun z : ℝ ↦ Real.exp (t * (genLeakyReLU α₁ α₂ z) ^ 2)) (gaussianReal 0 1) := by
  have hp₁ : 0 < 2 * α₁ ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero h₁)
  have hp₂ : 0 < 2 * α₂ ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero h₂)
  exact integrable_exp_mul_sq_genLeakyReLU'
    ((lt_div_iff₀' hp₁).mp (lt_min_iff.mp ht).1) ((lt_div_iff₀' hp₂).mp (lt_min_iff.mp ht).2)

/-- Closed-form moment generating function of `(genLeakyReLU α₁ α₂ Z)^2` for `Z ~ N(0, 1)`
whenever `2 * α₁^2 * t < 1` and `2 * α₂^2 * t < 1`. -/
theorem integral_exp_mul_sq_genLeakyReLU' {α₁ α₂ t : ℝ}
    (ht₁ : 2 * α₁ ^ 2 * t < 1) (ht₂ : 2 * α₂ ^ 2 * t < 1) :
    ∫ z : ℝ, Real.exp (t * (genLeakyReLU α₁ α₂ z) ^ 2) ∂(gaussianReal 0 1) =
      (1 / 2 : ℝ) * (1 / Real.sqrt (1 - 2 * α₁ ^ 2 * t) +
        1 / Real.sqrt (1 - 2 * α₂ ^ 2 * t)) := by
  have hi₁ : t ∈ integrableExpSet (fun z : ℝ ↦ α₁ ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (α₁ ^ 2) t).mpr (by linarith)
  have hi₂ : t ∈ integrableExpSet (fun z : ℝ ↦ α₂ ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (α₂ ^ 2) t).mpr (by linarith)
  have heq := (integrable_and_integral_comp_sq_genLeakyReLU_of_map_neg_eq
    (gaussianReal_zero_map_neg 1) (F := fun u ↦ Real.exp (t * u)) (by fun_prop) α₁ α₂ hi₁ hi₂).2
  have hm₁ := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := α₁ ^ 2) (t := t) (by linarith)
  have hm₂ := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := α₂ ^ 2) (t := t) (by linarith)
  have hrpow : ∀ u : ℝ, 0 < u → u ^ (-1 / 2 : ℝ) = 1 / Real.sqrt u := fun u hu ↦ by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow,
      one_div]
  rw [mgf, hrpow _ (by linarith)] at hm₁
  rw [mgf, hrpow _ (by linarith)] at hm₂
  change ∫ z : ℝ, Real.exp (t * (genLeakyReLU α₁ α₂ z) ^ 2) ∂(gaussianReal 0 1) = _
  rw [heq, hm₁, hm₂]
  ring_nf

/-- Moment generating function of `(genLeakyReLU α₁ α₂ Z)^2` for `Z ~ N(0, 1)`, nonzero slopes
`α₁, α₂`, and `t < min (1 / (2 * α₁^2)) (1 / (2 * α₂^2))`. -/
theorem integral_exp_mul_sq_genLeakyReLU {α₁ α₂ t : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (ht : t < min (1 / (2 * α₁ ^ 2)) (1 / (2 * α₂ ^ 2))) :
    ∫ z : ℝ, Real.exp (t * (genLeakyReLU α₁ α₂ z) ^ 2) ∂(gaussianReal 0 1) =
      (1 / 2 : ℝ) * (1 / Real.sqrt (1 - 2 * α₁ ^ 2 * t) +
        1 / Real.sqrt (1 - 2 * α₂ ^ 2 * t)) := by
  have hp₁ : 0 < 2 * α₁ ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero h₁)
  have hp₂ : 0 < 2 * α₂ ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero h₂)
  exact integral_exp_mul_sq_genLeakyReLU'
    ((lt_div_iff₀' hp₁).mp (lt_min_iff.mp ht).1) ((lt_div_iff₀' hp₂).mp (lt_min_iff.mp ht).2)

private lemma abs_exp_neg_sub_exp_neg_mul_div_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    |(Real.exp (-t) - Real.exp (-x * t)) / t| ≤ 1 + x := by
  have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h3 : 0 ≤ 1 - Real.exp (-x * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h4 : 1 - Real.exp (-x * t) ≤ x * t := by linarith [Real.add_one_le_exp (-x * t)]
  have hnum : |Real.exp (-t) - Real.exp (-x * t)| ≤ (1 + x) * t := by
    rw [show Real.exp (-t) - Real.exp (-x * t) =
      (1 - Real.exp (-x * t)) - (1 - Real.exp (-t)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h3, abs_of_nonneg h1]; nlinarith)
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact hnum

/-- Integrability of the Frullani integrand `(exp (-t) - exp (-x * t)) / t` on `(0, ∞)` for
`0 < x`. -/
theorem integrableOn_frullani_log {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-x * t)) / t) (Ioi 0) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm]
  refine IntegrableOn.union ?_ ?_
  · have hconst : IntegrableOn (fun _ : ℝ ↦ 1 + x) (Ioc 0 1) volume :=
      integrableOn_const (hs := by simp [Real.volume_Ioc])
    refine hconst.mono'
      (((Measurable.sub (by fun_prop) (by fun_prop)).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_exp_neg_sub_exp_neg_mul_div_le hx.le ht.1
  · have hexp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) volume :=
      integrableOn_exp_neg_Ioi 1
    have hexpx : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t)) (Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 1
    refine (hexp1.add hexpx).mono'
      (((Measurable.sub (by fun_prop) (by fun_prop)).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    calc |Real.exp (-t) - Real.exp (-x * t)| / t
        ≤ |Real.exp (-t) - Real.exp (-x * t)| := div_le_self (abs_nonneg _) ht.le
      _ ≤ |Real.exp (-t)| + |Real.exp (-x * t)| := abs_sub _ _
      _ = Real.exp (-t) + Real.exp (-x * t) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]

/-- Frullani's logarithmic integral identity: for `0 < x`,
`log x = ∫ t in (0, ∞), (exp (-t) - exp (-x * t)) / t`. -/
theorem frullani_log_eq {x : ℝ} (hx : 0 < x) :
    Real.log x = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-x * t)) / t := by
  have hf : LocallyIntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume :=
    (integrableOn_exp_neg_Ioi 0).locallyIntegrableOn
  have hL : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have heq_fn : (fun t : ℝ ↦ t⁻¹ • (Real.exp (-(1 * t)) - Real.exp (-(x * t)))) =
      fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-x * t)) / t := by
    ext t; simp [div_eq_inv_mul, neg_mul]
  have hfrul := Frullani.integral_Ioi_eq hf zero_lt_one hx hL hR
    (by rw [heq_fn]; exact integrableOn_frullani_log hx)
  rw [heq_fn] at hfrul
  simpa using hfrul.symm

private lemma one_sub_inv_sqrt_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - 1 / Real.sqrt (1 + u) ∧ 1 - 1 / Real.sqrt (1 + u) ≤ u := by
  have hs1 : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr (by linarith)
  have hsp : 0 < Real.sqrt (1 + u) := zero_lt_one.trans_le hs1
  constructor
  · exact sub_nonneg.mpr (div_le_one_of_le₀ hs1 hsp.le)
  · rw [one_sub_div hsp.ne', div_le_iff₀ hsp]
    have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
    nlinarith [hs1, hsq]

private lemma one_sub_pow_le_nat_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    0 ≤ 1 - x ^ d ∧ 1 - x ^ d ≤ (d : ℝ) * (1 - x) := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hx0 hx1), ?_⟩
  induction d with
  | zero => simp
  | succ n ih =>
    push_cast
    have hpow : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
    have hrew : 1 - x ^ (n + 1) = (1 - x ^ n) + x ^ n * (1 - x) := by ring
    rw [hrew]
    nlinarith [mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hx1)]

/-- Integrability on `(0, ∞)` of the integrand defining `lyapunovIntegralGen d α₁ α₂` for `1 ≤ d`
and nonzero slopes `α₁, α₂`. -/
theorem integrableOn_lyapunovIntegralGen {d : ℕ} (hd : 1 ≤ d) {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
      (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) +
        1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d) / (2 * t)) (Ioi 0) volume := by
  let M : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) + 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t))
  have hM_pow : ∀ t : ℝ, (1 / (2 : ℝ) ^ d) *
      (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) + 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d =
      M t ^ d := fun t ↦ by simp only [M, mul_pow, one_div, inv_pow]
  have hmeas : Measurable (fun t : ℝ ↦ (Real.exp (-t) - M t ^ d) / (2 * t)) := by fun_prop
  simp_rw [hM_pow]
  rw [(Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 1 + (d : ℝ) * (α₁ ^ 2 + α₂ ^ 2))
      (hs := by simp [Real.volume_Ioc])).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hb₁ := one_sub_inv_sqrt_one_add_le (u := 2 * α₁ ^ 2 * t) (by positivity)
    have hb₂ := one_sub_inv_sqrt_one_add_le (u := 2 * α₂ ^ 2 * t) (by positivity)
    have hM0 : 0 ≤ M t := by dsimp [M]; positivity
    have hM1 : M t ≤ 1 := by dsimp [M]; linarith [hb₁.1, hb₂.1]
    have h1M : 1 - M t ≤ (α₁ ^ 2 + α₂ ^ 2) * t := by dsimp [M]; linarith [hb₁.2, hb₂.2]
    have hMd := one_sub_pow_le_nat_mul hM0 hM1 d
    have hexp0 : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hexp1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * t),
      div_le_iff₀ (by positivity)]
    rw [show Real.exp (-t) - M t ^ d = (1 - M t ^ d) - (1 - Real.exp (-t)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hMd.1, abs_of_nonneg hexp0]
    have hMd_le : 1 - M t ^ d ≤ (d : ℝ) * ((α₁ ^ 2 + α₂ ^ 2) * t) :=
      hMd.2.trans (mul_le_mul_of_nonneg_left h1M (Nat.cast_nonneg d))
    nlinarith [sq_nonneg α₁, sq_nonneg α₂]
  · let a : ℝ := min (α₁ ^ 2) (α₂ ^ 2)
    have ha : 0 < a := lt_min (sq_pos_of_ne_zero h₁) (sq_pos_of_ne_zero h₂)
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) volume :=
      integrableOn_exp_neg_Ioi 1
    have hrpow : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (2 * a))⁻¹ * t ^ (-3 / 2 : ℝ))
        (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
    refine (hexp.add hrpow).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hM0 : 0 ≤ M t := by dsimp [M]; positivity
    have hM1 : M t ≤ 1 := by
      have hb₁ := (one_sub_inv_sqrt_one_add_le (u := 2 * α₁ ^ 2 * t) (by positivity)).1
      have hb₂ := (one_sub_inv_sqrt_one_add_le (u := 2 * α₂ ^ 2 * t) (by positivity)).1
      dsimp [M]; linarith
    have hMd_le_M : M t ^ d ≤ M t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
      simpa [pow_add] using mul_le_of_le_one_right hM0 (pow_le_one₀ hM0 hM1)
    have hM_bound : M t ≤ (Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ) := by
      have hsq₁ : Real.sqrt (2 * a * t) ≤ Real.sqrt (1 + 2 * α₁ ^ 2 * t) :=
        Real.sqrt_le_sqrt (by nlinarith [min_le_left (α₁ ^ 2) (α₂ ^ 2)])
      have hsq₂ : Real.sqrt (2 * a * t) ≤ Real.sqrt (1 + 2 * α₂ ^ 2 * t) :=
        Real.sqrt_le_sqrt (by nlinarith [min_le_right (α₁ ^ 2) (α₂ ^ 2)])
      have hpos_at : 0 < Real.sqrt (2 * a * t) := Real.sqrt_pos.mpr (by positivity)
      have hi₁ : 1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) ≤ 1 / Real.sqrt (2 * a * t) :=
        one_div_le_one_div_of_le hpos_at hsq₁
      have hi₂ : 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t) ≤ 1 / Real.sqrt (2 * a * t) :=
        one_div_le_one_div_of_le hpos_at hsq₂
      have hrew : 1 / Real.sqrt (2 * a * t) = (Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), one_div, mul_inv,
          show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      dsimp [M]; linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
    calc |Real.exp (-t) - M t ^ d| / (2 * t)
        ≤ (Real.exp (-t) + M t ^ d) / (2 * t) := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg hM0 d)]
      _ = Real.exp (-t) / (2 * t) + M t ^ d / (2 * t) := add_div _ _ _
      _ ≤ Real.exp (-t) + (Real.sqrt (2 * a))⁻¹ * t ^ (-3 / 2 : ℝ) := by
          refine add_le_add ?_ ?_
          · exact div_le_self (Real.exp_pos _).le (by linarith)
          · calc M t ^ d / (2 * t) ≤ M t / t :=
                  div_le_div₀ hM0 hMd_le_M ht0 (by linarith)
              _ ≤ ((Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ)) / t :=
                  div_le_div_of_nonneg_right hM_bound ht0.le
              _ = (Real.sqrt (2 * a))⁻¹ * t ^ (-3 / 2 : ℝ) := by
                  rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']
                  norm_num

/-- Integrability on `(0, ∞)` of the integrand defining `lyapunovIntegral d α` for `1 ≤ d` and
`α ≠ 0`. -/
theorem integrableOn_lyapunovIntegral {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
      (1 / Real.sqrt (1 + 2 * t) + 1 / Real.sqrt (1 + 2 * α ^ 2 * t)) ^ d) / (2 * t))
      (Ioi 0) volume := by
  simpa using integrableOn_lyapunovIntegralGen hd one_ne_zero hα

/-- Symmetry of `lyapunovIntegralGen d α₁ α₂` in the two slope parameters. -/
theorem lyapunovIntegralGen_comm (d : ℕ) (α₁ α₂ : ℝ) :
    lyapunovIntegralGen d α₁ α₂ = lyapunovIntegralGen d α₂ α₁ := by
  simp only [lyapunovIntegralGen_def]
  congr 1; ext t; rw [add_comm (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t))]

/-- Sign-invariance of `lyapunovIntegralGen d α₁ α₂` under taking absolute values of the slopes. -/
@[simp] theorem lyapunovIntegralGen_abs (d : ℕ) (α₁ α₂ : ℝ) :
    lyapunovIntegralGen d |α₁| |α₂| = lyapunovIntegralGen d α₁ α₂ := by
  simp [lyapunovIntegralGen_def, sq_abs]

/-- Homogeneity scaling identity `I(d, c α₁, c α₂) = log |c| + I(d, α₁, α₂)` for `1 ≤ d` and
nonzero `c, α₁, α₂`. -/
theorem lyapunovIntegralGen_mul_left {d : ℕ} (hd : 1 ≤ d) {c α₁ α₂ : ℝ}
    (hc : c ≠ 0) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    lyapunovIntegralGen d (c * α₁) (c * α₂) = Real.log |c| + lyapunovIntegralGen d α₁ α₂ := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let g : ℝ → ℝ := fun t ↦ (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
    (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) + 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d) / (2 * t)
  have hg_int : IntegrableOn g (Ioi 0) volume := integrableOn_lyapunovIntegralGen hd h₁ h₂
  have hg_comp : IntegrableOn (fun t : ℝ ↦ c ^ 2 * g (c ^ 2 * t)) (Ioi 0) volume := by
    refine ((integrableOn_Ioi_comp_mul_left_iff g 0 hc2).mpr ?_).const_mul (c ^ 2)
    simpa using hg_int
  have hfrul_int : IntegrableOn
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ((Real.exp (-t) - Real.exp (-(c ^ 2) * t)) / t))
      (Ioi 0) volume := (integrableOn_frullani_log hc2).const_mul (1 / 2)
  have hsplit : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
        (1 / Real.sqrt (1 + 2 * (c * α₁) ^ 2 * t) +
          1 / Real.sqrt (1 + 2 * (c * α₂) ^ 2 * t)) ^ d) / (2 * t) =
      (1 / 2 : ℝ) * ((Real.exp (-t) - Real.exp (-(c ^ 2) * t)) / t) + c ^ 2 * g (c ^ 2 * t) := by
    intro t ht
    have htne : t ≠ 0 := (mem_Ioi.mp ht).ne'
    dsimp only [g]
    have hrew1 : 2 * (c * α₁) ^ 2 * t = 2 * α₁ ^ 2 * (c ^ 2 * t) := by ring
    have hrew2 : 2 * (c * α₂) ^ 2 * t = 2 * α₂ ^ 2 * (c ^ 2 * t) := by ring
    have hrew3 : -(c ^ 2 * t) = -(c ^ 2) * t := by ring
    rw [hrew1, hrew2, hrew3]
    field_simp [htne, hc2.ne']
    ring
  rw [lyapunovIntegralGen_def, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add hfrul_int hg_comp]
  have h1 : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * ((Real.exp (-t) - Real.exp (-(c ^ 2) * t)) / t) =
      Real.log |c| := by
    rw [integral_const_mul, ← frullani_log_eq hc2, ← sq_abs, Real.log_pow]
    ring
  have h2 : ∫ t in Ioi (0 : ℝ), c ^ 2 * g (c ^ 2 * t) = lyapunovIntegralGen d α₁ α₂ := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hc2, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc2.ne', one_mul, lyapunovIntegralGen_def]
  rw [h1, h2]

/-- Standard Gaussian product law `N(0, 1)^d` on `Fin d → ℝ`. -/
@[expose] def stdGaussianVecMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

theorem stdGaussianVecMeasure_def (d : ℕ) :
    stdGaussianVecMeasure d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := rfl

scoped instance instIsProbabilityMeasureStdGaussianVecMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianVecMeasure d) := by
  rw [stdGaussianVecMeasure_def]; infer_instance

private lemma measurePreserving_col_zero_iidGaussian (d : ℕ) [NeZero d] (σ : ℝ) :
    MeasurePreserving (fun W : Mat[d] ↦ fun i : Fin d ↦ W i 0) (iidGaussianMatrixMeasure d σ)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let emb : Fin d ↪ Fin d × Fin d := ⟨fun i ↦ (i, 0), fun i₁ i₂ h ↦ congrArg Prod.fst h⟩
  have h1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin d × Fin d ↦ gaussianReal 0 v) emb
  have hm_of : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  have hm_col : Measurable (fun W : Mat[d] ↦ fun i : Fin d ↦ W i 0) :=
    Measurable.of_eval fun i ↦ Matrix.measurable_apply (i := i) (j := 0)
  refine ⟨hm_col, ?_⟩
  rw [iidGaussianMatrixMeasure_def, gaussianMatrixMeasure_def,
    Measure.map_map hm_col hm_of]
  exact h1.map_eq

private lemma map_const_mul_stdGaussianVecMeasure (d : ℕ) (σ : ℝ) :
    (stdGaussianVecMeasure d).map (fun Z : Fin d → ℝ ↦ fun i : Fin d ↦ σ * Z i) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [stdGaussianVecMeasure_def]
  rw [Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 (1 : ℝ≥0))
    (f := fun _ : Fin d ↦ fun z : ℝ ↦ σ * z)
    fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
  congr 1; ext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

private lemma matAct_single_zero {d : ℕ} [NeZero d] (W : Mat[d]) :
    matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) =
      WithLp.toLp 2 (fun i : Fin d ↦ W i 0) := by
  ext i
  rw [matAct_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hsingle : EuclideanSpace.single (0 : Fin d) (1 : ℝ) =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis 0 := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [hsingle, Matrix.toLin_self]
  let x : Euc[d] := WithLp.toLp 2 (fun j : Fin d ↦ W j 0)
  have hbasis : (∑ j : Fin d, W j 0 • (EuclideanSpace.basisFun (Fin d) ℝ).toBasis j) = x := by
    rw [OrthonormalBasis.coe_toBasis]
    have hcoeff : ∀ j : Fin d, W j 0 = ((EuclideanSpace.basisFun (Fin d) ℝ).repr x).ofLp j :=
      fun j ↦ (EuclideanSpace.basisFun_repr (Fin d) ℝ x j).symm
    simp_rw [hcoeff]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr_symm x
  rw [hbasis]

/-- Almost sure positivity of `∑ i, (genLeakyReLU α₁ α₂ (Z i))^2` under `stdGaussianVecMeasure d`
for `d ≥ 1` and `α₁, α₂ ≠ 0`. -/
theorem ae_pos_sum_sq_genLeakyReLU {d : ℕ} [NeZero d] {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      0 < ∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2 := by
  have hmp : MeasurePreserving (Function.eval (0 : Fin d))
      (stdGaussianVecMeasure d) (gaussianReal 0 1) := by
    rw [stdGaussianVecMeasure_def]
    exact measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) (0 : Fin d)
  have hnull : (stdGaussianVecMeasure d) {Z : Fin d → ℝ | Z 0 = 0} = 0 := by
    have hpre : {Z : Fin d → ℝ | Z 0 = 0} =
        Function.eval (0 : Fin d) ⁻¹' ({(0 : ℝ)} : Set ℝ) := rfl
    have hmeas0 : NullMeasurableSet ({(0 : ℝ)} : Set ℝ) (gaussianReal 0 1) :=
      (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
    rw [hpre, hmp.measure_preimage hmeas0]
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact @measure_singleton ℝ _ (gaussianReal 0 1) _ 0
  rw [ae_iff]
  refine measure_mono_null (fun Z hZ ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_lt] at hZ
  have hle : (genLeakyReLU α₁ α₂ (Z 0)) ^ 2 ≤ ∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin d ↦ (genLeakyReLU α₁ α₂ (Z i)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin d))
  have h0 : (genLeakyReLU α₁ α₂ (Z 0)) ^ 2 = 0 := le_antisymm (hle.trans hZ) (sq_nonneg _)
  exact (genLeakyReLU_eq_zero_iff h₁ h₂ (Z 0)).mp (sq_eq_zero_iff.mp h0)

/-- Integrability of `∑ i, (genLeakyReLU α₁ α₂ (Z i))^2` under `stdGaussianVecMeasure d`. -/
theorem integrable_sum_sq_genLeakyReLU (d : ℕ) (α₁ α₂ : ℝ) :
    Integrable (fun Z : Fin d → ℝ ↦ ∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2)
      (stdGaussianVecMeasure d) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hmp : MeasurePreserving (Function.eval i) (stdGaussianVecMeasure d) (gaussianReal 0 1) := by
    rw [stdGaussianVecMeasure_def]
    exact measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
  have hsq : Integrable (fun z : ℝ ↦ (max |α₁| |α₂| * |z|) ^ 2) (gaussianReal 0 1) := by
    have hid2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    simpa [mul_pow, sq_abs] using hid2.const_mul (max |α₁| |α₂| ^ 2)
  have h1d : Integrable (fun z : ℝ ↦ (genLeakyReLU α₁ α₂ z) ^ 2) (gaussianReal 0 1) := by
    refine hsq.mono' (((continuous_genLeakyReLU α₁ α₂).pow 2).measurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (genLeakyReLU α₁ α₂ z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_genLeakyReLU_bounds α₁ α₂ z).2 2
  exact hmp.integrable_comp_of_integrable h1d

/-- Integrability and exact expectation `E[log (∑ i, (genLeakyReLU α₁ α₂ (Z i))^2)] =
2 * I(d, α₁, α₂)` under `stdGaussianVecMeasure d` for `d ≥ 1` and `α₁, α₂ ≠ 0`. -/
theorem integrable_and_integral_log_sum_sq_genLeakyReLU {d : ℕ} [NeZero d] {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    Integrable (fun Z : Fin d → ℝ ↦ Real.log (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2))
      (stdGaussianVecMeasure d) ∧
      ∫ Z, Real.log (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2) ∂(stdGaussianVecMeasure d) =
        2 * lyapunovIntegralGen d α₁ α₂ := by
  have hd : 1 ≤ d := NeZero.one_le
  let P := stdGaussianVecMeasure d
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let S : (Fin d → ℝ) → ℝ := fun Z ↦ ∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2
  let K : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ (Real.exp (-p.2) - Real.exp (-p.2 * S p.1)) / p.2
  let M : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) + 1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t))
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ ((continuous_genLeakyReLU α₁ α₂).pow 2).measurable.comp
      (measurable_pi_apply i)
  have hKm : Measurable K := by fun_prop
  have hS_int : Integrable S P := integrable_sum_sq_genLeakyReLU d α₁ α₂
  have hS_nonneg : ∀ Z, 0 ≤ S Z := fun Z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpS_int : ∀ t : ℝ, 0 < t → Integrable (fun Z ↦ Real.exp (-t * S Z)) P := by
    intro t ht
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hS_nonneg Z])
  have hexpS_eq : ∀ t : ℝ, 0 < t → ∫ Z, Real.exp (-t * S Z) ∂P = M t ^ d := by
    intro t ht
    change mgf (fun Z : Fin d → ℝ ↦ ∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2)
      (stdGaussianVecMeasure d) (-t) = M t ^ d
    rw [stdGaussianVecMeasure_def,
      TauCeti.mgf_sum_pi (fun _ z ↦ (genLeakyReLU α₁ α₂ z) ^ 2) (-t), Finset.prod_const,
      Finset.card_fin]
    congr 1
    have h1d := integral_exp_mul_sq_genLeakyReLU' (α₁ := α₁) (α₂ := α₂) (t := -t)
      (by nlinarith [sq_nonneg α₁]) (by nlinarith [sq_nonneg α₂])
    simpa [mgf, M, mul_neg] using h1d
  have hK_prod_int : Integrable K (P.prod ν) := by
    rw [integrable_prod_iff' hKm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simpa [K] using ((integrable_const (Real.exp (-t))).sub (hexpS_int t ht)).div_const t
    · change IntegrableOn (fun t : ℝ ↦ ∫ Z, ‖K (Z, t)‖ ∂P) (Ioi 0) volume
      rw [(Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm]
      have hm_norm : StronglyMeasurable (fun t : ℝ ↦ ∫ Z, ‖K (Z, t)‖ ∂P) :=
        hKm.norm.stronglyMeasurable.integral_prod_left'
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_const (C := 1 + ∫ Z, S Z ∂P)
          (hs := by simp [Real.volume_Ioc])).mono' hm_norm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ Z, ‖K (Z, t)‖ ∂P
            ≤ ∫ Z, (1 + S Z) ∂P := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((integrable_const 1).add hS_int) (Filter.Eventually.of_forall fun Z ↦ ?_)
              have hle := abs_exp_neg_sub_exp_neg_mul_div_le (hS_nonneg Z) ht0
              rw [show -S Z * t = -t * S Z by ring] at hle
              exact hle
          _ = 1 + ∫ Z, S Z ∂P := by
              rw [integral_add (integrable_const 1) hS_int, integral_const]; simp
      · let a : ℝ := min (α₁ ^ 2) (α₂ ^ 2)
        have ha : 0 < a := lt_min (sq_pos_of_ne_zero h₁) (sq_pos_of_ne_zero h₂)
        have hexp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) volume :=
          integrableOn_exp_neg_Ioi 1
        have hrpow : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (2 * a))⁻¹ * t ^ (-3 / 2 : ℝ))
            (Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
        refine (hexp1.add hrpow).mono' hm_norm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hle_int : ∫ Z, ‖K (Z, t)‖ ∂P ≤ (Real.exp (-t) + M t ^ d) / t := by
          calc ∫ Z, ‖K (Z, t)‖ ∂P
              ≤ ∫ Z, (Real.exp (-t) + Real.exp (-t * S Z)) / t ∂P := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (((integrable_const _).add (hexpS_int t ht0)).div_const t)
                  (Filter.Eventually.of_forall fun Z ↦ ?_)
                change |(Real.exp (-t) - Real.exp (-t * S Z)) / t| ≤
                  (Real.exp (-t) + Real.exp (-t * S Z)) / t
                rw [abs_div, abs_of_pos ht0]
                gcongr
                refine (abs_sub _ _).trans ?_
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            _ = (Real.exp (-t) + M t ^ d) / t := by
                rw [integral_div, integral_add (integrable_const _) (hexpS_int t ht0),
                  integral_const, hexpS_eq t ht0]
                simp
        have hM0 : 0 ≤ M t := by dsimp [M]; positivity
        have hM1 : M t ≤ 1 := by
          have hb₁ := (one_sub_inv_sqrt_one_add_le (u := 2 * α₁ ^ 2 * t) (by positivity)).1
          have hb₂ := (one_sub_inv_sqrt_one_add_le (u := 2 * α₂ ^ 2 * t) (by positivity)).1
          dsimp [M]; linarith
        have hMd_le_M : M t ^ d ≤ M t := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
          simpa [pow_add] using mul_le_of_le_one_right hM0 (pow_le_one₀ hM0 hM1)
        have hM_bound : M t ≤ (Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ) := by
          have hsq₁ : Real.sqrt (2 * a * t) ≤ Real.sqrt (1 + 2 * α₁ ^ 2 * t) :=
            Real.sqrt_le_sqrt (by nlinarith [min_le_left (α₁ ^ 2) (α₂ ^ 2)])
          have hsq₂ : Real.sqrt (2 * a * t) ≤ Real.sqrt (1 + 2 * α₂ ^ 2 * t) :=
            Real.sqrt_le_sqrt (by nlinarith [min_le_right (α₁ ^ 2) (α₂ ^ 2)])
          have hpos_at : 0 < Real.sqrt (2 * a * t) := Real.sqrt_pos.mpr (by positivity)
          have hi₁ := one_div_le_one_div_of_le hpos_at hsq₁
          have hi₂ := one_div_le_one_div_of_le hpos_at hsq₂
          have hrew : 1 / Real.sqrt (2 * a * t) = (Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by positivity), one_div, mul_inv,
              show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
          dsimp [M]; linarith
        refine hle_int.trans ?_
        rw [add_div]
        refine add_le_add (div_le_self (Real.exp_pos _).le ht.le) ?_
        calc M t ^ d / t ≤ M t / t := div_le_div_of_nonneg_right hMd_le_M ht0.le
          _ ≤ ((Real.sqrt (2 * a))⁻¹ * t ^ (-1 / 2 : ℝ)) / t :=
              div_le_div_of_nonneg_right hM_bound ht0.le
          _ = (Real.sqrt (2 * a))⁻¹ * t ^ (-3 / 2 : ℝ) := by
              rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']; norm_num
  have hae_frul : ∀ᵐ Z ∂P, ∫ t, K (Z, t) ∂ν = Real.log (S Z) := by
    filter_upwards [ae_pos_sum_sq_genLeakyReLU h₁ h₂] with Z hZ
    have heq : (fun t : ℝ ↦ K (Z, t)) = fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-S Z * t)) / t := by
      ext t; dsimp [K]; ring_nf
    rw [heq]
    exact (frullani_log_eq hZ).symm
  have hint_left : Integrable (fun Z ↦ ∫ t, K (Z, t) ∂ν) P := hK_prod_int.integral_prod_left
  have hint_log : Integrable (fun Z ↦ Real.log (S Z)) P := hint_left.congr hae_frul
  refine ⟨hint_log, ?_⟩
  rw [← integral_congr_ae hae_frul, ← integral_prod K hK_prod_int, integral_prod_symm K hK_prod_int]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ Z, K (Z, t) ∂P =
      2 * ((Real.exp (-t) - (1 / (2 : ℝ) ^ d) *
        (1 / Real.sqrt (1 + 2 * α₁ ^ 2 * t) +
          1 / Real.sqrt (1 + 2 * α₂ ^ 2 * t)) ^ d) / (2 * t)) := by
    intro t (ht : 0 < t)
    dsimp [K]
    rw [integral_div, integral_sub (integrable_const _) (hexpS_int t ht), integral_const,
      hexpS_eq t ht]
    simp only [P, probReal_univ, one_smul, M, mul_pow, one_div, inv_pow]
    field_simp [ht.ne']
  change ∫ t in Ioi (0 : ℝ), (∫ Z, K (Z, t) ∂P) = 2 * lyapunovIntegralGen d α₁ α₂
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, lyapunovIntegralGen_def]

/-- Integrability of `log ‖φ(W e₁)‖` under the centered i.i.d. Gaussian matrix measure
`iidGaussianMatrixMeasure d σ` (`d ≥ 1`, `σ > 0`, `α₁ ≠ 0`, `α₂ ≠ 0`). -/
theorem integrable_log_norm_applyActivation_genLeakyReLU {d : ℕ} [NeZero d]
    {σ α₁ α₂ : ℝ} (hσ : 0 < σ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    Integrable (fun W : Mat[d] ↦ Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖) (iidGaussianMatrixMeasure d σ) := by
  let f : (Fin d → ℝ) → ℝ := fun v ↦
    Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 v)‖
  have hfm : Measurable f := by
    have hc : Continuous (fun v : Fin d → ℝ ↦
        ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 v)‖) :=
      continuous_norm.comp ((continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp
        (PiLp.continuous_toLp 2 _))
    exact Real.measurable_log.comp hc.measurable
  have hcol := measurePreserving_col_zero_iidGaussian d σ
  have hmap := map_const_mul_stdGaussianVecMeasure d σ
  have hf_Z : ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      Real.log σ + (1 / 2 : ℝ) * Real.log (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2) =
        f (fun i ↦ σ * Z i) := by
    filter_upwards [ae_pos_sum_sq_genLeakyReLU h₁ h₂] with Z hZ
    dsimp [f]
    have hnorm : ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 (fun i ↦ σ * Z i))‖ =
        σ * Real.sqrt (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2) := by
      have hsmul : WithLp.toLp 2 (fun i ↦ σ * Z i) = σ • WithLp.toLp 2 Z := rfl
      rw [hsmul, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hσ, norm_smul,
        Real.norm_of_nonneg hσ.le, EuclideanSpace.norm_eq]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [applyActivation_ofLp, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Real.log_mul hσ.ne' (Real.sqrt_pos.mpr hZ).ne', Real.log_sqrt hZ.le]
    simp only [genLeakyReLU_apply]
    ring
  have hint_Z : Integrable (fun Z : Fin d → ℝ ↦ f (fun i ↦ σ * Z i)) (stdGaussianVecMeasure d) :=
    ((integrable_const (Real.log σ)).add
      ((integrable_and_integral_log_sum_sq_genLeakyReLU h₁ h₂).1.const_mul (1 / 2))).congr hf_Z
  have hm_mul : Measurable (fun Z : Fin d → ℝ ↦ fun i : Fin d ↦ σ * Z i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hint_pi : Integrable f (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
    rw [← hmap]
    exact (integrable_map_measure (hmap.symm ▸ hfm.aestronglyMeasurable) hm_mul.aemeasurable).mpr
      hint_Z
  have hcomp : (fun W : Mat[d] ↦ Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖) =
      f ∘ fun W : Mat[d] ↦ fun i : Fin d ↦ W i 0 := by
    ext W
    change Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖ = f (fun i : Fin d ↦ W i 0)
    rw [matAct_single_zero]
  rw [hcomp]
  exact hcol.integrable_comp_of_integrable hint_pi

/-- Closed-form expectation `E[log ‖φ(W e₁)‖] = log σ + I(d, α₁, α₂)` for `W` sampled from
`iidGaussianMatrixMeasure d σ` (`d ≥ 1`, `σ > 0`, `α₁ ≠ 0`, `α₂ ≠ 0`). -/
theorem integral_log_norm_applyActivation_genLeakyReLU_eq {d : ℕ} [NeZero d]
    {σ α₁ α₂ : ℝ} (hσ : 0 < σ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∫ W, Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖ ∂(iidGaussianMatrixMeasure d σ) =
      Real.log σ + lyapunovIntegralGen d α₁ α₂ := by
  let f : (Fin d → ℝ) → ℝ := fun v ↦
    Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 v)‖
  have hfm : Measurable f := by
    have hc : Continuous (fun v : Fin d → ℝ ↦
        ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 v)‖) :=
      continuous_norm.comp ((continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp
        (PiLp.continuous_toLp 2 _))
    exact Real.measurable_log.comp hc.measurable
  have hcol := measurePreserving_col_zero_iidGaussian d σ
  have hmap := map_const_mul_stdGaussianVecMeasure d σ
  have hm_mul : Measurable (fun Z : Fin d → ℝ ↦ fun i : Fin d ↦ σ * Z i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hf_Z : ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      f (fun i ↦ σ * Z i) = Real.log σ +
        (1 / 2 : ℝ) * Real.log (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2) := by
    filter_upwards [ae_pos_sum_sq_genLeakyReLU h₁ h₂] with Z hZ
    dsimp [f]
    have hnorm : ‖applyActivation (genLeakyReLU α₁ α₂) (WithLp.toLp 2 (fun i ↦ σ * Z i))‖ =
        σ * Real.sqrt (∑ i : Fin d, (genLeakyReLU α₁ α₂ (Z i)) ^ 2) := by
      have hsmul : WithLp.toLp 2 (fun i ↦ σ * Z i) = σ • WithLp.toLp 2 Z := rfl
      rw [hsmul, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hσ, norm_smul,
        Real.norm_of_nonneg hσ.le, EuclideanSpace.norm_eq]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [applyActivation_ofLp, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Real.log_mul hσ.ne' (Real.sqrt_pos.mpr hZ).ne', Real.log_sqrt hZ.le]
    simp only [genLeakyReLU_apply]
    ring
  have hcomp : (fun W : Mat[d] ↦ Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖) =
      fun W : Mat[d] ↦ f (fun i : Fin d ↦ W i 0) := by
    ext W
    rw [matAct_single_zero]
  rw [hcomp, ← integral_map hcol.aemeasurable (hcol.map_eq.symm ▸ hfm.aestronglyMeasurable),
    hcol.map_eq, ← hmap, integral_map hm_mul.aemeasurable (hmap ▸ hfm.aestronglyMeasurable),
    integral_congr_ae hf_Z]
  have hlogS := integrable_and_integral_log_sum_sq_genLeakyReLU (d := d) h₁ h₂
  rw [integral_add (integrable_const (Real.log σ)) (hlogS.1.const_mul (1 / 2)),
    integral_const, integral_const_mul, hlogS.2]
  simp

/-- Specialization of `integral_log_norm_applyActivation_genLeakyReLU_eq` to `leakyReLU α`
(`α ≠ 0`), giving `E[log ‖φ(W e₁)‖] = log σ + I(d, α)`. -/
theorem integral_log_norm_applyActivation_leakyReLU_eq {d : ℕ} [NeZero d]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 0) :
    ∫ W, Real.log ‖applyActivation (leakyReLU α)
      (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖
      ∂(iidGaussianMatrixMeasure d σ) = Real.log σ + lyapunovIntegral d α := by
  rw [leakyReLU_eq_genLeakyReLU, lyapunovIntegral_def]
  exact integral_log_norm_applyActivation_genLeakyReLU_eq hσ one_ne_zero hα

/-- Linear specialization (`α = 1`): `E[log ‖W e₁‖] = log σ + I(d, 1)` under
`iidGaussianMatrixMeasure d σ` (`d ≥ 1`, `σ > 0`). -/
theorem integral_log_norm_matAct_eq {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    ∫ W, Real.log ‖matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ))‖
      ∂(iidGaussianMatrixMeasure d σ) = Real.log σ + lyapunovIntegral d 1 := by
  have hid : applyActivation (d := d) (leakyReLU 1) = id := by
    ext v i; simp [leakyReLU_apply]
  simpa [hid] using integral_log_norm_applyActivation_leakyReLU_eq (d := d) hσ one_ne_zero

end Papers.arxiv_2602_10949

end
