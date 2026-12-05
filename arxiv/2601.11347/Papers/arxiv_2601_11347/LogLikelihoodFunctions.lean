module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.CoinBettingClass
public import Papers.arxiv_2601_11347.ERealConvexEnvelope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coin-Betting Log-Likelihood Ratio Functions and Convex Envelopes (arXiv:2601.11347)

Formalizes the functions $f_\alpha(x) = \log(1 + \alpha(x - \mu_0))$,
$F_{\alpha, \beta}(x) = \log((1 + \alpha(x - \mu_0)) / (1 + \beta(x - \mu_0)))$ (with conventions
$\log 0 = -\infty$ and $0 / 0 = 1$), and the endpoint affine interpolation $G_{\alpha, \beta}(x)$
from Section 3 (`\label{Sec:Results}`) and Appendix D of Sebastian Arnold and Eugenio Clerico,
*"Optimal e-values for testing the mean of a bounded random variable against a composite
alternative"* (`arXiv:2601.11347` v2), together with their monotonicity, convexity/concavity
regimes, and extended-real convex envelopes.

## Main declarations

- **Extended log-ratio (`0 / 0 = 1`, `log 0 = -∞`)**:
  `erealLogRatio`, `erealLogRatio_def`, `erealLogRatio_zero_zero`, `erealLogRatio_self`,
  `erealLogRatio_of_pos_zero`, `erealLogRatio_of_zero_pos`, `erealLogRatio_of_pos`,
  `erealLogRatio_eq_sub`, `erealLogRatio_mono_left`, `erealLogRatio_anti_right`.
- **Coin-betting log-likelihoods and linear interpolation**:
  `coinBetLog`, `coinBetLogRatio`, `coinBetLinearInterp`,
  `coinBetLogRatio_self`, `coinBetLinearInterp_self`,
  `coinBetLogRatio_monotone_x`, `coinBetLogRatio_antitone_x`,
  `coinBetLogRatio_mono_alpha_of_ge`, `coinBetLogRatio_anti_alpha_of_le`,
  `coinBetLogRatio_anti_beta_of_ge`, `coinBetLogRatio_mono_beta_of_le`.
- **Convexity, concavity, and extended convex envelopes**:
  `erealCEnvelope_coinBetLog`, `erealCEnvelope_coinBetLogRatio_of_concave`,
  `erealCEnvelope_coinBetLogRatio_of_convex`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 3 (`\label{Sec:Results}`) and Appendix D**: `coinBetLog`, `coinBetLogRatio`,
  `coinBetLinearInterp`, monotonicity and convexity/concavity regimes, `erealCEnvelope_coinBetLog`,
  `erealCEnvelope_coinBetLogRatio_of_concave`, `erealCEnvelope_coinBetLogRatio_of_convex`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Extended log-ratio (`0 / 0 = 1`, `log 0 = -∞`) -/

section ERealLogRatio

/-- Extended logarithm of the ratio `u / v` for nonnegative reals `u, v`, adopting the
conventions `0 / 0 = 1` (`log 1 = 0`), `u / 0 = +∞` for `u > 0`, and `log 0 = -∞`. -/
noncomputable def erealLogRatio (u v : ℝ) : EReal :=
  if u = 0 ∧ v = 0 then 0
  else if v = 0 then (if 0 < u then ⊤ else ⊥)
  else erealLog (u / v)

/-- Definitional expansion of `erealLogRatio`. -/
lemma erealLogRatio_def (u v : ℝ) :
    erealLogRatio u v =
      if u = 0 ∧ v = 0 then 0
      else if v = 0 then (if 0 < u then ⊤ else ⊥)
      else erealLog (u / v) := rfl

/-- Under `0 / 0 = 1`, `erealLogRatio 0 0 = 0`. -/
@[grind =]
lemma erealLogRatio_zero_zero : erealLogRatio 0 0 = 0 := by
  simp [erealLogRatio_def]

/-- For `0 < u`, `erealLogRatio u 0 = ⊤`. -/
@[simp]
lemma erealLogRatio_of_pos_zero {u : ℝ} (hu : 0 < u) : erealLogRatio u 0 = ⊤ := by
  simp [erealLogRatio_def, hu.ne', hu]

/-- For `0 < v`, `erealLogRatio 0 v = ⊥`. -/
@[simp]
lemma erealLogRatio_of_zero_pos {v : ℝ} (hv : 0 < v) : erealLogRatio 0 v = ⊥ := by
  simp [erealLogRatio_def, hv.ne']

/-- For `0 < u` and `0 < v`, `erealLogRatio u v = (Real.log (u / v) : EReal)`. -/
@[simp]
lemma erealLogRatio_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    erealLogRatio u v = (Real.log (u / v) : EReal) := by
  simp [erealLogRatio_def, hv.ne', erealLog_of_pos (div_pos hu hv)]

/-- For `0 ≤ u`, `erealLogRatio u u = 0`. -/
@[simp]
lemma erealLogRatio_self {u : ℝ} (hu : 0 ≤ u) : erealLogRatio u u = 0 := by
  rcases hu.eq_or_lt with rfl | hpos
  · exact erealLogRatio_zero_zero
  · rw [erealLogRatio_of_pos hpos hpos, div_self hpos.ne', Real.log_one, EReal.coe_zero]

/-- For `0 ≤ u` and `0 < v`, `erealLogRatio u v = erealLog u - erealLog v`. -/
lemma erealLogRatio_eq_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    erealLogRatio u v = erealLog u - erealLog v := by
  simp only [erealLogRatio_def, hv.ne', and_false, ↓reduceIte]
  exact erealLog_div hu hv

/-- For `0 < u` and `0 ≤ v`, `erealLogRatio u v = erealLog u - erealLog v`. -/
lemma erealLogRatio_eq_sub_of_pos_left {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    erealLogRatio u v = erealLog u - erealLog v := by
  rcases hv.eq_or_lt with rfl | hvpos
  · rw [erealLogRatio_of_pos_zero hu, erealLog_zero, sub_eq_add_neg, EReal.neg_bot,
      erealLog_of_pos hu, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · exact erealLogRatio_eq_sub hu.le hvpos

/-- Monotonicity of `erealLogRatio` in its first argument on `[0, ∞)`. -/
theorem erealLogRatio_mono_left {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv : 0 ≤ v) :
    erealLogRatio u₁ v ≤ erealLogRatio u₂ v := by
  rcases hv.eq_or_lt with rfl | hvpos
  · rcases hu₁.eq_or_lt with rfl | hu₁pos
    · rcases hu.eq_or_lt with rfl | hu₂pos
      · exact le_rfl
      · rw [erealLogRatio_zero_zero, erealLogRatio_of_pos_zero hu₂pos]; exact le_top
    · rw [erealLogRatio_of_pos_zero hu₁pos, erealLogRatio_of_pos_zero (hu₁pos.trans_le hu)]
  · rw [erealLogRatio_eq_sub hu₁ hvpos, erealLogRatio_eq_sub (hu₁.trans hu) hvpos]
    exact EReal.sub_le_sub (erealLog_mono hu) le_rfl

/-- Antitonicity of `erealLogRatio` in its second argument on `[0, ∞)`. -/
theorem erealLogRatio_anti_right {u v₁ v₂ : ℝ} (hu : 0 ≤ u) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    erealLogRatio u v₂ ≤ erealLogRatio u v₁ := by
  rcases hu.eq_or_lt with rfl | hupos
  · rcases hv₁.eq_or_lt with rfl | hv₁pos
    · rcases hv.eq_or_lt with rfl | hv₂pos
      · exact le_rfl
      · rw [erealLogRatio_of_zero_pos hv₂pos, erealLogRatio_zero_zero]; exact bot_le
    · rw [erealLogRatio_of_zero_pos (hv₁pos.trans_le hv), erealLogRatio_of_zero_pos hv₁pos]
  · rw [erealLogRatio_eq_sub_of_pos_left hupos (hv₁.trans hv),
      erealLogRatio_eq_sub_of_pos_left hupos hv₁]
    exact EReal.sub_le_sub le_rfl (erealLog_mono hv)

/-- Borel measurability of `x ↦ erealLogRatio (f x) (g x)` for measurable `f, g : α → ℝ`. -/
@[fun_prop]
theorem measurable_erealLogRatio {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ erealLogRatio (f x) (g x) := by
  simp_rw [erealLogRatio_def]
  exact Measurable.ite
    ((measurableSet_eq_fun hf measurable_const).inter (measurableSet_eq_fun hg measurable_const))
    measurable_const
    (Measurable.ite (measurableSet_eq_fun hg measurable_const)
      (Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const)
      (measurable_erealLog.comp (hf.div hg)))

end ERealLogRatio

/-! ### Coin-betting log-likelihoods `f_α`, `F_{α, β}`, and `G_{α, β}` -/

section CoinBetLogFunctions

/-- Log coin-betting e-variable `f_α(x) = log(1 + α (x - μ₀))` valued in `EReal`. -/
noncomputable def coinBetLog {a b : ℝ} (μ₀ α : ℝ) (x : Set.Icc a b) : EReal :=
  erealLog (coinBetEVar μ₀ α x)

/-- Definitional expansion of `coinBetLog`. -/
lemma coinBetLog_def {a b : ℝ} (μ₀ α : ℝ) (x : Set.Icc a b) :
    coinBetLog μ₀ α x = erealLog (coinBetEVar μ₀ α x) := rfl

/-- At `α = 0`, `coinBetLog μ₀ 0` vanishes identically. -/
@[simp, grind =]
lemma coinBetLog_zero {a b : ℝ} (μ₀ : ℝ) (x : Set.Icc a b) :
    coinBetLog μ₀ 0 x = 0 := by
  simp [coinBetLog_def]

/-- Borel measurability of `coinBetLog μ₀ α`. -/
@[fun_prop]
theorem measurable_coinBetLog {a b : ℝ} (μ₀ α : ℝ) :
    Measurable (coinBetLog (a := a) (b := b) μ₀ α) :=
  measurable_erealLog.comp (measurable_coinBetEVar μ₀ α)

/-- Log-likelihood ratio `F_{α, β}(x) = log((1 + α(x - μ₀)) / (1 + β(x - μ₀)))` valued in
`EReal`, with `0 / 0 = 1` and `log 0 = -∞`. -/
noncomputable def coinBetLogRatio {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) : EReal :=
  erealLogRatio (coinBetEVar μ₀ α x) (coinBetEVar μ₀ β x)

/-- Definitional expansion of `coinBetLogRatio`. -/
lemma coinBetLogRatio_def {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) :
    coinBetLogRatio μ₀ α β x = erealLogRatio (coinBetEVar μ₀ α x) (coinBetEVar μ₀ β x) := rfl

/-- Borel measurability of `coinBetLogRatio μ₀ α β`. -/
@[fun_prop]
theorem measurable_coinBetLogRatio {a b : ℝ} (μ₀ α β : ℝ) :
    Measurable (coinBetLogRatio (a := a) (b := b) μ₀ α β) :=
  measurable_erealLogRatio (measurable_coinBetEVar μ₀ α) (measurable_coinBetEVar μ₀ β)

/-- When `α = β ∈ betInterval a b μ₀` (`μ₀ ∈ (a, b)`), `coinBetLogRatio μ₀ α α` vanishes
identically on `[a, b]`. -/
@[simp]
theorem coinBetLogRatio_self {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (x : Set.Icc a b) :
    coinBetLogRatio μ₀ α α x = 0 :=
  erealLogRatio_self (coinBetEVar_nonneg hμ₀ hα x)

/-- When `β ∈ (alphaMin b μ₀, alphaMax a μ₀)`, `coinBetLogRatio μ₀ α β` splits as
`coinBetLog μ₀ α - coinBetLog μ₀ β`. -/
theorem coinBetLogRatio_eq_sub {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀))
    (x : Set.Icc a b) :
    coinBetLogRatio μ₀ α β x = coinBetLog μ₀ α x - coinBetLog μ₀ β x :=
  erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα x) (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ x)

/-- Endpoint affine interpolation `G_{α, β}(x) = ((b - x)/(b - a)) F_{α, β}(a) +
((x - a)/(b - a)) F_{α, β}(b)` on `[a, b]`. -/
noncomputable def coinBetLinearInterp {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) : EReal :=
  (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) *
      coinBetLogRatio μ₀ α β ⟨a, left_mem_Icc.mpr (x.2.1.trans x.2.2)⟩ +
    ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) *
      coinBetLogRatio μ₀ α β ⟨b, right_mem_Icc.mpr (x.2.1.trans x.2.2)⟩

/-- Definitional expansion of `coinBetLinearInterp`. -/
lemma coinBetLinearInterp_def {a b : ℝ} (μ₀ α β : ℝ) (x : Set.Icc a b) :
    coinBetLinearInterp μ₀ α β x =
      (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) *
        coinBetLogRatio μ₀ α β ⟨a, left_mem_Icc.mpr (x.2.1.trans x.2.2)⟩ +
      ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) *
        coinBetLogRatio μ₀ α β ⟨b, right_mem_Icc.mpr (x.2.1.trans x.2.2)⟩ := rfl

/-- When `α = β ∈ betInterval a b μ₀` (`μ₀ ∈ (a, b)`), `coinBetLinearInterp μ₀ α α` vanishes
identically. -/
@[simp]
theorem coinBetLinearInterp_self {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (x : Set.Icc a b) :
    coinBetLinearInterp μ₀ α α x = 0 := by
  simp [coinBetLinearInterp_def, coinBetLogRatio_self hμ₀ hα]

/-- Evaluation of `coinBetLinearInterp` at the left endpoint `a`. -/
@[simp]
theorem coinBetLinearInterp_left {a b : ℝ} (hab : a < b) (μ₀ α β : ℝ) :
    coinBetLinearInterp μ₀ α β ⟨a, left_mem_Icc.mpr hab.le⟩ =
      coinBetLogRatio μ₀ α β ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [coinBetLinearInterp_def, div_self hne]

/-- Evaluation of `coinBetLinearInterp` at the right endpoint `b`. -/
@[simp]
theorem coinBetLinearInterp_right {a b : ℝ} (hab : a < b) (μ₀ α β : ℝ) :
    coinBetLinearInterp μ₀ α β ⟨b, right_mem_Icc.mpr hab.le⟩ =
      coinBetLogRatio μ₀ α β ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [coinBetLinearInterp_def, div_self hne]

/-- Strict positivity of `coinBetEVar μ₀ α` at the left endpoint `a` whenever
`α < alphaMax a μ₀`. -/
theorem coinBetEVar_left_pos {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α < alphaMax a μ₀) :
    0 < coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  rw [coinBetEVar_left]
  have hmul : α * (μ₀ - a) < alphaMax a μ₀ * (μ₀ - a) :=
    mul_lt_mul_of_pos_right hα (sub_pos.mpr hμ₀.1)
  rw [alphaMax_def, inv_mul_cancel₀ (sub_pos.mpr hμ₀.1).ne'] at hmul
  linarith

/-- Strict positivity of `coinBetEVar μ₀ α` at the right endpoint `b` whenever
`alphaMin b μ₀ < α`. -/
theorem coinBetEVar_right_pos {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : alphaMin b μ₀ < α) :
    0 < coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  rw [coinBetEVar_right]
  have hmul : alphaMin b μ₀ * (b - μ₀) < α * (b - μ₀) :=
    mul_lt_mul_of_pos_right hα (sub_pos.mpr hμ₀.2)
  rw [alphaMin_def, show b - μ₀ = -(μ₀ - b) by ring, mul_neg,
    inv_mul_cancel₀ (sub_neg.mpr hμ₀.2).ne] at hmul
  linarith

/-- Monotonicity of `α ↦ coinBetLogRatio μ₀ α β x` on `betInterval a b μ₀` for `x ≥ μ₀`. -/
theorem coinBetLogRatio_mono_alpha_of_ge {a b μ₀ β α₁ α₂ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα₁ : α₁ ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀) (hα : α₁ ≤ α₂)
    {x : Set.Icc a b} (hx : μ₀ ≤ (x : ℝ)) :
    coinBetLogRatio μ₀ α₁ β x ≤ coinBetLogRatio μ₀ α₂ β x :=
  erealLogRatio_mono_left (coinBetEVar_nonneg hμ₀ hα₁ x)
    (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonneg.mpr hx])
    (coinBetEVar_nonneg hμ₀ hβ x)

/-- Antitonicity of `α ↦ coinBetLogRatio μ₀ α β x` on `betInterval a b μ₀` for `x ≤ μ₀`. -/
theorem coinBetLogRatio_anti_alpha_of_le {a b μ₀ β α₁ α₂ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα₂ : α₂ ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀) (hα : α₁ ≤ α₂)
    {x : Set.Icc a b} (hx : (x : ℝ) ≤ μ₀) :
    coinBetLogRatio μ₀ α₂ β x ≤ coinBetLogRatio μ₀ α₁ β x :=
  erealLogRatio_mono_left (coinBetEVar_nonneg hμ₀ hα₂ x)
    (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonpos.mpr hx])
    (coinBetEVar_nonneg hμ₀ hβ x)

/-- Antitonicity of `β ↦ coinBetLogRatio μ₀ α β x` on `betInterval a b μ₀` for `x ≥ μ₀`. -/
theorem coinBetLogRatio_anti_beta_of_ge {a b μ₀ α β₁ β₂ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ₁ : β₁ ∈ betInterval a b μ₀) (hβ : β₁ ≤ β₂)
    {x : Set.Icc a b} (hx : μ₀ ≤ (x : ℝ)) :
    coinBetLogRatio μ₀ α β₂ x ≤ coinBetLogRatio μ₀ α β₁ x :=
  erealLogRatio_anti_right (coinBetEVar_nonneg hμ₀ hα x) (coinBetEVar_nonneg hμ₀ hβ₁ x)
    (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonneg.mpr hx])

/-- Monotonicity of `β ↦ coinBetLogRatio μ₀ α β x` on `betInterval a b μ₀` for `x ≤ μ₀`. -/
theorem coinBetLogRatio_mono_beta_of_le {a b μ₀ α β₁ β₂ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ₂ : β₂ ∈ betInterval a b μ₀) (hβ : β₁ ≤ β₂)
    {x : Set.Icc a b} (hx : (x : ℝ) ≤ μ₀) :
    coinBetLogRatio μ₀ α β₁ x ≤ coinBetLogRatio μ₀ α β₂ x :=
  erealLogRatio_anti_right (coinBetEVar_nonneg hμ₀ hα x) (coinBetEVar_nonneg hμ₀ hβ₂ x)
    (by rw [coinBetEVar_def, coinBetEVar_def]; nlinarith [sub_nonpos.mpr hx])

/-- For `β ≤ α` in `betInterval a b μ₀`, `x ↦ coinBetLogRatio μ₀ α β x` is monotone on `[a, b]`. -/
theorem coinBetLogRatio_monotone_x {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀) (hβα : β ≤ α) :
    Monotone (coinBetLogRatio (a := a) (b := b) μ₀ α β) := by
  intro x₁ x₂ hx
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hβα.eq_or_lt with rfl | hlt_ab
  · simp [coinBetLogRatio_self hμ₀ hα]
  have hx₁_lt_b : (x₁ : ℝ) < b := lt_of_lt_of_le hlt x₂.2.2
  have ha_lt_x₂ : a < (x₂ : ℝ) := lt_of_le_of_lt x₁.2.1 hlt
  have hβ_lt_max : β < alphaMax a μ₀ := lt_of_lt_of_le hlt_ab (mem_betInterval_iff.mp hα).2
  have hmin_lt_α : alphaMin b μ₀ < α := lt_of_le_of_lt (mem_betInterval_iff.mp hβ).1 hlt_ab
  have hden₁ : 0 < coinBetEVar μ₀ β x₁ := by
    rcases x₁.2.1.eq_or_lt with hxa | hax
    · rw [show x₁ = ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ from Subtype.ext hxa.symm]
      exact coinBetEVar_left_pos hμ₀ hβ_lt_max
    · exact coinBetEVar_pos_of_Ioo_x hμ₀ hβ ⟨hax, hx₁_lt_b⟩
  have hnum₂ : 0 < coinBetEVar μ₀ α x₂ := by
    rcases x₂.2.2.eq_or_lt with hxb | hbx
    · rw [show x₂ = ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ from Subtype.ext hxb]
      exact coinBetEVar_right_pos hμ₀ hmin_lt_α
    · exact coinBetEVar_pos_of_Ioo_x hμ₀ hα ⟨ha_lt_x₂, hbx⟩
  rcases (coinBetEVar_nonneg hμ₀ hα x₁).eq_or_lt with hnum₁ | hnum₁
  · rw [coinBetLogRatio_def, ← hnum₁, erealLogRatio_of_zero_pos hden₁]; exact bot_le
  rcases (coinBetEVar_nonneg hμ₀ hβ x₂).eq_or_lt with hden₂ | hden₂
  · rw [coinBetLogRatio_def, coinBetLogRatio_def, ← hden₂, erealLogRatio_of_pos_zero hnum₂]
    exact le_top
  rw [coinBetLogRatio_def, coinBetLogRatio_def, erealLogRatio_of_pos hnum₁ hden₁,
    erealLogRatio_of_pos hnum₂ hden₂, EReal.coe_le_coe_iff]
  refine Real.log_le_log (div_pos hnum₁ hden₁) ?_
  rw [div_le_div_iff₀ hden₁ hden₂]
  simp only [coinBetEVar_def]
  nlinarith [Subtype.coe_lt_coe.mpr hlt]

/-- For `α ≤ β` in `betInterval a b μ₀`, `x ↦ coinBetLogRatio μ₀ α β x` is antitone on `[a, b]`. -/
theorem coinBetLogRatio_antitone_x {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀) (hαβ : α ≤ β) :
    Antitone (coinBetLogRatio (a := a) (b := b) μ₀ α β) := by
  intro x₁ x₂ hx
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hαβ.eq_or_lt with rfl | hlt_ab
  · simp [coinBetLogRatio_self hμ₀ hα]
  have hx₁_lt_b : (x₁ : ℝ) < b := lt_of_lt_of_le hlt x₂.2.2
  have ha_lt_x₂ : a < (x₂ : ℝ) := lt_of_le_of_lt x₁.2.1 hlt
  have hα_lt_max : α < alphaMax a μ₀ := lt_of_lt_of_le hlt_ab (mem_betInterval_iff.mp hβ).2
  have hmin_lt_β : alphaMin b μ₀ < β := lt_of_le_of_lt (mem_betInterval_iff.mp hα).1 hlt_ab
  have hnum₁ : 0 < coinBetEVar μ₀ α x₁ := by
    rcases x₁.2.1.eq_or_lt with hxa | hax
    · rw [show x₁ = ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ from Subtype.ext hxa.symm]
      exact coinBetEVar_left_pos hμ₀ hα_lt_max
    · exact coinBetEVar_pos_of_Ioo_x hμ₀ hα ⟨hax, hx₁_lt_b⟩
  have hden₂ : 0 < coinBetEVar μ₀ β x₂ := by
    rcases x₂.2.2.eq_or_lt with hxb | hbx
    · rw [show x₂ = ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ from Subtype.ext hxb]
      exact coinBetEVar_right_pos hμ₀ hmin_lt_β
    · exact coinBetEVar_pos_of_Ioo_x hμ₀ hβ ⟨ha_lt_x₂, hbx⟩
  rcases (coinBetEVar_nonneg hμ₀ hβ x₁).eq_or_lt with hden₁ | hden₁
  · rw [coinBetLogRatio_def, coinBetLogRatio_def, ← hden₁, erealLogRatio_of_pos_zero hnum₁]
    exact le_top
  rcases (coinBetEVar_nonneg hμ₀ hα x₂).eq_or_lt with hnum₂ | hnum₂
  · rw [coinBetLogRatio_def, ← hnum₂, erealLogRatio_of_zero_pos hden₂]; exact bot_le
  rw [coinBetLogRatio_def, coinBetLogRatio_def, erealLogRatio_of_pos hnum₂ hden₂,
    erealLogRatio_of_pos hnum₁ hden₁, EReal.coe_le_coe_iff]
  refine Real.log_le_log (div_pos hnum₂ hden₂) ?_
  rw [div_le_div_iff₀ hden₂ hden₁]
  simp only [coinBetEVar_def]
  nlinarith [Subtype.coe_lt_coe.mpr hlt]

end CoinBetLogFunctions

/-! ### Concavity, convexity, and extended convex envelopes -/

section EnvelopesOfLogRatios

/-- The extended convex envelope of `coinBetLog μ₀ α` is the endpoint linear interpolation
between `coinBetLog μ₀ α a` and `coinBetLog μ₀ α b`. -/
theorem erealCEnvelope_coinBetLog {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (x : Set.Icc a b) :
    erealCEnvelope (coinBetLog μ₀ α) x =
      (((b - (x : ℝ)) / (b - a) : ℝ) : EReal) *
          coinBetLog μ₀ α ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ +
        ((((x : ℝ) - a) / (b - a) : ℝ) : EReal) *
          coinBetLog μ₀ α ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hden : 0 < b - a := sub_pos.mpr hab
  refine erealCEnvelope_eq_linear_of_concave hab (fun y ↦ ?_) x
  let wa : ℝ := (b - (y : ℝ)) / (b - a)
  let wb : ℝ := ((y : ℝ) - a) / (b - a)
  have hwa : 0 ≤ wa := div_nonneg (sub_nonneg.mpr y.2.2) hden.le
  have hwb : 0 ≤ wb := div_nonneg (sub_nonneg.mpr y.2.1) hden.le
  have hsum : wa + wb = 1 := by
    dsimp [wa, wb]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  let xa : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let xb : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  rcases hwa.eq_or_lt with hwa0 | hwa_pos
  · have hyb : y = xb := Subtype.ext (by
      dsimp [wa] at hwa0; linarith [(div_eq_zero_iff.mp hwa0.symm).resolve_right hden.ne'])
    subst hyb
    simp only [xb, sub_self, zero_div, EReal.coe_zero, zero_mul, zero_add,
      div_self hden.ne', EReal.coe_one, one_mul, le_rfl]
  rcases hwb.eq_or_lt with hwb0 | hwb_pos
  · have hya : y = xa := Subtype.ext (by
      dsimp [wb] at hwb0; linarith [(div_eq_zero_iff.mp hwb0.symm).resolve_right hden.ne'])
    subst hya
    simp only [xa, sub_self, zero_div, EReal.coe_zero, zero_mul, add_zero,
      div_self hden.ne', EReal.coe_one, one_mul, le_rfl]
  rcases (coinBetEVar_nonneg hμ₀ hα xa).eq_or_lt with ha0 | hapos
  · rw [coinBetLog_def, ← ha0, erealLog_zero, EReal.coe_mul_bot_of_pos hwa_pos, EReal.bot_add]
    exact bot_le
  rcases (coinBetEVar_nonneg hμ₀ hα xb).eq_or_lt with hb0 | hbpos
  · rw [coinBetLog_def, coinBetLog_def, ← hb0, erealLog_zero, EReal.coe_mul_bot_of_pos hwb_pos,
      EReal.add_bot]
    exact bot_le
  have hy_eq : coinBetEVar μ₀ α y = wa * coinBetEVar μ₀ α xa + wb * coinBetEVar μ₀ α xb := by
    simp only [coinBetEVar_def, xa, xb, wa, wb]
    field_simp [hden.ne']; ring
  have hypos : 0 < coinBetEVar μ₀ α y := by rw [hy_eq]; positivity
  rw [coinBetLog_def, coinBetLog_def, coinBetLog_def, erealLog_of_pos hapos, erealLog_of_pos hbpos,
    erealLog_of_pos hypos, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change wa * Real.log (coinBetEVar μ₀ α xa) + wb * Real.log (coinBetEVar μ₀ α xb) ≤
    Real.log (coinBetEVar μ₀ α y)
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hapos hypos)) hwa
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hbpos hypos)) hwb
  rw [Real.log_div hapos.ne' hypos.ne'] at h1
  rw [Real.log_div hbpos.ne' hypos.ne'] at h2
  have hlin : wa * (coinBetEVar μ₀ α xa / coinBetEVar μ₀ α y - 1) +
      wb * (coinBetEVar μ₀ α xb / coinBetEVar μ₀ α y - 1) = 0 := by
    have hnum : wa * coinBetEVar μ₀ α xa + wb * coinBetEVar μ₀ α xb = coinBetEVar μ₀ α y :=
      hy_eq.symm
    calc
      wa * (coinBetEVar μ₀ α xa / coinBetEVar μ₀ α y - 1) +
          wb * (coinBetEVar μ₀ α xb / coinBetEVar μ₀ α y - 1)
        = (wa * coinBetEVar μ₀ α xa + wb * coinBetEVar μ₀ α xb) / coinBetEVar μ₀ α y -
            (wa + wb) := by ring
      _ = coinBetEVar μ₀ α y / coinBetEVar μ₀ α y - 1 := by rw [hnum, hsum]
      _ = 0 := by rw [div_self hypos.ne', sub_self]
  linarith [show (wa + wb) * Real.log (coinBetEVar μ₀ α y) = Real.log (coinBetEVar μ₀ α y) by
    rw [hsum, one_mul]]

/-- Second-derivative identity for `x ↦ Real.log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` on
`(a, b)`. -/
private lemma hasDerivAt_logRatio_second {μ₀ α β x : ℝ} (hu : 0 < 1 + α * (x - μ₀))
    (hv : 0 < 1 + β * (x - μ₀)) :
    HasDerivAt
      (fun z ↦ α / (1 + α * (z - μ₀)) - β / (1 + β * (z - μ₀)))
      (((β - α) * (α * (1 + β * (x - μ₀)) + β * (1 + α * (x - μ₀)))) /
        ((1 + α * (x - μ₀)) ^ 2 * (1 + β * (x - μ₀)) ^ 2)) x := by
  have hd_sub : HasDerivAt (fun z ↦ z - μ₀) 1 x := (hasDerivAt_id x).sub_const μ₀
  have hd_u : HasDerivAt (fun z ↦ 1 + α * (z - μ₀)) α x := by
    simpa using (hd_sub.const_mul α).const_add 1
  have hd_v : HasDerivAt (fun z ↦ 1 + β * (z - μ₀)) β x := by
    simpa using (hd_sub.const_mul β).const_add 1
  have hd_inv_u : HasDerivAt (fun z ↦ α / (1 + α * (z - μ₀)))
      (-(α ^ 2) / (1 + α * (x - μ₀)) ^ 2) x := by
    have h1 : HasDerivAt (fun y ↦ α * (1 + α * (y - μ₀))⁻¹) (α * (-α / (1 + α * (x - μ₀)) ^ 2)) x :=
      (hd_u.inv hu.ne').const_mul α
    have hfn : (fun y ↦ α * (1 + α * (y - μ₀))⁻¹) = fun z ↦ α / (1 + α * (z - μ₀)) := by
      ext z; rw [div_eq_mul_inv]
    rw [hfn] at h1
    convert h1 using 1; field_simp [hu.ne']
  have hd_inv_v : HasDerivAt (fun z ↦ β / (1 + β * (z - μ₀)))
      (-(β ^ 2) / (1 + β * (x - μ₀)) ^ 2) x := by
    have h1 : HasDerivAt (fun y ↦ β * (1 + β * (y - μ₀))⁻¹) (β * (-β / (1 + β * (x - μ₀)) ^ 2)) x :=
      (hd_v.inv hv.ne').const_mul β
    have hfn : (fun y ↦ β * (1 + β * (y - μ₀))⁻¹) = fun z ↦ β / (1 + β * (z - μ₀)) := by
      ext z; rw [div_eq_mul_inv]
    rw [hfn] at h1
    convert h1 using 1; field_simp [hv.ne']
  convert hd_inv_u.sub hd_inv_v using 1
  field_simp [hu.ne', hv.ne']; ring

/-- First-derivative identity for `x ↦ Real.log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` on
`(a, b)`. -/
private lemma hasDerivAt_logRatio_first {μ₀ α β x : ℝ} (hu : 0 < 1 + α * (x - μ₀))
    (hv : 0 < 1 + β * (x - μ₀)) :
    HasDerivAt
      (fun z ↦ Real.log ((1 + α * (z - μ₀)) / (1 + β * (z - μ₀))))
      (α / (1 + α * (x - μ₀)) - β / (1 + β * (x - μ₀))) x := by
  have hd_sub : HasDerivAt (fun z ↦ z - μ₀) 1 x := (hasDerivAt_id x).sub_const μ₀
  have hd_u : HasDerivAt (fun z ↦ 1 + α * (z - μ₀)) α x := by
    simpa using (hd_sub.const_mul α).const_add 1
  have hd_v : HasDerivAt (fun z ↦ 1 + β * (z - μ₀)) β x := by
    simpa using (hd_sub.const_mul β).const_add 1
  have hd_div := hd_u.div hd_v hv.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hu hv).ne').comp x hd_div
  have hfn : (Real.log ∘ ((fun z ↦ 1 + α * (z - μ₀)) / fun z ↦ 1 + β * (z - μ₀))) =
      fun z ↦ Real.log ((1 + α * (z - μ₀)) / (1 + β * (z - μ₀))) := rfl
  rw [hfn] at hlog
  convert hlog using 1
  set u := 1 + α * (x - μ₀)
  set v := 1 + β * (x - μ₀)
  have hu' : u ≠ 0 := hu.ne'
  have hv' : v ≠ 0 := hv.ne'
  rw [inv_div]
  field_simp

private lemma continuousAt_logRatio {μ₀ α β y : ℝ} (hu : 0 < 1 + α * (y - μ₀))
    (hv : 0 < 1 + β * (y - μ₀)) :
    ContinuousAt (fun z ↦ Real.log ((1 + α * (z - μ₀)) / (1 + β * (z - μ₀)))) y := by
  have hcu : ContinuousAt (fun z ↦ 1 + α * (z - μ₀)) y :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  have hcv : ContinuousAt (fun z ↦ 1 + β * (z - μ₀)) y :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  exact (hcu.div hcv hv.ne').log (div_pos hu hv).ne'

/-- Concavity of `x ↦ Real.log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` on `(a, b)` whenever
`0 ≤ β ≤ α` or `α ≤ β ≤ 0`. -/
private lemma concaveOn_Ioo_logRatio {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀)
    (hreg : (0 ≤ β ∧ β ≤ α) ∨ (α ≤ β ∧ β ≤ 0)) :
    ConcaveOn ℝ (Set.Ioo a b)
      (fun x ↦ Real.log ((1 + α * (x - μ₀)) / (1 + β * (x - μ₀)))) := by
  let f : ℝ → ℝ := fun x ↦ Real.log ((1 + α * (x - μ₀)) / (1 + β * (x - μ₀)))
  let f' : ℝ → ℝ := fun x ↦ α / (1 + α * (x - μ₀)) - β / (1 + β * (x - μ₀))
  let f'' : ℝ → ℝ := fun x ↦
    ((β - α) * (α * (1 + β * (x - μ₀)) + β * (1 + α * (x - μ₀)))) /
      ((1 + α * (x - μ₀)) ^ 2 * (1 + β * (x - μ₀)) ^ 2)
  have hu : ∀ x ∈ Set.Ioo a b, 0 < 1 + α * (x - μ₀) := fun x hx ↦
    coinBetEVar_pos_of_Ioo_x hμ₀ hα (x := ⟨x, Set.Ioo_subset_Icc_self hx⟩) hx
  have hv : ∀ x ∈ Set.Ioo a b, 0 < 1 + β * (x - μ₀) := fun x hx ↦
    coinBetEVar_pos_of_Ioo_x hμ₀ hβ (x := ⟨x, Set.Ioo_subset_Icc_self hx⟩) hx
  refine concaveOn_of_deriv2_nonpos (convex_Ioo a b)
    (fun x hx ↦ (hasDerivAt_logRatio_first (hu x hx) (hv x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_logRatio_first (hu x (interior_subset hx))
      (hv x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · have hx' : x ∈ Set.Ioo a b := interior_subset hx
    have hev : deriv f =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx')
      fun z hz ↦ (hasDerivAt_logRatio_first (hu z hz) (hv z hz)).deriv
    exact ((hasDerivAt_logRatio_second (hu x hx')
      (hv x hx')).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  · have hx' : x ∈ Set.Ioo a b := interior_subset hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [show deriv (deriv f) x = f'' x by
      have hev : deriv f =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx')
        fun z hz ↦ (hasDerivAt_logRatio_first (hu z hz) (hv z hz)).deriv
      rw [hev.deriv_eq, (hasDerivAt_logRatio_second (hu x hx') (hv x hx')).deriv]]
    dsimp only [f'']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rcases hreg with ⟨hβ0, hβα⟩ | ⟨hαβ, hβ0⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβα)
        (add_nonneg (mul_nonneg (hβ0.trans hβα) (hv x hx').le) (mul_nonneg hβ0 (hu x hx').le))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hαβ)
        (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hαβ.trans hβ0) (hv x hx').le)
          (mul_nonpos_of_nonpos_of_nonneg hβ0 (hu x hx').le))

/-- Convexity of `x ↦ Real.log ((1 + α (x - μ₀)) / (1 + β (x - μ₀)))` on `(a, b)` whenever
`0 ≤ α ≤ β` or `β ≤ α ≤ 0`. -/
private lemma convexOn_Ioo_logRatio {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀)
    (hreg : (0 ≤ α ∧ α ≤ β) ∨ (β ≤ α ∧ α ≤ 0)) :
    ConvexOn ℝ (Set.Ioo a b)
      (fun x ↦ Real.log ((1 + α * (x - μ₀)) / (1 + β * (x - μ₀)))) := by
  let f : ℝ → ℝ := fun x ↦ Real.log ((1 + α * (x - μ₀)) / (1 + β * (x - μ₀)))
  let f' : ℝ → ℝ := fun x ↦ α / (1 + α * (x - μ₀)) - β / (1 + β * (x - μ₀))
  let f'' : ℝ → ℝ := fun x ↦
    ((β - α) * (α * (1 + β * (x - μ₀)) + β * (1 + α * (x - μ₀)))) /
      ((1 + α * (x - μ₀)) ^ 2 * (1 + β * (x - μ₀)) ^ 2)
  have hu : ∀ x ∈ Set.Ioo a b, 0 < 1 + α * (x - μ₀) := fun x hx ↦
    coinBetEVar_pos_of_Ioo_x hμ₀ hα (x := ⟨x, Set.Ioo_subset_Icc_self hx⟩) hx
  have hv : ∀ x ∈ Set.Ioo a b, 0 < 1 + β * (x - μ₀) := fun x hx ↦
    coinBetEVar_pos_of_Ioo_x hμ₀ hβ (x := ⟨x, Set.Ioo_subset_Icc_self hx⟩) hx
  refine convexOn_of_deriv2_nonneg (convex_Ioo a b)
    (fun x hx ↦ (hasDerivAt_logRatio_first (hu x hx) (hv x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_logRatio_first (hu x (interior_subset hx))
      (hv x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · have hx' : x ∈ Set.Ioo a b := interior_subset hx
    have hev : deriv f =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx')
      fun z hz ↦ (hasDerivAt_logRatio_first (hu z hz) (hv z hz)).deriv
    exact ((hasDerivAt_logRatio_second (hu x hx')
      (hv x hx')).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  · have hx' : x ∈ Set.Ioo a b := interior_subset hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [show deriv (deriv f) x = f'' x by
      have hev : deriv f =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx')
        fun z hz ↦ (hasDerivAt_logRatio_first (hu z hz) (hv z hz)).deriv
      rw [hev.deriv_eq, (hasDerivAt_logRatio_second (hu x hx') (hv x hx')).deriv]]
    dsimp only [f'']
    refine div_nonneg ?_ (by positivity)
    rcases hreg with ⟨hα0, hαβ⟩ | ⟨hβα, hα0⟩
    · exact mul_nonneg (sub_nonneg.mpr hαβ)
        (add_nonneg (mul_nonneg hα0 (hv x hx').le) (mul_nonneg (hα0.trans hαβ) (hu x hx').le))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hβα)
        (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hα0 (hv x hx').le)
          (mul_nonpos_of_nonpos_of_nonneg (hβα.trans hα0) (hu x hx').le))

/-- In the concave parameter regimes `0 ≤ β ≤ α` and `α ≤ β ≤ 0`, the extended convex envelope of
`coinBetLogRatio μ₀ α β` equals the endpoint affine interpolation `coinBetLinearInterp μ₀ α β`. -/
theorem erealCEnvelope_coinBetLogRatio_of_concave {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀)
    (hreg : (0 ≤ β ∧ β ≤ α) ∨ (α ≤ β ∧ β ≤ 0)) (x : Set.Icc a b) :
    erealCEnvelope (coinBetLogRatio μ₀ α β) x = coinBetLinearInterp μ₀ α β x := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hden : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_ne α β with rfl | hne
  · have hcongr : coinBetLogRatio μ₀ α α = fun _ : Set.Icc a b ↦ (0 : EReal) :=
      funext fun z ↦ coinBetLogRatio_self hμ₀ hα z
    rw [hcongr, coinBetLinearInterp_self hμ₀ hα]
    exact erealCEnvelope_eq_self_of_supporting (g := fun _ : Set.Icc a b ↦ (0 : EReal))
      (fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩) x
  rw [coinBetLinearInterp_def]
  refine erealCEnvelope_eq_linear_of_concave hab (fun y ↦ ?_) x
  let xa : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let xb : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  let wa : ℝ := (b - (y : ℝ)) / (b - a)
  let wb : ℝ := ((y : ℝ) - a) / (b - a)
  have hwa : 0 ≤ wa := div_nonneg (sub_nonneg.mpr y.2.2) hden.le
  have hwb : 0 ≤ wb := div_nonneg (sub_nonneg.mpr y.2.1) hden.le
  have hsum : wa + wb = 1 := by
    dsimp [wa, wb]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  rcases y.2.1.eq_or_lt with hya | hay
  · have hy_eq : y = xa := Subtype.ext hya.symm
    subst hy_eq; simp [xa, hden.ne']
  rcases y.2.2.eq_or_lt with hyb | hyb
  · have hy_eq : y = xb := Subtype.ext hyb
    subst hy_eq; simp [xb, hden.ne']
  have hy_oo : (y : ℝ) ∈ Set.Ioo a b := ⟨hay, hyb⟩
  have hwa_pos : 0 < wa := div_pos (sub_pos.mpr hyb) hden
  have hwb_pos : 0 < wb := div_pos (sub_pos.mpr hay) hden
  have hden_a : 0 < coinBetEVar μ₀ β xa := by
    rcases hreg with ⟨hβ0, hβα⟩ | ⟨hαβ, hβ0⟩
    · exact coinBetEVar_left_pos hμ₀
        ((lt_of_le_of_ne hβα hne.symm).trans_le (mem_betInterval_iff.mp hα).2)
    · rw [coinBetEVar_left]; nlinarith [hμ₀.1, hβ0]
  have hden_b : 0 < coinBetEVar μ₀ β xb := by
    rcases hreg with ⟨hβ0, hβα⟩ | ⟨hαβ, hβ0⟩
    · rw [coinBetEVar_right]; nlinarith [hμ₀.2, hβ0]
    · exact coinBetEVar_right_pos hμ₀
        ((mem_betInterval_iff.mp hα).1.trans_lt (lt_of_le_of_ne hαβ hne))
  rcases (coinBetEVar_nonneg hμ₀ hα xa).eq_or_lt with ha0 | hnum_a
  · rw [coinBetLogRatio_def, ← ha0, erealLogRatio_of_zero_pos hden_a,
      EReal.coe_mul_bot_of_pos hwa_pos, EReal.bot_add]
    exact bot_le
  rcases (coinBetEVar_nonneg hμ₀ hα xb).eq_or_lt with hb0 | hnum_b
  · rw [coinBetLogRatio_def, coinBetLogRatio_def, ← hb0, erealLogRatio_of_zero_pos hden_b,
      EReal.coe_mul_bot_of_pos hwb_pos, EReal.add_bot]
    exact bot_le
  have hconc := concaveOn_Ioo_logRatio hμ₀ hα hβ hreg
  let G : ℝ → ℝ := fun z ↦ Real.log ((1 + α * (z - μ₀)) / (1 + β * (z - μ₀)))
  have hlim : Tendsto (fun t : ℝ ↦ wa * G ((1 - t) * (y : ℝ) + t * a) +
      wb * G ((1 - t) * (y : ℝ) + t * b)) (𝓝[<] 1)
      (𝓝 (wa * G a + wb * G b)) := by
    have ha_tend : Tendsto (fun t : ℝ ↦ (1 - t) * (y : ℝ) + t * a) (𝓝[<] 1) (𝓝 a) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * (y : ℝ) + t * a) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
    have hb_tend : Tendsto (fun t : ℝ ↦ (1 - t) * (y : ℝ) + t * b) (𝓝[<] 1) (𝓝 b) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * (y : ℝ) + t * b) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
    exact ((continuousAt_logRatio hnum_a hden_a).tendsto.comp ha_tend |>.const_mul wa).add
      ((continuousAt_logRatio hnum_b hden_b).tendsto.comp hb_tend |>.const_mul wb)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
      wa * G ((1 - t) * (y : ℝ) + t * a) + wb * G ((1 - t) * (y : ℝ) + t * b) ≤ G (y : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hat : (1 - t) * (y : ℝ) + t * a ∈ Set.Ioo a b :=
      ⟨by nlinarith [ht.1, ht.2, hay], by nlinarith [ht.1, ht.2, hyb, hab]⟩
    have hbt : (1 - t) * (y : ℝ) + t * b ∈ Set.Ioo a b :=
      ⟨by nlinarith [ht.1, ht.2, hay, hab], by nlinarith [ht.1, ht.2, hyb]⟩
    have hy_comb : wa • ((1 - t) * (y : ℝ) + t * a) + wb • ((1 - t) * (y : ℝ) + t * b) =
        (y : ℝ) := by
      simp only [smul_eq_mul, wa, wb]; field_simp [hden.ne']; ring
    have hle := hconc.2 hat hbt hwa hwb hsum
    rw [hy_comb] at hle
    exact hle
  rw [coinBetLogRatio_def, coinBetLogRatio_def, coinBetLogRatio_def,
    erealLogRatio_of_pos hnum_a hden_a, erealLogRatio_of_pos hnum_b hden_b,
    erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hy_oo)
      (coinBetEVar_pos_of_Ioo_x hμ₀ hβ hy_oo),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change wa * G a + wb * G b ≤ G (y : ℝ)
  exact le_of_tendsto hlim hev

/-- In the convex parameter regimes `0 ≤ α ≤ β` and `β ≤ α ≤ 0`, the extended convex envelope of
`coinBetLogRatio μ₀ α β` equals `coinBetLogRatio μ₀ α β` itself. -/
theorem erealCEnvelope_coinBetLogRatio_of_convex {a b μ₀ α β : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (hβ : β ∈ betInterval a b μ₀)
    (hreg : (0 ≤ α ∧ α ≤ β) ∨ (β ≤ α ∧ α ≤ 0)) (x : Set.Icc a b) :
    erealCEnvelope (coinBetLogRatio μ₀ α β) x = coinBetLogRatio μ₀ α β x := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  rcases eq_or_ne α β with rfl | hne
  · have hcongr : coinBetLogRatio μ₀ α α = fun _ : Set.Icc a b ↦ (0 : EReal) :=
      funext fun z ↦ coinBetLogRatio_self hμ₀ hα z
    rw [hcongr]
    exact erealCEnvelope_eq_self_of_supporting (g := fun _ : Set.Icc a b ↦ (0 : EReal))
      (fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩) x
  let G : ℝ → ℝ := fun z ↦ Real.log ((1 + α * (z - μ₀)) / (1 + β * (z - μ₀)))
  refine erealCEnvelope_eq_self_of_convexOn_Ioo (G := G)
    (convexOn_Ioo_logRatio hμ₀ hα hβ hreg)
    (fun z hz ↦ by
      rw [coinBetLogRatio_def, erealLogRatio_of_pos (coinBetEVar_pos_of_Ioo_x hμ₀ hα hz)
        (coinBetEVar_pos_of_Ioo_x hμ₀ hβ hz)]
      rfl)
    (fun y hy x₀ hx₀ m hm ↦ ?_) x
  have hlim_endpoint : ∀ {c : ℝ} (hc_mem : c ∈ Set.Icc a b)
      (hnum_c : 0 < coinBetEVar μ₀ α ⟨c, hc_mem⟩) (hden_c : 0 < coinBetEVar μ₀ β ⟨c, hc_mem⟩),
      G x₀ + m * (c - x₀) ≤ G c := by
    intro c hc_mem hnum_c hden_c
    have hlim : Tendsto (fun t : ℝ ↦ G ((1 - t) * x₀ + t * c)) (𝓝[<] 1) (𝓝 (G c)) := by
      have hc_tend : Tendsto (fun t : ℝ ↦ (1 - t) * x₀ + t * c) (𝓝[<] 1) (𝓝 c) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) * x₀ + t * c) := by fun_prop
        convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
      exact (continuousAt_logRatio hnum_c hden_c).tendsto.comp hc_tend
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
        G x₀ + m * (((1 - t) * x₀ + t * c) - x₀) ≤ G ((1 - t) * x₀ + t * c) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hzt : (1 - t) * x₀ + t * c ∈ Set.Ioo a b :=
        ⟨by nlinarith [ht.1, ht.2, hx₀.1, hc_mem.1],
         by nlinarith [ht.1, ht.2, hx₀.2, hc_mem.2]⟩
      exact hm _ hzt
    have hlim_lhs : Tendsto (fun t : ℝ ↦ G x₀ + m * (((1 - t) * x₀ + t * c) - x₀))
        (𝓝[<] 1) (𝓝 (G x₀ + m * (c - x₀))) := by
      have hcont : Continuous (fun t : ℝ ↦ G x₀ + m * (((1 - t) * x₀ + t * c) - x₀)) := by
        fun_prop
      convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
    exact le_of_tendsto_of_tendsto hlim_lhs hlim hev
  rw [← EReal.coe_mul, ← EReal.coe_add]
  rcases hy with hya | hyb
  · have hy_eq : y = ⟨a, left_mem_Icc.mpr hab.le⟩ := Subtype.ext hya
    subst hy_eq
    rcases hreg with ⟨hα0, hαβ⟩ | ⟨hβα, hα0⟩
    · have hnum_a : 0 < coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩ :=
        coinBetEVar_left_pos hμ₀ ((lt_of_le_of_ne hαβ hne).trans_le (mem_betInterval_iff.mp hβ).2)
      rcases (mem_betInterval_iff.mp hβ).2.eq_or_lt with hβ_max | hβ_lt
      · rw [coinBetLogRatio_def, hβ_max, coinBetEVar_alphaMax_left hμ₀,
          erealLogRatio_of_pos_zero hnum_a]
        exact le_top
      · have hden_a : 0 < coinBetEVar μ₀ β ⟨a, left_mem_Icc.mpr hab.le⟩ :=
          coinBetEVar_left_pos hμ₀ hβ_lt
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_a hden_a, EReal.coe_le_coe_iff]
        exact hlim_endpoint (left_mem_Icc.mpr hab.le) hnum_a hden_a
    · have hβ0 : β ≤ 0 := hβα.trans hα0
      have hnum_a : 0 < coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩ := by
        rw [coinBetEVar_left]; nlinarith [hμ₀.1]
      have hden_a : 0 < coinBetEVar μ₀ β ⟨a, left_mem_Icc.mpr hab.le⟩ := by
        rw [coinBetEVar_left]; nlinarith [hμ₀.1]
      rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_a hden_a, EReal.coe_le_coe_iff]
      exact hlim_endpoint (left_mem_Icc.mpr hab.le) hnum_a hden_a
  · have hy_eq : y = ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext hyb
    subst hy_eq
    rcases hreg with ⟨hα0, hαβ⟩ | ⟨hβα, hα0⟩
    · have hβ0 : 0 ≤ β := hα0.trans hαβ
      have hnum_b : 0 < coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩ := by
        rw [coinBetEVar_right]; nlinarith [hμ₀.2]
      have hden_b : 0 < coinBetEVar μ₀ β ⟨b, right_mem_Icc.mpr hab.le⟩ := by
        rw [coinBetEVar_right]; nlinarith [hμ₀.2]
      rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_b hden_b, EReal.coe_le_coe_iff]
      exact hlim_endpoint (right_mem_Icc.mpr hab.le) hnum_b hden_b
    · have hnum_b : 0 < coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩ :=
        coinBetEVar_right_pos hμ₀
          ((mem_betInterval_iff.mp hβ).1.trans_lt (lt_of_le_of_ne hβα hne.symm))
      rcases (mem_betInterval_iff.mp hβ).1.eq_or_lt with hβ_min | hβ_gt
      · rw [coinBetLogRatio_def, ← hβ_min, coinBetEVar_alphaMin_right hμ₀,
          erealLogRatio_of_pos_zero hnum_b]
        exact le_top
      · have hden_b : 0 < coinBetEVar μ₀ β ⟨b, right_mem_Icc.mpr hab.le⟩ :=
          coinBetEVar_right_pos hμ₀ hβ_gt
        rw [coinBetLogRatio_def, erealLogRatio_of_pos hnum_b hden_b, EReal.coe_le_coe_iff]
        exact hlim_endpoint (right_mem_Icc.mpr hab.le) hnum_b hden_b

end EnvelopesOfLogRatios

end Papers.arxiv_2601_11347
