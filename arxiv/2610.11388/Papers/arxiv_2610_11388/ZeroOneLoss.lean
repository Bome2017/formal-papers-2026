module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Papers.arxiv_2610_11388.Defs

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Optimal Exponential and Coin-Betting E-Variables for the `0-1` Loss

This module formalizes Appendix E.2 of Reyero-Lobo, Meziu, Arias, and
Grünwald, *Sequential Conditional Independence Testing with Machine Learning Models*
(`arXiv:2610.11388v1`), under standard Lean axioms.

## Main declarations

- `zeroOneLoss`, `measurable_zeroOneLoss`: the `0-1` loss on `𝓨 × 𝓨` (`0` on the diagonal, `1`
  off the diagonal).
- `zeroOneLoss_etaStar`, `zeroOneLoss_lamStar`: the optimal exponential parameter `\eta_\star` and
  repaired optimal coin-betting fraction `\lambda_\star = (p_0 - p_1) / (p_0 (1 - p_0))`.
- `zeroOneLoss_expEPower_eq`, `zeroOneLoss_cbRBEPower_eq`: exact closed-form conditional e-powers.
- `isMaxOn_zeroOneLoss_expEPower`, `isMaxOn_zeroOneLoss_cbRBEPower`: global optimality of
  `zeroOneLoss_etaStar` over `ℝ` and `zeroOneLoss_lamStar` over `Ioo (-(1 / p₀)) (1 / (1 - p₀))`.
- `zeroOneLoss_opt_expEVal_eq_cbRBEVal`: exact pointwise coincidence of optimal exponential and
  coin-betting e-variables.
- `zeroOneLoss_unrepaired_formula_counterexample`: general and concrete `Bool` refutation of the
  sign-inverted formula `(p₁ - p₀) / (p₀ * (1 - p₀))` printed in the paper's theorem statement.

## Formalization Notes

In Appendix E.2 (`ml_e_values_AISTATS.tex`, Theorem ($\ell_{0\text{--}1}$ loss)), the theorem
statement prints `\lambda_\star = (p_1 - p_0) / (p_0 (1 - p_0))`, whereas the proof uses the
correct optimizer `\lambda_\star = (p_1 - p_0) / (p_0 (p_0 - 1)) = (p_0 - p_1) / (p_0 (1 - p_0))`.
We formalize the repaired optimizer `zeroOneLoss_lamStar` and prove the failure of the un-repaired
formula in `zeroOneLoss_unrepaired_formula_counterexample`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

section ZeroOneLoss

/-- **0-1 loss function**: `0` when `p.1 = p.2` and `1` when `p.1 ≠ p.2`. -/
@[expose] noncomputable def zeroOneLoss {𝓨 : Type*} (p : 𝓨 × 𝓨) : ℝ := by
  classical
  exact if p.1 = p.2 then 0 else 1

/-- Definitional expansion of `zeroOneLoss`. -/
lemma zeroOneLoss_def {𝓨 : Type*} (p : 𝓨 × 𝓨) :
    zeroOneLoss p = by
      classical
      exact if p.1 = p.2 then 0 else 1 :=
  rfl

/-- Pointwise evaluation of `zeroOneLoss`. -/
lemma zeroOneLoss_apply {𝓨 : Type*} (y' y : 𝓨) :
    zeroOneLoss (y', y) = by
      classical
      exact if y' = y then 0 else 1 :=
  rfl

/-- `zeroOneLoss` vanishes when `y' = y`. -/
@[simp, grind =]
lemma zeroOneLoss_eq_zero {𝓨 : Type*} {y' y : 𝓨} (h : y' = y) :
    zeroOneLoss (y', y) = 0 := by
  classical
  exact ite_eq_left h

/-- `zeroOneLoss` equals `1` when `y' ≠ y`. -/
@[simp, grind =]
lemma zeroOneLoss_eq_one {𝓨 : Type*} {y' y : 𝓨} (h : y' ≠ y) :
    zeroOneLoss (y', y) = 1 := by
  classical
  exact ite_eq_right h

/-- Nonnegativity of `zeroOneLoss`. -/
lemma zeroOneLoss_nonneg {𝓨 : Type*} (p : 𝓨 × 𝓨) : 0 ≤ zeroOneLoss p := by
  classical
  change 0 ≤ if p.1 = p.2 then (0 : ℝ) else 1
  split_ifs <;> norm_num

/-- Upper bound `zeroOneLoss p ≤ 1`. -/
lemma zeroOneLoss_le_one {𝓨 : Type*} (p : 𝓨 × 𝓨) : zeroOneLoss p ≤ 1 := by
  classical
  change (if p.1 = p.2 then (0 : ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

/-- Joint measurability of `zeroOneLoss` under `[MeasurableEq 𝓨]`. -/
theorem measurable_zeroOneLoss {𝓨 : Type*} [MeasurableSpace 𝓨] [MeasurableEq 𝓨] :
    Measurable (zeroOneLoss (𝓨 := 𝓨)) := by
  classical
  have hdiag : MeasurableSet {p : 𝓨 × 𝓨 | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have heq : zeroOneLoss (𝓨 := 𝓨) = fun p : 𝓨 × 𝓨 ↦ if p.1 = p.2 then 0 else 1 := rfl
  rw [heq]
  exact Measurable.ite hdiag measurable_const measurable_const

section ClosedFormAndOptimality

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩]
  [MeasurableEq 𝓨']

/-- **Optimal exponential parameter** `\eta_\star = \log((p_0 (1 - p_1)) / (p_1 (1 - p_0)))`. -/
@[expose] noncomputable def zeroOneLoss_etaStar (p₀ p₁ : ℝ) : ℝ :=
  Real.log ((p₀ * (1 - p₁)) / (p₁ * (1 - p₀)))

/-- Definitional expansion of `zeroOneLoss_etaStar`. -/
lemma zeroOneLoss_etaStar_def (p₀ p₁ : ℝ) :
    zeroOneLoss_etaStar p₀ p₁ = Real.log ((p₀ * (1 - p₁)) / (p₁ * (1 - p₀))) := rfl

/-- **Repaired optimal coin-betting parameter** `\lambda_\star = (p_0 - p_1) / (p_0 (1 - p_0))`
(repairing the sign typo `(p_1 - p_0) / (p_0 (1 - p_0))` in the statement of Theorem
`(\ell_{0\text{--}1} loss)` in `arXiv:2610.11388v1`). -/
@[expose] noncomputable def zeroOneLoss_lamStar (p₀ p₁ : ℝ) : ℝ :=
  (p₀ - p₁) / (p₀ * (1 - p₀))

/-- Definitional expansion of `zeroOneLoss_lamStar`. -/
lemma zeroOneLoss_lamStar_def (p₀ p₁ : ℝ) :
    zeroOneLoss_lamStar p₀ p₁ = (p₀ - p₁) / (p₀ * (1 - p₀)) := rfl

private lemma integral_indicator_zeroOne {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsProbabilityMeasure μ] {s : Set Ω'} [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (a b : ℝ) :
    ∫ ω', (if ω' ∈ s then a else b) ∂μ = μ.real s * a + (1 - μ.real s) * b := by
  have hfn : (fun ω' ↦ if ω' ∈ s then a else b) =
      fun ω' ↦ s.indicator (fun _ ↦ a) ω' + sᶜ.indicator (fun _ ↦ b) ω' := by
    ext ω'; by_cases hω : ω' ∈ s <;> simp [hω]
  rw [hfn,
    integral_add ((integrable_const a).indicator hs) ((integrable_const b).indicator hs.compl),
    integral_indicator hs, integral_indicator hs.compl, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, measureReal_compl hs, probReal_univ]

private lemma measurableSet_err (m : 𝓧 × 𝓩 → 𝓨') (hm : Measurable m) (y : 𝓨') (z : 𝓩) :
    MeasurableSet {x' : 𝓧 | m (x', z) ≠ y} := by
  have hm_x : Measurable (fun x' ↦ m (x', z)) := hm.comp (measurable_id.prodMk measurable_const)
  exact (measurableSet_eq_fun hm_x measurable_const).compl

omit [MeasurableSpace 𝓧] [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩] [MeasurableEq 𝓨'] in
private lemma exp_neg_zeroOne_eval (m : 𝓧 × 𝓩 → 𝓨') (η : ℝ) (y : 𝓨') (z : 𝓩) (x' : 𝓧)
    [DecidablePred (· ∈ {u : 𝓧 | m (u, z) ≠ y})] :
    Real.exp (-η * zeroOneLoss (m (x', z), y)) =
      if x' ∈ {u : 𝓧 | m (u, z) ≠ y} then Real.exp (-η) else 1 := by
  by_cases h : m (x', z) = y <;> simp [h]

private lemma expEVal_zeroOne_denom_eq (K : Kernel 𝓩 𝓧) [IsMarkovKernel K]
    (m : 𝓧 × 𝓩 → 𝓨') (hm : Measurable m) (η : ℝ) (y : 𝓨') (z : 𝓩) :
    ∫ x', Real.exp (-η * zeroOneLoss (m (x', z), y)) ∂K z =
      (K z).real {x' | m (x', z) ≠ y} * Real.exp (-η) +
        (1 - (K z).real {x' | m (x', z) ≠ y}) := by
  classical
  simp_rw [exp_neg_zeroOne_eval]
  rw [integral_indicator_zeroOne (K z) (measurableSet_err m hm y z) (Real.exp (-η)) 1, mul_one]

/-- **Closed-form conditional e-power of `expEVal`** for `0-1` loss:
`∫ x, Real.log (expEVal K m zeroOneLoss η (x, y, z)) ∂μX =
  -η * p₁ - Real.log (p₀ * Real.exp (-η) + (1 - p₀))`. -/
theorem zeroOneLoss_expEPower_eq {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {μX : Measure 𝓧} [IsProbabilityMeasure μX]
    {m : 𝓧 × 𝓩 → 𝓨'} (hm : Measurable m) (y : 𝓨') (z : 𝓩)
    (hp₀ : 0 < (K z).real {x' | m (x', z) ≠ y} ∧ (K z).real {x' | m (x', z) ≠ y} < 1)
    (η : ℝ) :
    ∫ x, Real.log (expEVal K m zeroOneLoss η (x, y, z)) ∂μX =
      -η * μX.real {x | m (x, z) ≠ y} -
        Real.log ((K z).real {x' | m (x', z) ≠ y} * Real.exp (-η) +
          (1 - (K z).real {x' | m (x', z) ≠ y})) := by
  classical
  let p₀ := (K z).real {x' | m (x', z) ≠ y}
  let p₁ := μX.real {x | m (x, z) ≠ y}
  let D := p₀ * Real.exp (-η) + (1 - p₀)
  have hD_pos : 0 < D := add_pos (mul_pos hp₀.1 (Real.exp_pos _)) (sub_pos.mpr hp₀.2)
  have hden : ∫ x', Real.exp (-η * zeroOneLoss (m (x', z), y)) ∂K z = D :=
    expEVal_zeroOne_denom_eq K m hm η y z
  have hfn : (fun x ↦ Real.log (expEVal K m zeroOneLoss η (x, y, z))) =
      fun x ↦ if x ∈ {u : 𝓧 | m (u, z) ≠ y} then -η - Real.log D else -Real.log D := by
    ext x
    rw [expEVal_def]
    change Real.log (Real.exp (-η * zeroOneLoss (m (x, z), y)) /
      ∫ x', Real.exp (-η * zeroOneLoss (m (x', z), y)) ∂K z) = _
    rw [hden, Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp]
    by_cases hx : m (x, z) = y <;> simp [hx]
  rw [hfn,
    integral_indicator_zeroOne μX (measurableSet_err m hm y z) (-η - Real.log D) (-Real.log D)]
  change p₁ * (-η - Real.log D) + (1 - p₁) * (-Real.log D) = -η * p₁ - Real.log D
  ring

private lemma cbRBEVal_zeroOne_eval (K : Kernel 𝓩 𝓧) [IsMarkovKernel K]
    (m : 𝓧 × 𝓩 → 𝓨') (hm : Measurable m) (lam : ℝ) (y : 𝓨') (z : 𝓩) (x : 𝓧)
    [DecidablePred (· ∈ {u : 𝓧 | m (u, z) ≠ y})] :
    cbRBEVal K m zeroOneLoss lam (x, y, z) =
      if x ∈ {u : 𝓧 | m (u, z) ≠ y} then 1 + lam * ((K z).real {x' | m (x', z) ≠ y} - 1)
      else 1 + lam * (K z).real {x' | m (x', z) ≠ y} := by
  have hint_Kz : ∫ x', zeroOneLoss (m (x', z), y) ∂K z = (K z).real {x' | m (x', z) ≠ y} := by
    classical
    have hfn : (fun x' ↦ zeroOneLoss (m (x', z), y)) =
        fun x' ↦ if x' ∈ {u : 𝓧 | m (u, z) ≠ y} then 1 else 0 := by
      ext x'; by_cases h : m (x', z) = y <;> simp [h]
    rw [hfn, integral_indicator_zeroOne (K z) (measurableSet_err m hm y z) 1 0]
    ring
  rw [cbRBEVal_def]
  change 1 + lam * ((∫ x', zeroOneLoss (m (x', z), y) ∂K z) - zeroOneLoss (m (x, z), y)) = _
  rw [hint_Kz]
  by_cases hx : m (x, z) = y <;> simp [hx]

/-- **Closed-form conditional e-power of `cbRBEVal`** for `0-1` loss on the open feasible interval
`lam ∈ Set.Ioo (-(1 / p₀)) (1 / (1 - p₀))`:
`∫ x, Real.log (cbRBEVal K m zeroOneLoss lam (x, y, z)) ∂μX =
  (1 - p₁) * Real.log (1 + lam * p₀) + p₁ * Real.log (1 + lam * (p₀ - 1))`. -/
theorem zeroOneLoss_cbRBEPower_eq {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {μX : Measure 𝓧} [IsProbabilityMeasure μX]
    {m : 𝓧 × 𝓩 → 𝓨'} (hm : Measurable m) (y : 𝓨') (z : 𝓩) (lam : ℝ) :
    ∫ x, Real.log (cbRBEVal K m zeroOneLoss lam (x, y, z)) ∂μX =
      (1 - μX.real {x | m (x, z) ≠ y}) * Real.log (1 + lam * (K z).real {x' | m (x', z) ≠ y}) +
        μX.real {x | m (x, z) ≠ y} *
          Real.log (1 + lam * ((K z).real {x' | m (x', z) ≠ y} - 1)) := by
  classical
  have hfn : (fun x ↦ Real.log (cbRBEVal K m zeroOneLoss lam (x, y, z))) =
      fun x ↦ if x ∈ {u : 𝓧 | m (u, z) ≠ y} then
        Real.log (1 + lam * ((K z).real {x' | m (x', z) ≠ y} - 1))
      else Real.log (1 + lam * (K z).real {x' | m (x', z) ≠ y}) := by
    ext x
    rw [cbRBEVal_zeroOne_eval K m hm lam y z x]
    split_ifs <;> rfl
  rw [hfn, integral_indicator_zeroOne μX (measurableSet_err m hm y z)]
  ring

private lemma zeroOne_exp_obj_hasDerivAt (p₀ p₁ η : ℝ) (hp₀ : 0 < p₀ ∧ p₀ < 1) :
    HasDerivAt
      (fun t ↦ -t * p₁ - Real.log (p₀ * Real.exp (-t) + (1 - p₀)))
      (-p₁ + (p₀ * Real.exp (-η)) / (p₀ * Real.exp (-η) + (1 - p₀))) η := by
  have hD_pos : 0 < p₀ * Real.exp (-η) + (1 - p₀) :=
    add_pos (mul_pos hp₀.1 (Real.exp_pos _)) (sub_pos.mpr hp₀.2)
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * p₁) (-p₁) η :=
    (((hasDerivAt_id η).neg.mul_const p₁).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ p₀ * Real.exp (-t) + (1 - p₀)) (-p₀ * Real.exp (-η)) η := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-η) * (-1)) η :=
      (Real.hasDerivAt_exp (-η)).comp η (hasDerivAt_id η).neg
    have hmul := hexp.const_mul p₀
    have hadd := hmul.add (hasDerivAt_const η (1 - p₀))
    convert hadd using 1; ring
  have hlog := h2.log hD_pos.ne'
  convert h1.sub hlog using 1; ring

/-- **Global optimality of `zeroOneLoss_etaStar`** over all `η : ℝ` for the `0-1` loss conditional
exponential e-power. -/
theorem isMaxOn_zeroOneLoss_expEPower {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {μX : Measure 𝓧} [IsProbabilityMeasure μX]
    {m : 𝓧 × 𝓩 → 𝓨'} (hm : Measurable m) (y : 𝓨') (z : 𝓩)
    (hp₀ : 0 < (K z).real {x' | m (x', z) ≠ y} ∧ (K z).real {x' | m (x', z) ≠ y} < 1)
    (hp₁ : 0 < μX.real {x | m (x, z) ≠ y} ∧ μX.real {x | m (x, z) ≠ y} < 1) :
    IsMaxOn (fun η ↦ ∫ x, Real.log (expEVal K m zeroOneLoss η (x, y, z)) ∂μX) Set.univ
      (zeroOneLoss_etaStar ((K z).real {x' | m (x', z) ≠ y}) (μX.real {x | m (x, z) ≠ y})) := by
  let p₀ := (K z).real {x' | m (x', z) ≠ y}
  let p₁ := μX.real {x | m (x, z) ≠ y}
  let f : ℝ → ℝ := fun η ↦ -η * p₁ - Real.log (p₀ * Real.exp (-η) + (1 - p₀))
  have h_eq : (fun η ↦ ∫ x, Real.log (expEVal K m zeroOneLoss η (x, y, z)) ∂μX) = f := by
    ext η; exact zeroOneLoss_expEPower_eq hm y z hp₀ η
  rw [h_eq]
  let ηStar := zeroOneLoss_etaStar p₀ p₁
  have h_deriv :
      ∀ t : ℝ, HasDerivAt f (-p₁ + p₀ * Real.exp (-t) / (p₀ * Real.exp (-t) + (1 - p₀))) t :=
    fun t ↦ zeroOne_exp_obj_hasDerivAt p₀ p₁ t hp₀
  have h_exp_star : Real.exp (-ηStar) = (p₁ * (1 - p₀)) / (p₀ * (1 - p₁)) := by
    have hpos_r : 0 < (p₀ * (1 - p₁)) / (p₁ * (1 - p₀)) :=
      div_pos (mul_pos hp₀.1 (sub_pos.mpr hp₁.2)) (mul_pos hp₁.1 (sub_pos.mpr hp₀.2))
    rw [show ηStar = Real.log ((p₀ * (1 - p₁)) / (p₁ * (1 - p₀))) from rfl,
      Real.exp_neg, Real.exp_log hpos_r, inv_div]
  have h_mono : MonotoneOn f (Iic ηStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic ηStar)
      (fun t _ ↦ (h_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (h_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Iic] at ht
    rw [(h_deriv t).deriv]
    have h_le : Real.exp (-ηStar) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht.le)
    rw [h_exp_star] at h_le
    have hD_pos : 0 < p₀ * Real.exp (-t) + (1 - p₀) :=
      add_pos (mul_pos hp₀.1 (Real.exp_pos _)) (sub_pos.mpr hp₀.2)
    have hmul : p₁ * (p₀ * Real.exp (-t) + (1 - p₀)) ≤ p₀ * Real.exp (-t) := by
      have hsub : p₁ * (1 - p₀) ≤ p₀ * (1 - p₁) * Real.exp (-t) := by
        have hpos1 : 0 < p₀ * (1 - p₁) := mul_pos hp₀.1 (sub_pos.mpr hp₁.2)
        exact (div_le_iff₀ hpos1).mp h_le |>.trans_eq (by ring)
      linarith
    rw [← sub_eq_neg_add, sub_nonneg, le_div_iff₀ hD_pos]
    exact hmul
  have h_anti : AntitoneOn f (Ici ηStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici ηStar)
      (fun t _ ↦ (h_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (h_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(h_deriv t).deriv]
    have h_le : Real.exp (-t) ≤ Real.exp (-ηStar) := Real.exp_le_exp.mpr (neg_le_neg ht.le)
    rw [h_exp_star] at h_le
    have hD_pos : 0 < p₀ * Real.exp (-t) + (1 - p₀) :=
      add_pos (mul_pos hp₀.1 (Real.exp_pos _)) (sub_pos.mpr hp₀.2)
    have hmul : p₀ * Real.exp (-t) ≤ p₁ * (p₀ * Real.exp (-t) + (1 - p₀)) := by
      have hpos1 : 0 < p₀ * (1 - p₁) := mul_pos hp₀.1 (sub_pos.mpr hp₁.2)
      have hsub := (le_div_iff₀ hpos1).mp h_le
      linarith
    rw [← sub_eq_neg_add, sub_nonpos, div_le_iff₀ hD_pos]
    exact hmul
  exact isMaxOn_univ_of_mono_anti h_mono h_anti

private lemma zeroOne_cb_obj_hasDerivAt (p₀ p₁ t : ℝ) (hp₀ : 0 < p₀ ∧ p₀ < 1)
    (ht : t ∈ Ioo (-(1 / p₀)) (1 / (1 - p₀))) :
    HasDerivAt
      (fun u ↦ (1 - p₁) * Real.log (1 + u * p₀) + p₁ * Real.log (1 + u * (p₀ - 1)))
      ((1 - p₁) * p₀ / (1 + t * p₀) + p₁ * (p₀ - 1) / (1 + t * (p₀ - 1))) t := by
  have h1_pos : 0 < 1 + t * p₀ := by
    have hlt := mul_lt_mul_of_pos_right ht.1 hp₀.1
    rw [neg_mul, one_div_mul_cancel hp₀.1.ne'] at hlt
    linarith
  have h2_pos : 0 < 1 + t * (p₀ - 1) := by
    have h1p0 : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
    have hlt : t * (1 - p₀) < 1 := (lt_div_iff₀ h1p0).mp ht.2
    linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u * p₀) p₀ t :=
    (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const p₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 + u * (p₀ - 1)) (p₀ - 1) t :=
    (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const (p₀ - 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hl1 := (hd1.log h1_pos.ne').const_mul (1 - p₁)
  have hl2 := (hd2.log h2_pos.ne').const_mul p₁
  convert hl1.add hl2 using 1; ring

/-- **Global optimality of the repaired `zeroOneLoss_lamStar`** over the open feasible interval
`Set.Ioo (-(1 / p₀)) (1 / (1 - p₀))` for the `0-1` loss conditional coin-betting e-power. -/
theorem isMaxOn_zeroOneLoss_cbRBEPower {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {μX : Measure 𝓧} [IsProbabilityMeasure μX]
    {m : 𝓧 × 𝓩 → 𝓨'} (hm : Measurable m) (y : 𝓨') (z : 𝓩)
    (hp₀ : 0 < (K z).real {x' | m (x', z) ≠ y} ∧ (K z).real {x' | m (x', z) ≠ y} < 1)
    (hp₁ : 0 < μX.real {x | m (x, z) ≠ y} ∧ μX.real {x | m (x, z) ≠ y} < 1) :
    IsMaxOn (fun lam ↦ ∫ x, Real.log (cbRBEVal K m zeroOneLoss lam (x, y, z)) ∂μX)
      (Ioo (-(1 / (K z).real {x' | m (x', z) ≠ y}))
        (1 / (1 - (K z).real {x' | m (x', z) ≠ y})))
      (zeroOneLoss_lamStar ((K z).real {x' | m (x', z) ≠ y}) (μX.real {x | m (x, z) ≠ y})) := by
  let p₀ := (K z).real {x' | m (x', z) ≠ y}
  let p₁ := μX.real {x | m (x, z) ≠ y}
  let g : ℝ → ℝ := fun u ↦ (1 - p₁) * Real.log (1 + u * p₀) + p₁ * Real.log (1 + u * (p₀ - 1))
  have h_eq : (fun lam ↦ ∫ x, Real.log (cbRBEVal K m zeroOneLoss lam (x, y, z)) ∂μX) = g := by
    ext lam; exact zeroOneLoss_cbRBEPower_eq hm y z lam
  rw [h_eq]
  let a := -(1 / p₀)
  let b := 1 / (1 - p₀)
  let lStar := zeroOneLoss_lamStar p₀ p₁
  have h1p0 : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  have hp0ne : p₀ ≠ 0 := hp₀.1.ne'
  have h1p0ne : 1 - p₀ ≠ 0 := h1p0.ne'
  have ha_lt_star : a < lStar := by
    have : 0 < (1 - p₁) / (p₀ * (1 - p₀)) := div_pos (sub_pos.mpr hp₁.2) (mul_pos hp₀.1 h1p0)
    have hdiff : lStar - a = (1 - p₁) / (p₀ * (1 - p₀)) := by
      dsimp only [lStar, a, zeroOneLoss_lamStar]; field_simp [hp0ne, h1p0ne]; ring
    linarith
  have hstar_lt_b : lStar < b := by
    have : 0 < p₁ / (p₀ * (1 - p₀)) := div_pos hp₁.1 (mul_pos hp₀.1 h1p0)
    have hdiff : b - lStar = p₁ / (p₀ * (1 - p₀)) := by
      dsimp only [lStar, b, zeroOneLoss_lamStar]; field_simp [hp0ne, h1p0ne]; ring
    linarith
  have h_deriv : ∀ t ∈ Ioo a b, HasDerivAt g
      ((1 - p₁) * p₀ / (1 + t * p₀) + p₁ * (p₀ - 1) / (1 + t * (p₀ - 1))) t :=
    fun t ht ↦ zeroOne_cb_obj_hasDerivAt p₀ p₁ t hp₀ ht
  have h_deriv_val : ∀ t ∈ Ioo a b,
      deriv g t = ((p₀ - p₁) - t * (p₀ * (1 - p₀))) / ((1 + t * p₀) * (1 + t * (p₀ - 1))) :=
    fun t ht ↦ by
      have h1_pos : 0 < 1 + t * p₀ := by nlinarith [div_mul_cancel₀ (1 : ℝ) hp0ne, ht.1]
      have h2_pos : 0 < 1 + t * (p₀ - 1) := by
        have hlt : t * (1 - p₀) < 1 := (lt_div_iff₀ h1p0).mp ht.2
        linarith
      rw [(h_deriv t ht).deriv, div_add_div _ _ h1_pos.ne' h2_pos.ne']
      congr 1; ring
  have h_mono : MonotoneOn g (Ioc a lStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc a lStar) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        (h_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hstar_lt_b⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (h_deriv t ⟨ht.1, lt_trans ht.2 hstar_lt_b⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at ht
      have ht_mem : t ∈ Ioo a b := ⟨ht.1, lt_trans ht.2 hstar_lt_b⟩
      rw [h_deriv_val t ht_mem]
      have h1_pos : 0 < 1 + t * p₀ := by nlinarith [div_mul_cancel₀ (1 : ℝ) hp0ne, ht.1]
      have h2_pos : 0 < 1 + t * (p₀ - 1) := by
        have hlt : t * (1 - p₀) < 1 := (lt_div_iff₀ h1p0).mp ht_mem.2
        linarith
      refine div_nonneg ?_ (mul_pos h1_pos h2_pos).le
      have hmul : t * (p₀ * (1 - p₀)) ≤ lStar * (p₀ * (1 - p₀)) :=
        mul_le_mul_of_nonneg_right ht.2.le (mul_pos hp₀.1 h1p0).le
      have hstar_eq : lStar * (p₀ * (1 - p₀)) = p₀ - p₁ :=
        div_mul_cancel₀ _ (mul_pos hp₀.1 h1p0).ne'
      linarith
  have h_anti : AntitoneOn g (Ico lStar b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico lStar b) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        (h_deriv t ⟨lt_of_lt_of_le ha_lt_star ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (h_deriv t ⟨lt_trans ha_lt_star ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at ht
      have ht_mem : t ∈ Ioo a b := ⟨lt_trans ha_lt_star ht.1, ht.2⟩
      rw [h_deriv_val t ht_mem]
      have h1_pos : 0 < 1 + t * p₀ := by nlinarith [div_mul_cancel₀ (1 : ℝ) hp0ne, ht_mem.1]
      have h2_pos : 0 < 1 + t * (p₀ - 1) := by
        have hlt : t * (1 - p₀) < 1 := (lt_div_iff₀ h1p0).mp ht.2
        linarith
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos h1_pos h2_pos).le
      have hmul : lStar * (p₀ * (1 - p₀)) ≤ t * (p₀ * (1 - p₀)) :=
        mul_le_mul_of_nonneg_right ht.1.le (mul_pos hp₀.1 h1p0).le
      have hstar_eq : lStar * (p₀ * (1 - p₀)) = p₀ - p₁ :=
        div_mul_cancel₀ _ (mul_pos hp₀.1 h1p0).ne'
      linarith
  exact isMaxOn_Ioo_of_mono_anti h_mono h_anti

/-- **Coincidence of optimal exponential and coin-betting e-values for `0-1` loss**: at `η_star
= zeroOneLoss_etaStar p₀ p₁` and the repaired
`lam_star = zeroOneLoss_lamStar p₀ p₁`, `expEVal` and `cbRBEVal` agree pointwise and both equal
`(1 - p₁) / (1 - p₀)` on `m (x, z) = y` and `p₁ / p₀` on `m (x, z) ≠ y`. -/
theorem zeroOneLoss_opt_expEVal_eq_cbRBEVal {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {μX : Measure 𝓧} {m : 𝓧 × 𝓩 → 𝓨'} (hm : Measurable m) (y : 𝓨') (z : 𝓩)
    (hp₀ : 0 < (K z).real {x' | m (x', z) ≠ y} ∧ (K z).real {x' | m (x', z) ≠ y} < 1)
    (hp₁ : 0 < μX.real {x | m (x, z) ≠ y} ∧ μX.real {x | m (x, z) ≠ y} < 1)
    (x : 𝓧) [Decidable (m (x, z) = y)] :
    let p₀ := (K z).real {x' | m (x', z) ≠ y}
    let p₁ := μX.real {x | m (x, z) ≠ y}
    expEVal K m zeroOneLoss (zeroOneLoss_etaStar p₀ p₁) (x, y, z) =
      cbRBEVal K m zeroOneLoss (zeroOneLoss_lamStar p₀ p₁) (x, y, z) ∧
    cbRBEVal K m zeroOneLoss (zeroOneLoss_lamStar p₀ p₁) (x, y, z) =
      if m (x, z) = y then (1 - p₁) / (1 - p₀) else p₁ / p₀ := by
  classical
  intro p₀ p₁
  have h1p0 : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀.2).ne'
  have h1p1 : 1 - p₁ ≠ 0 := (sub_pos.mpr hp₁.2).ne'
  have hp0ne : p₀ ≠ 0 := hp₀.1.ne'
  have hp1ne : p₁ ≠ 0 := hp₁.1.ne'
  have hexp_star : Real.exp (-(zeroOneLoss_etaStar p₀ p₁)) = (p₁ * (1 - p₀)) / (p₀ * (1 - p₁)) := by
    have hpos_r : 0 < (p₀ * (1 - p₁)) / (p₁ * (1 - p₀)) :=
      div_pos (mul_pos hp₀.1 (sub_pos.mpr hp₁.2)) (mul_pos hp₁.1 (sub_pos.mpr hp₀.2))
    rw [zeroOneLoss_etaStar_def, Real.exp_neg, Real.exp_log hpos_r, inv_div]
  have hden : ∫ x', Real.exp (-zeroOneLoss_etaStar p₀ p₁ * zeroOneLoss (m (x', z), y)) ∂K z =
      (1 - p₀) / (1 - p₁) := by
    rw [expEVal_zeroOne_denom_eq K m hm _ y z]
    change p₀ * Real.exp (-(zeroOneLoss_etaStar p₀ p₁)) + (1 - p₀) = (1 - p₀) / (1 - p₁)
    rw [hexp_star]
    field_simp [hp0ne, h1p1]; ring
  have hcb_eval := cbRBEVal_zeroOne_eval K m hm (zeroOneLoss_lamStar p₀ p₁) y z x
  have hcb_val : cbRBEVal K m zeroOneLoss (zeroOneLoss_lamStar p₀ p₁) (x, y, z) =
      if m (x, z) = y then (1 - p₁) / (1 - p₀) else p₁ / p₀ := by
    rw [hcb_eval]
    by_cases hx : m (x, z) = y
    · have hn : x ∉ {u : 𝓧 | m (u, z) ≠ y} := by simp [hx]
      rw [ite_eq_right hn, ite_eq_left hx, zeroOneLoss_lamStar_def]
      field_simp [hp0ne, h1p0]; ring
    · have hn : x ∈ {u : 𝓧 | m (u, z) ≠ y} := hx
      rw [ite_eq_left hn, ite_eq_right hx, zeroOneLoss_lamStar_def]
      field_simp [hp0ne, h1p0]; ring
  refine ⟨?_, hcb_val⟩
  rw [hcb_val, expEVal_def]
  change Real.exp (-zeroOneLoss_etaStar p₀ p₁ * zeroOneLoss (m (x, z), y)) /
      (∫ x', Real.exp (-zeroOneLoss_etaStar p₀ p₁ * zeroOneLoss (m (x', z), y)) ∂K z) = _
  rw [hden]
  by_cases hx : m (x, z) = y
  · rw [ite_eq_left hx, zeroOneLoss_eq_zero hx, mul_zero, Real.exp_zero, one_div_div]
  · rw [ite_eq_right hx, zeroOneLoss_eq_one hx, mul_one,
      show -zeroOneLoss_etaStar p₀ p₁ = -(zeroOneLoss_etaStar p₀ p₁) from rfl, hexp_star]
    field_simp [hp0ne, h1p0, h1p1]

/-- **Erratum counterexample for the un-repaired `0-1` loss theorem statement**:
1. For any `(p₀, p₁)` in `(0, 1)²` with `p₁ ≠ p₀`, substituting the paper's literal formula
   `lam_wrong = (p₁ - p₀) / (p₀ * (1 - p₀))` into `1 + lam_wrong * p₀` (the correct-prediction
   branch `m (x, z) = y`) fails to equal `(1 - p₁) / (1 - p₀)`.
2. Concretely on `Bool` with `K = const () (bernoulli 1/2)`, `μX = bernoulli 1/4`, `m (x, ()) = x`,
   `y = false`, `lam_wrong = -1` evaluates to `cbRBEVal = 1/2 ≠ 3/2` at `x = false` and gives
   strictly negative conditional e-power `< 0`. -/
theorem zeroOneLoss_unrepaired_formula_counterexample :
    (∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < 1 → 0 < p₁ → p₁ < 1 → p₁ ≠ p₀ →
      1 + ((p₁ - p₀) / (p₀ * (1 - p₀))) * p₀ ≠ (1 - p₁) / (1 - p₀)) ∧
    ∃ (K : Kernel Unit Bool) (_ : IsMarkovKernel K) (μX : Measure Bool)
      (_ : IsProbabilityMeasure μX) (m : Bool × Unit → Bool),
      let lamWrong := (μX.real {x | m (x, ()) ≠ false} -
        (K ()).real {x' | m (x', ()) ≠ false}) /
        ((K ()).real {x' | m (x', ()) ≠ false} * (1 - (K ()).real {x' | m (x', ()) ≠ false}))
      cbRBEVal K m zeroOneLoss lamWrong (false, false, ()) = 1 / 2 ∧
      cbRBEVal K m zeroOneLoss lamWrong (false, false, ()) ≠
        (1 - μX.real {x | m (x, ()) ≠ false}) / (1 - (K ()).real {x' | m (x', ()) ≠ false}) ∧
      ∫ x, Real.log (cbRBEVal K m zeroOneLoss lamWrong (x, false, ())) ∂μX < 0 := by
  refine ⟨fun p₀ p₁ hp₀0 hp₀1 _ _ hne heq ↦ ?_, ?_⟩
  · have h1p0 : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀1).ne'
    have hdiff : (1 + ((p₁ - p₀) / (p₀ * (1 - p₀))) * p₀) - (1 - p₁) / (1 - p₀) =
        2 * (p₁ - p₀) / (1 - p₀) := by
      field_simp [hp₀0.ne', h1p0]; ring
    rw [heq, sub_self] at hdiff
    have hnum : 2 * (p₁ - p₀) = 0 := by
      have := congrArg (· * (1 - p₀)) hdiff
      simp only [zero_mul, div_mul_cancel₀ _ h1p0] at this
      exact this.symm
    exact hne (sub_eq_zero.mp (by linarith))
  · let ν₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let μX : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩
    let K : Kernel Unit Bool := Kernel.const Unit ν₀
    let m : Bool × Unit → Bool := fun p ↦ p.1
    have hm : Measurable m := measurable_fst
    have hp₀_val : (K ()).real {x' | m (x', ()) ≠ false} = 1 / 2 := by
      have hset : {x' : Bool | m (x', ()) ≠ false} = {true} := by ext b; cases b <;> simp [m]
      rw [hset, Kernel.const_apply]
      change ν₀.real {true} = 1 / 2
      simp [ν₀, bernoulliMeasure_real_apply_of_mem_of_notMem]
    have hp₁_val : μX.real {x | m (x, ()) ≠ false} = 1 / 4 := by
      have hset : {x : Bool | m (x, ()) ≠ false} = {true} := by ext b; cases b <;> simp [m]
      rw [hset]
      simp [μX, bernoulliMeasure_real_apply_of_mem_of_notMem]
    refine ⟨K, inferInstance, μX, inferInstance, m, ?_⟩
    dsimp only
    have hlam : ((μX.real {x | m (x, ()) ≠ false} - (K ()).real {x' | m (x', ()) ≠ false}) /
        ((K ()).real {x' | m (x', ()) ≠ false} *
          (1 - (K ()).real {x' | m (x', ()) ≠ false}))) = -1 := by
      rw [hp₀_val, hp₁_val]; norm_num
    rw [hlam]
    have hcb_f : cbRBEVal K m zeroOneLoss (-1) (false, false, ()) = 1 / 2 := by
      rw [cbRBEVal_zeroOne_eval K m hm (-1) false () false, hp₀_val]
      have hmem : (false : Bool) ∉ {u : Bool | m (u, ()) ≠ false} := by simp [m]
      rw [ite_eq_right hmem]; norm_num
    have hpow_neg : ∫ x, Real.log (cbRBEVal K m zeroOneLoss (-1) (x, false, ())) ∂μX < 0 := by
      rw [zeroOneLoss_cbRBEPower_eq hm false () (-1), hp₀_val, hp₁_val]
      have hval1 : 1 + (-1 : ℝ) * (1 / 2 : ℝ) = 1 / 2 := by norm_num
      have hval2 : 1 + (-1 : ℝ) * ((1 / 2 : ℝ) - 1) = 3 / 2 := by norm_num
      rw [hval1, hval2]
      have h1 : Real.log (1 / 2 : ℝ) ≤ -((1 : ℝ) / 2) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have h2 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        linarith
      nlinarith [h1, h2]
    refine ⟨hcb_f, ?_, hpow_neg⟩
    rw [hcb_f, hp₀_val, hp₁_val]
    norm_num

end ClosedFormAndOptimality

end ZeroOneLoss

end Papers.arxiv_2610_11388
