module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat,
   "From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in
   Offshore Wind Farms", arXiv:2610.28167 (v1), https://arxiv.org/abs/2610.28167v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_28167.StylizedModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Counterexample to Support-Restricted Likelihood Ratio Monotonicity

This module constructs an explicit two-day genuine-carrier probability model disproving the literal
support-restricted wording of Proposition 1 (`prop:aware_vs_blind`) in Section 2.1 of Wang, Mieth,
and Ezzat (`arXiv:2610.28167v1`), under standard Lean axioms.

When the conditional revenue density $f_{V \mid C}(\cdot \mid c)$ shifts to a disjoint higher
interval as curtailment $c$ crosses $\Delta G / P^{\mathrm{nom}} = 1/2$, the likelihood ratio
$v \mapsto f_{V \mid C}(v \mid c_2) / f_{V \mid C}(v \mid c_1)$ is identically $1$ or $0$ on the
support (and topological support) of $f_{V \mid C}(\cdot \mid c_1)$ for all $c_1 \le c_2$, hence
nonincreasing there, yet selecting the minimum-revenue day strictly increases expected
maintenance-induced revenue loss ($86 / 225 > 1 / 3$).

## Main declarations

* `Papers.arxiv_2610_28167.ceFC`, `Papers.arxiv_2610_28167.ceFVC`: explicit marginal
  curtailment density on $[0, 3/4] \subset [0, 1]$ and piecewise-uniform conditional revenue
  density with disjoint regime supports $[1, 3/2]$ ($c < 1/2$) and $[2, 3]$ ($c \ge 1/2$).
* `Papers.arxiv_2610_28167.ceSingleMeasure`, `Papers.arxiv_2610_28167.ceProb`,
  `Papers.arxiv_2610_28167.ceC`, `Papers.arxiv_2610_28167.ceK`: single-day bivariate law,
  two-day product probability measure, and pointwise-valid curtailment and price random variables
  satisfying all standing model assumptions and `ProbabilityTheory.HasBivariatePDF`.
* `Papers.arxiv_2610_28167.ce_expected_loss_blind`,
  `Papers.arxiv_2610_28167.ce_expected_loss_informed`: exact expected maintenance losses
  $\mathbb{E}[\Delta V^{\mathrm{B}}] = 1 / 3$ and
  $\mathbb{E}[\Delta V^{\mathrm{I}}] = 86 / 225$.
* `Papers.arxiv_2610_28167.not_expected_loss_informed_le_blind_of_support_ratio`: packaged
  counterexample establishing strict inequality
  $\mathbb{E}[\Delta V^{\mathrm{B}}] < \mathbb{E}[\Delta V^{\mathrm{I}}]$ under all standing
  assumptions together with support-restricted likelihood-ratio antitonicity.

## Source correspondence

* `IISE_Transactions_Latex_Template.tex` (`arXiv:2610.28167v1`):
  - `\label{prop:aware_vs_blind}` and `\label{eq:aware_vs_blind}` (literal support-restricted
    formulation): `antitoneOn_div_ceFVC_support`, `antitoneOn_div_ceFVC_closure_support`,
    `ce_expected_loss_blind`, `ce_expected_loss_informed`,
    `not_expected_loss_informed_le_blind_of_support_ratio`.

## Formalization Notes

Documents the genuine-carrier counterexample recorded in `README.md#formalization-notes` for
Proposition 1 (`prop:aware_vs_blind`) when likelihood-ratio monotonicity is restricted solely to
the support of $f_{V \mid C}(\cdot \mid c_1)$ without reverse-$\mathrm{TP}_2$ or common support.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open scoped Topology ENNReal

namespace Papers.arxiv_2610_28167

/-! ### Marginal Curtailment and Conditional Revenue Densities -/

/-- Marginal curtailment density $f_C(c) = \frac{32}{15}(1 - c)\mathbf{1}_{[0, 3/4]}(c)$ supported
on $[0, 3/4] \subseteq [0, 1]$. -/
noncomputable def ceFC (c : ℝ) : ℝ :=
  (Icc (0 : ℝ) (3 / 4)).indicator (fun x ↦ (32 / 15 : ℝ) * (1 - x)) c

/-- Definitional unfolding of `ceFC`. -/
lemma ceFC_def (c : ℝ) :
    ceFC c = (Icc (0 : ℝ) (3 / 4)).indicator (fun x ↦ (32 / 15 : ℝ) * (1 - x)) c := by rfl

/-- `ceFC` is everywhere nonnegative. -/
theorem ceFC_nonneg (c : ℝ) : 0 ≤ ceFC c := by
  rw [ceFC_def]
  refine indicator_nonneg (fun x hx ↦ ?_) c
  have hx1 : x ≤ 3 / 4 := hx.2
  linarith

/-- `ceFC` vanishes outside $[0, 3/4]$. -/
lemma ceFC_eq_zero_of_notMem_Icc_three_quarters {c : ℝ} (hc : c ∉ Icc (0 : ℝ) (3 / 4)) :
    ceFC c = 0 := by
  rw [ceFC_def, indicator_of_notMem hc]

/-- `ceFC` vanishes outside $[0, 1]$. -/
theorem ceFC_eq_zero_of_notMem_Icc {c : ℝ} (hc : c ∉ Icc (0 : ℝ) 1) : ceFC c = 0 := by
  refine ceFC_eq_zero_of_notMem_Icc_three_quarters fun h ↦ hc ⟨h.1, ?_⟩
  linarith [h.2]

/-- Borel measurability of `ceFC`. -/
theorem measurable_ceFC : Measurable ceFC := by
  have heq : ceFC = (Icc (0 : ℝ) (3 / 4)).indicator (fun x ↦ (32 / 15 : ℝ) * (1 - x)) :=
    funext ceFC_def
  rw [heq]
  exact (measurable_const.mul (measurable_const.sub measurable_id)).indicator measurableSet_Icc

private lemma hasDerivAt_ceFC_antideriv (c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (32 / 15 : ℝ) * (x - x ^ 2 / 2)) ((32 / 15 : ℝ) * (1 - c)) c := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * c) c := by
    simpa using hasDerivAt_pow 2 c
  have hhalf : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) c c := by
    convert hpow.div_const (2 : ℝ) using 1
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - c) c :=
    (hasDerivAt_id c).sub hhalf
  simpa using hsub.const_mul (32 / 15 : ℝ)

private lemma setIntegral_ceFC_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    (∫ c in Icc a b, ceFC c) =
      (32 / 15 : ℝ) * (b - b ^ 2 / 2) - (32 / 15 : ℝ) * (a - a ^ 2 / 2) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) (3 / 4) := fun x hx ↦ ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
  have hcongr : EqOn ceFC (fun x : ℝ ↦ (32 / 15 : ℝ) * (1 - x)) (Icc a b) := fun x hx ↦ by
    rw [ceFC_def, indicator_of_mem (hsub hx)]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_ceFC_antideriv x)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b)

/-- `ceFC` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_ceFC : Integrable ceFC volume := by
  have heq : ceFC = (Icc (0 : ℝ) (3 / 4)).indicator (fun x ↦ (32 / 15 : ℝ) * (1 - x)) :=
    funext ceFC_def
  rw [heq]
  have hint : IntegrableOn (fun x : ℝ ↦ (32 / 15 : ℝ) * (1 - x)) (Icc (0 : ℝ) (3 / 4)) volume :=
    (continuous_const.mul (continuous_const.sub continuous_id)).integrableOn_Icc
  exact hint.integrable_indicator measurableSet_Icc

/-- `ceFC` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_ceFC : ∫ c, ceFC c = 1 := by
  have heq : ceFC = (Icc (0 : ℝ) (3 / 4)).indicator (fun x ↦ (32 / 15 : ℝ) * (1 - x)) :=
    funext ceFC_def
  rw [heq, integral_indicator measurableSet_Icc]
  have h := setIntegral_ceFC_Icc (le_refl (0 : ℝ)) (by norm_num) (le_refl (3 / 4 : ℝ))
  have hcongr : EqOn (fun x : ℝ ↦ (32 / 15 : ℝ) * (1 - x)) ceFC (Icc (0 : ℝ) (3 / 4)) :=
    fun x hx ↦ by rw [ceFC_def, indicator_of_mem hx]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, h]
  norm_num

/-- Conditional revenue density $f_{V \mid C}(v \mid c)$, equal to $2 \mathbf{1}_{[1, 3/2]}(v)$
when $c < 1 / 2$ and $\mathbf{1}_{[2, 3]}(v)$ when $c \ge 1 / 2$. -/
noncomputable def ceFVC (v c : ℝ) : ℝ :=
  if c < 1 / 2 then
    (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ)) v
  else
    (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) v

/-- Definitional unfolding of `ceFVC`. -/
lemma ceFVC_def (v c : ℝ) :
    ceFVC v c =
      if c < 1 / 2 then
        (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ)) v
      else
        (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) v := by rfl

/-- `ceFVC` is everywhere nonnegative. -/
theorem ceFVC_nonneg (c v : ℝ) : 0 ≤ ceFVC v c := by
  rw [ceFVC_def]
  split_ifs
  · exact indicator_nonneg (fun _ _ ↦ by norm_num) v
  · exact indicator_nonneg (fun _ _ ↦ by norm_num) v

/-- Borel measurability of the uncurried conditional density `(c, v) ↦ ceFVC v c`. -/
theorem measurable_uncurry_ceFVC : Measurable (fun p : ℝ × ℝ ↦ ceFVC p.2 p.1) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 < (1 / 2 : ℝ)} :=
    measurableSet_lt measurable_fst measurable_const
  have h1 : Measurable (fun p : ℝ × ℝ ↦ (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ)) p.2) :=
    (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  have h2 : Measurable (fun p : ℝ × ℝ ↦ (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
    (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  have heq : (fun p : ℝ × ℝ ↦ ceFVC p.2 p.1) =
      fun p : ℝ × ℝ ↦ if p.1 < 1 / 2 then
        (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ)) p.2
      else
        (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) p.2 :=
    funext fun p ↦ ceFVC_def p.2 p.1
  rw [heq]
  exact Measurable.ite hs h1 h2

/-- For every curtailment level $c \in \mathbb{R}$, `v ↦ ceFVC v c` is integrable. -/
theorem integrable_ceFVC (c : ℝ) : Integrable (fun v ↦ ceFVC v c) volume := by
  have heq : (fun v ↦ ceFVC v c) =
      if c < 1 / 2 then (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ))
      else (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) := by
    ext v
    rw [ceFVC_def]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- For every curtailment level $c \in \mathbb{R}$, `v ↦ ceFVC v c` integrates to $1$. -/
theorem integral_ceFVC (c : ℝ) : ∫ v, ceFVC v c = 1 := by
  have heq : (fun v ↦ ceFVC v c) =
      if c < 1 / 2 then (Icc (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (2 : ℝ))
      else (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)) := by
    ext v
    rw [ceFVC_def]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le]
    · norm_num
    · norm_num
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le]
    · norm_num
    · norm_num

/-- Characterization of the positivity set $\{v \mid 0 < f_{V \mid C}(v \mid c)\}$. -/
lemma support_pos_ceFVC_eq (c : ℝ) :
    {v : ℝ | 0 < ceFVC v c} = if c < 1 / 2 then Icc (1 : ℝ) (3 / 2) else Icc (2 : ℝ) 3 := by
  ext v
  change 0 < ceFVC v c ↔ v ∈ if c < 1 / 2 then Icc (1 : ℝ) (3 / 2) else Icc (2 : ℝ) 3
  rw [ceFVC_def]
  split_ifs with hc
  · by_cases hv : v ∈ Icc (1 : ℝ) (3 / 2) <;> simp [hv]
  · by_cases hv : v ∈ Icc (2 : ℝ) 3 <;> simp [hv]

/-- The positivity set $\{v \mid 0 < f_{V \mid C}(v \mid c)\}$ equals its topological closure. -/
lemma closure_support_pos_ceFVC_eq (c : ℝ) :
    closure {v : ℝ | 0 < ceFVC v c} = {v : ℝ | 0 < ceFVC v c} := by
  rw [support_pos_ceFVC_eq]
  split_ifs <;> exact isClosed_Icc.closure_eq

/-- For all $c_1 \le c_2$, the likelihood ratio $v \mapsto f_{V \mid C}(v \mid c_2) /
f_{V \mid C}(v \mid c_1)$ is nonincreasing over the positivity set
$\{v \mid 0 < f_{V \mid C}(v \mid c_1)\}$. -/
theorem antitoneOn_div_ceFVC_support {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    AntitoneOn (fun v ↦ ceFVC v c₂ / ceFVC v c₁) {v : ℝ | 0 < ceFVC v c₁} := by
  intro v₁ hv₁ v₂ hv₂ _
  rw [support_pos_ceFVC_eq] at hv₁ hv₂
  change ceFVC v₂ c₂ / ceFVC v₂ c₁ ≤ ceFVC v₁ c₂ / ceFVC v₁ c₁
  by_cases h1 : c₁ < 1 / 2
  · rw [ite_eq_left h1] at hv₁ hv₂
    by_cases h2 : c₂ < 1 / 2
    · rw [ceFVC_def v₂ c₂, ite_eq_left h2, indicator_of_mem hv₂,
        ceFVC_def v₂ c₁, ite_eq_left h1, indicator_of_mem hv₂,
        ceFVC_def v₁ c₂, ite_eq_left h2, indicator_of_mem hv₁,
        ceFVC_def v₁ c₁, ite_eq_left h1, indicator_of_mem hv₁]
    · have hv₁' : v₁ ∉ Icc (2 : ℝ) 3 := fun h ↦ by linarith [hv₁.2, h.1]
      have hv₂' : v₂ ∉ Icc (2 : ℝ) 3 := fun h ↦ by linarith [hv₂.2, h.1]
      rw [ceFVC_def v₂ c₂, ite_eq_right h2, indicator_of_notMem hv₂',
        ceFVC_def v₂ c₁, ite_eq_left h1, indicator_of_mem hv₂,
        ceFVC_def v₁ c₂, ite_eq_right h2, indicator_of_notMem hv₁',
        ceFVC_def v₁ c₁, ite_eq_left h1, indicator_of_mem hv₁]
  · have h2 : ¬ c₂ < 1 / 2 := fun hlt ↦ h1 (lt_of_le_of_lt hc hlt)
    rw [ite_eq_right h1] at hv₁ hv₂
    rw [ceFVC_def v₂ c₂, ite_eq_right h2, indicator_of_mem hv₂,
      ceFVC_def v₂ c₁, ite_eq_right h1, indicator_of_mem hv₂,
      ceFVC_def v₁ c₂, ite_eq_right h2, indicator_of_mem hv₁,
      ceFVC_def v₁ c₁, ite_eq_right h1, indicator_of_mem hv₁]

/-- For all $c_1 \le c_2$, the likelihood ratio $v \mapsto f_{V \mid C}(v \mid c_2) /
f_{V \mid C}(v \mid c_1)$ is also nonincreasing over the topological closure of
$\{v \mid 0 < f_{V \mid C}(v \mid c_1)\}$. -/
theorem antitoneOn_div_ceFVC_closure_support {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    AntitoneOn (fun v ↦ ceFVC v c₂ / ceFVC v c₁) (closure {v : ℝ | 0 < ceFVC v c₁}) := by
  rw [closure_support_pos_ceFVC_eq]
  exact antitoneOn_div_ceFVC_support hc

/-! ### Single-Day Law, Two-Day Product Measure, and Random Variables -/

/-- Single-day probability measure on $\mathbb{R} \times \mathbb{R}$ with joint density
`jointDensity ceFC ceFVC`. -/
noncomputable def ceSingleMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity ceFC ceFVC p.1 p.2))

/-- Definitional unfolding of `ceSingleMeasure`. -/
lemma ceSingleMeasure_def :
    ceSingleMeasure =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity ceFC ceFVC p.1 p.2)) := by
  rfl

private lemma measurable_uncurry_jointDensity_ce :
    Measurable (fun p : ℝ × ℝ ↦ jointDensity ceFC ceFVC p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ jointDensity ceFC ceFVC p.1 p.2) =
      fun p : ℝ × ℝ ↦ (ceFC ∘ Prod.fst) p * ceFVC p.2 p.1 :=
    funext fun p ↦ jointDensity_def ceFC ceFVC p.1 p.2
  rw [heq]
  exact (measurable_ceFC.comp measurable_fst).mul measurable_uncurry_ceFVC

private lemma jointDensity_ce_nonneg (c v : ℝ) : 0 ≤ jointDensity ceFC ceFVC c v := by
  rw [jointDensity_def]
  exact mul_nonneg (ceFC_nonneg c) (ceFVC_nonneg c v)

private noncomputable def ceSupport : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) (3 / 4) ×ˢ Icc (1 : ℝ) 3

private lemma measurableSet_ceSupport : MeasurableSet ceSupport :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma jointDensity_ce_eq_zero_of_notMem {p : ℝ × ℝ} (hp : p ∉ ceSupport) :
    jointDensity ceFC ceFVC p.1 p.2 = 0 := by
  rw [jointDensity_def]
  by_cases hp1 : p.1 ∈ Icc (0 : ℝ) (3 / 4)
  · have hp2 : p.2 ∉ Icc (1 : ℝ) 3 := fun h2 ↦ hp ⟨hp1, h2⟩
    rw [ceFVC_def]
    split_ifs
    · have hnot : p.2 ∉ Icc (1 : ℝ) (3 / 2) := fun h ↦ hp2 ⟨h.1, by linarith [h.2]⟩
      rw [indicator_of_notMem hnot, mul_zero]
    · have hnot : p.2 ∉ Icc (2 : ℝ) 3 := fun h ↦ hp2 ⟨by linarith [h.1], h.2⟩
      rw [indicator_of_notMem hnot, mul_zero]
  · rw [ceFC_eq_zero_of_notMem_Icc_three_quarters hp1, zero_mul]

private lemma ceSingleMeasure_compl_ceSupport : ceSingleMeasure ceSupportᶜ = 0 := by
  rw [ceSingleMeasure_def, withDensity_apply _ measurableSet_ceSupport.compl]
  have hzero : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity ceFC ceFVC p.1 p.2))
      (fun _ ↦ 0) ceSupportᶜ := fun p hp ↦ by
    simp [jointDensity_ce_eq_zero_of_notMem hp]
  rw [setLIntegral_congr_fun measurableSet_ceSupport.compl hzero, lintegral_zero]

private lemma ae_mem_ceSupport : ∀ᵐ p ∂ceSingleMeasure, p ∈ ceSupport := by
  rw [ae_iff]
  exact ceSingleMeasure_compl_ceSupport

/-- `ceSingleMeasure` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureCeSingleMeasure : IsProbabilityMeasure ceSingleMeasure := by
  refine ⟨?_⟩
  rw [ceSingleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity ceFC ceFVC p.1 p.2)) :=
    measurable_uncurry_jointDensity_ce.ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ c : ℝ,
      (∫⁻ v, ENNReal.ofReal (jointDensity ceFC ceFVC c v)) = ENNReal.ofReal (ceFC c) := by
    intro c
    have hmul : (fun v : ℝ ↦ ENNReal.ofReal (jointDensity ceFC ceFVC c v)) =
        fun v ↦ ENNReal.ofReal (ceFC c) * ENNReal.ofReal (ceFVC v c) := by
      ext v
      rw [jointDensity_def, ENNReal.ofReal_mul (ceFC_nonneg c)]
    rw [hmul, lintegral_const_mul'' _ (integrable_ceFVC c).aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_ceFVC c)
        (Filter.Eventually.of_forall (ceFVC_nonneg c)),
      integral_ceFVC c, ENNReal.ofReal_one, mul_one]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_ceFC
    (Filter.Eventually.of_forall ceFC_nonneg), integral_ceFC, ENNReal.ofReal_one]

/-- Two-day product probability measure on `Fin 2 → ℝ × ℝ`. -/
noncomputable def ceProb : Measure (Fin 2 → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ ceSingleMeasure)

/-- Definitional unfolding of `ceProb`. -/
lemma ceProb_def : ceProb = Measure.pi (fun _ : Fin 2 ↦ ceSingleMeasure) := by rfl

/-- `ceProb` is a probability measure on `Fin 2 → ℝ × ℝ`. -/
instance instIsProbabilityMeasureCeProb : IsProbabilityMeasure ceProb := by
  rw [ceProb_def]
  infer_instance

/-- Pointwise-valid daily curtailment random variable
$C_d(\omega) \in [0, 3/4] \subseteq [0, 1]$. -/
noncomputable def ceC (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) : ℝ :=
  max 0 (min (3 / 4) (ω d).1)

/-- Definitional unfolding of `ceC`. -/
lemma ceC_def (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) :
    ceC d ω = max 0 (min (3 / 4) (ω d).1) := by rfl

/-- Pointwise-valid daily electricity price random variable $K_d(\omega) \ge 0$. -/
noncomputable def ceK (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) : ℝ :=
  max 0 (ω d).2 / (1 - ceC d ω)

/-- Definitional unfolding of `ceK`. -/
lemma ceK_def (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) :
    ceK d ω = max 0 (ω d).2 / (1 - ceC d ω) := by rfl

/-- Every realization of `ceC d` lies in $[0, 3/4]$. -/
lemma ceC_mem_Icc_three_quarters (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) :
    ceC d ω ∈ Icc (0 : ℝ) (3 / 4) := by
  rw [ceC_def]
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Every realization of `ceC d` lies in $[0, 1]$. -/
theorem ceC_mem_Icc (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) :
    ceC d ω ∈ Icc (0 : ℝ) 1 := by
  have h := ceC_mem_Icc_three_quarters d ω
  exact ⟨h.1, by linarith [h.2]⟩

/-- Every realization of `ceK d` is nonnegative. -/
theorem ceK_nonneg (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) : 0 ≤ ceK d ω := by
  rw [ceK_def]
  have hc := (ceC_mem_Icc_three_quarters d ω).2
  exact div_nonneg (le_max_left _ _) (by linarith)

/-- Realized daily revenue at $P^{\mathrm{nom}} = 1$ equals $\max(0, (\omega\,d).2)$ everywhere. -/
theorem dailyRevenue_ceC_ceK (d : Fin 2) (ω : Fin 2 → ℝ × ℝ) :
    dailyRevenue 1 (ceC d ω) (ceK d ω) = max 0 (ω d).2 := by
  rw [dailyRevenue_def, ceK_def]
  have hc : 1 - ceC d ω ≠ 0 := by
    have h := (ceC_mem_Icc_three_quarters d ω).2
    linarith
  field_simp [hc]

/-- Borel measurability of `ceC d`. -/
theorem measurable_ceC (d : Fin 2) : Measurable (ceC d) := by
  have heq : ceC d = fun ω : Fin 2 → ℝ × ℝ ↦ max 0 (min (3 / 4) (ω d).1) := funext (ceC_def d)
  rw [heq]
  exact measurable_const.max (measurable_const.min (measurable_fst.comp (measurable_pi_apply d)))

/-- Borel measurability of `ceK d`. -/
theorem measurable_ceK (d : Fin 2) : Measurable (ceK d) := by
  have heq : ceK d = fun ω : Fin 2 → ℝ × ℝ ↦ max 0 (ω d).2 / (1 - ceC d ω) := funext (ceK_def d)
  rw [heq]
  exact (measurable_const.max (measurable_snd.comp (measurable_pi_apply d))).div
    (measurable_const.sub (measurable_ceC d))

private noncomputable def cePairMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min (3 / 4) p.1), max 0 p.2 / (1 - max 0 (min (3 / 4) p.1)))

private lemma measurable_cePairMap : Measurable cePairMap := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ max (0 : ℝ) (min (3 / 4) p.1)) :=
    measurable_const.max (measurable_const.min measurable_fst)
  exact h1.prodMk ((measurable_const.max measurable_snd).div (measurable_const.sub h1))

/-- The daily curtailment-price pairs $\{(C_d, K_d)\}_{d \in \mathrm{Fin}\,2}$ are mutually
independent under `ceProb`. -/
theorem iIndepFun_ceC_ceK : iIndepFun (fun d ω ↦ (ceC d ω, ceK d ω)) ceProb := by
  rw [ceProb_def]
  have heq : (fun d (ω : Fin 2 → ℝ × ℝ) ↦ (ceC d ω, ceK d ω)) =
      fun d ω ↦ cePairMap (ω d) := by
    ext d ω <;> simp [cePairMap, ceC_def, ceK_def]
  rw [heq]
  exact iIndepFun_pi (μ := fun _ : Fin 2 ↦ ceSingleMeasure)
    (X := fun _ : Fin 2 ↦ cePairMap) (fun _ ↦ measurable_cePairMap.aemeasurable)

/-- Each daily curtailment-price pair $(C_d, K_d)$ is identically distributed to $(C_0, K_0)$. -/
theorem identDistrib_ceC_ceK (d : Fin 2) :
    IdentDistrib (fun ω ↦ (ceC d ω, ceK d ω)) (fun ω ↦ (ceC 0 ω, ceK 0 ω)) ceProb ceProb := by
  have hmp_d : MeasurePreserving (Function.eval d) ceProb ceSingleMeasure := by
    rw [ceProb_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) d
  have hmp_0 : MeasurePreserving (Function.eval 0) ceProb ceSingleMeasure := by
    rw [ceProb_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) 0
  have hid : IdentDistrib (Function.eval d) (Function.eval (0 : Fin 2)) ceProb ceProb :=
    { aemeasurable_fst := (measurable_pi_apply d).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [hmp_d.map_eq, hmp_0.map_eq] }
  have hd : (fun ω ↦ (ceC d ω, ceK d ω)) = cePairMap ∘ Function.eval d := by
    ext ω <;> simp [cePairMap, ceC_def, ceK_def]
  have h0 : (fun ω ↦ (ceC 0 ω, ceK 0 ω)) = cePairMap ∘ Function.eval (0 : Fin 2) := by
    ext ω <;> simp [cePairMap, ceC_def, ceK_def]
  rw [hd, h0]
  exact hid.comp measurable_cePairMap

/-- Each daily curtailment-revenue pair $(C_d, V_d)$ has joint bivariate density
`jointDensity ceFC ceFVC` under `ceProb`. -/
theorem hasBivariatePDF_ceC_dailyRevenue (d : Fin 2) :
    HasBivariatePDF (ceC d) (fun ω ↦ dailyRevenue 1 (ceC d ω) (ceK d ω)) ceProb
      (jointDensity ceFC ceFVC) := by
  have hV : (fun ω ↦ dailyRevenue 1 (ceC d ω) (ceK d ω)) = fun ω ↦ max 0 (ω d).2 :=
    funext (dailyRevenue_ceC_ceK d)
  rw [hasBivariatePDF_iff]
  refine ⟨measurable_ceC d, ?_, measurable_uncurry_jointDensity_ce, jointDensity_ce_nonneg, ?_⟩
  · rw [hV]
    exact measurable_const.max (measurable_snd.comp (measurable_pi_apply d))
  · let clampCV : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min (3 / 4) p.1), max 0 p.2)
    have hclamp_meas : Measurable clampCV :=
      (measurable_const.max (measurable_const.min measurable_fst)).prodMk
        (measurable_const.max measurable_snd)
    have hmp : MeasurePreserving (Function.eval d) ceProb ceSingleMeasure := by
      rw [ceProb_def]
      exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) d
    have hcomp : (fun ω ↦ (ceC d ω, dailyRevenue 1 (ceC d ω) (ceK d ω))) =
        clampCV ∘ Function.eval d := by
      ext ω
      · simp [clampCV, ceC_def]
      · simp [clampCV, dailyRevenue_ceC_ceK]
    rw [hcomp, ← Measure.map_map hclamp_meas (measurable_pi_apply d), hmp.map_eq]
    have hae : clampCV =ᶠ[ae ceSingleMeasure] id := by
      filter_upwards [ae_mem_ceSupport] with p hp
      rcases hp with ⟨⟨hc0, hc34⟩, ⟨hv1, _⟩⟩
      ext
      · simp [clampCV, min_eq_right hc34, max_eq_right hc0]
      · simp [clampCV, max_eq_right (by linarith : (0 : ℝ) ≤ p.2)]
    rw [Measure.map_congr hae, Measure.map_id, ceSingleMeasure_def]

/-! ### Integrability and Master Single-Day Expectation Formula -/

private lemma integrable_ceSingleMeasure_of_bound {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ p ∈ ceSupport, ‖φ p‖ ≤ M) : Integrable φ ceSingleMeasure :=
  Integrable.of_bound hφ.aestronglyMeasurable M (ae_mem_ceSupport.mono hM)

/-- `ceK d` is integrable under `ceProb`. -/
theorem integrable_ceK (d : Fin 2) : Integrable (ceK d) ceProb := by
  let g : ℝ × ℝ → ℝ := fun p ↦ max 0 p.2 / (1 - max 0 (min (3 / 4) p.1))
  have hg_meas : Measurable g :=
    (measurable_const.max measurable_snd).div
      (measurable_const.sub (measurable_const.max (measurable_const.min measurable_fst)))
  have hg_int : Integrable g ceSingleMeasure := by
    refine integrable_ceSingleMeasure_of_bound hg_meas (M := 12) fun p hp ↦ ?_
    rcases hp with ⟨⟨hc0, hc34⟩, ⟨hv1, hv3⟩⟩
    have h1 : max (0 : ℝ) (min (3 / 4) p.1) = p.1 := by
      rw [min_eq_right hc34, max_eq_right hc0]
    have h2 : max (0 : ℝ) p.2 = p.2 := max_eq_right (by linarith)
    have hden : 0 < 1 - p.1 := by linarith
    have hnn : 0 ≤ g p := by
      change 0 ≤ max 0 p.2 / (1 - max 0 (min (3 / 4) p.1))
      rw [h1, h2]
      exact div_nonneg (by linarith) hden.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    change max 0 p.2 / (1 - max 0 (min (3 / 4) p.1)) ≤ 12
    rw [h1, h2, div_le_iff₀ hden]
    linarith
  have hmp : MeasurePreserving (Function.eval d) ceProb ceSingleMeasure := by
    rw [ceProb_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) d
  have heq : ceK d = g ∘ Function.eval d := funext fun ω ↦ by
    rw [Function.comp_apply, ceK_def, ceC_def]
  rw [heq]
  exact hmp.integrable_comp_of_integrable hg_int

/-- Daily revenue is integrable under `ceProb`. -/
theorem integrable_ce_dailyRevenue (d : Fin 2) :
    Integrable (fun ω ↦ dailyRevenue 1 (ceC d ω) (ceK d ω)) ceProb := by
  let g : ℝ × ℝ → ℝ := fun p ↦ max 0 p.2
  have hg_int : Integrable g ceSingleMeasure := by
    refine integrable_ceSingleMeasure_of_bound (measurable_const.max measurable_snd) (M := 3)
      fun p hp ↦ ?_
    rcases hp with ⟨_, ⟨_, hv3⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) hv3
  have hmp : MeasurePreserving (Function.eval d) ceProb ceSingleMeasure := by
    rw [ceProb_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) d
  have heq : (fun ω ↦ dailyRevenue 1 (ceC d ω) (ceK d ω)) = g ∘ Function.eval d :=
    funext (dailyRevenue_ceC_ceK d)
  rw [heq]
  exact hmp.integrable_comp_of_integrable hg_int

/-- Maintenance-induced revenue loss on day $d$ is integrable under `ceProb`. -/
theorem integrable_ce_maintenanceLoss (d : Fin 2) :
    Integrable (fun ω ↦ maintenanceLoss 1 (1 / 2) (ceC d ω) (ceK d ω)) ceProb := by
  have hrev := integrable_ce_dailyRevenue d
  have hmeas : Measurable (fun ω ↦ maintenanceLoss 1 (1 / 2) (ceC d ω) (ceK d ω)) := by
    have heq : (fun ω ↦ maintenanceLoss 1 (1 / 2) (ceC d ω) (ceK d ω)) =
        fun ω ↦ max 0 (ω d).2 * (lossFraction 1 (1 / 2) ∘ ceC d) ω :=
      funext fun ω ↦ by
        rw [Function.comp_apply,
          maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num),
          dailyRevenue_ceC_ceK]
    rw [heq]
    exact (measurable_const.max (measurable_snd.comp (measurable_pi_apply d))).mul
      ((measurable_lossFraction 1 (1 / 2)).comp (measurable_ceC d))
  refine hrev.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (dailyRevenue_nonneg zero_le_one (ceC_mem_Icc d ω).2 (ceK_nonneg d ω))
      (lossFraction_nonneg 1 (1 / 2) (ceC d ω)))]
  calc dailyRevenue 1 (ceC d ω) (ceK d ω) * lossFraction 1 (1 / 2) (ceC d ω)
      ≤ dailyRevenue 1 (ceC d ω) (ceK d ω) * 1 :=
        mul_le_mul_of_nonneg_left
          (lossFraction_le_one zero_lt_one (by norm_num) (ceC d ω))
          (dailyRevenue_nonneg zero_le_one (ceC_mem_Icc d ω).2 (ceK_nonneg d ω))
    _ = dailyRevenue 1 (ceC d ω) (ceK d ω) := mul_one _

private lemma disjoint_Ico_Icc (a b c : ℝ) : Disjoint (Ico a b) (Icc b c) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.2

private lemma integral_ceSingleMeasure_eq {φ : ℝ × ℝ → ℝ}
    (hint_single : Integrable φ ceSingleMeasure) :
    ∫ p, φ p ∂ceSingleMeasure =
      (∫ c in Ico (0 : ℝ) (1 / 2), ceFC c * ∫ v in Icc (1 : ℝ) (3 / 2), 2 * φ (c, v)) +
        ∫ c in Icc (1 / 2 : ℝ) (3 / 4), ceFC c * ∫ v in Icc (2 : ℝ) 3, φ (c, v) := by
  have hρ_meas : AEMeasurable (fun p : ℝ × ℝ ↦ jointDensity ceFC ceFVC p.1 p.2) volume :=
    measurable_uncurry_jointDensity_ce.aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] fun p : ℝ × ℝ ↦ jointDensity ceFC ceFVC p.1 p.2 :=
    Filter.Eventually.of_forall fun p ↦ jointDensity_ce_nonneg p.1 p.2
  have hint_vol : Integrable (fun p : ℝ × ℝ ↦ jointDensity ceFC ceFVC p.1 p.2 * φ p) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas hρ_nn).1 hint_single
  rw [ceSingleMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
  simp only [smul_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod _ hint_vol]
  set F : ℝ → ℝ := fun c ↦ ∫ v, jointDensity ceFC ceFVC c v * φ (c, v)
  have hF_int : Integrable F volume := hint_vol.integral_prod_left
  have hF_supp : ∀ c ∉ Icc (0 : ℝ) (3 / 4), F c = 0 := fun c hc ↦ by
    simp [F, jointDensity_def, ceFC_eq_zero_of_notMem_Icc_three_quarters hc]
  have hF_ind : F = (Icc (0 : ℝ) (3 / 4)).indicator F := by
    ext c
    by_cases hc : c ∈ Icc (0 : ℝ) (3 / 4)
    · rw [indicator_of_mem hc]
    · rw [indicator_of_notMem hc, hF_supp c hc]
  have hunion : Icc (0 : ℝ) (3 / 4) = Ico (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) (3 / 4) :=
    (Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (1 / 2)) (Icc (1 / 2 : ℝ) (3 / 4)) :=
    disjoint_Ico_Icc 0 (1 / 2) (3 / 4)
  rw [hF_ind, integral_indicator measurableSet_Icc, hunion,
    setIntegral_union hdisj measurableSet_Icc hF_int.integrableOn hF_int.integrableOn]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ico fun c hc ↦ ?_
    have hlt : c < 1 / 2 := hc.2
    have hinner : (fun v : ℝ ↦ jointDensity ceFC ceFVC c v * φ (c, v)) =
        fun v ↦ ceFC c * (Icc (1 : ℝ) (3 / 2)).indicator (fun v ↦ 2 * φ (c, v)) v := by
      ext v
      rw [jointDensity_def, ceFVC_def, ite_eq_left hlt]
      by_cases hv : v ∈ Icc (1 : ℝ) (3 / 2)
      · simp [hv, mul_assoc]
      · simp [hv]
    change (∫ v, jointDensity ceFC ceFVC c v * φ (c, v)) = _
    rw [hinner, integral_const_mul, integral_indicator measurableSet_Icc]
  · refine setIntegral_congr_fun measurableSet_Icc fun c hc ↦ ?_
    have hge : ¬ c < 1 / 2 := not_lt.2 hc.1
    have hinner : (fun v : ℝ ↦ jointDensity ceFC ceFVC c v * φ (c, v)) =
        fun v ↦ ceFC c * (Icc (2 : ℝ) 3).indicator (fun v ↦ φ (c, v)) v := by
      ext v
      rw [jointDensity_def, ceFVC_def, ite_eq_right hge]
      by_cases hv : v ∈ Icc (2 : ℝ) 3
      · simp [hv]
      · simp [hv]
    change (∫ v, jointDensity ceFC ceFVC c v * φ (c, v)) = _
    rw [hinner, integral_const_mul, integral_indicator measurableSet_Icc]

/-! ### Auxiliary One-Dimensional Integrals -/

private lemma integral_ceFC_Ico_half : (∫ c in Ico (0 : ℝ) (1 / 2), ceFC c) = 4 / 5 := by
  rw [integral_Ico_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_ceFC_Icc (le_refl 0) (by norm_num) (by norm_num)]
  norm_num

private lemma integral_ceFC_Icc_half_three_quarters :
    (∫ c in Icc (1 / 2 : ℝ) (3 / 4), ceFC c) = 1 / 5 := by
  rw [setIntegral_ceFC_Icc (by norm_num) (by norm_num) (le_refl (3 / 4))]
  norm_num

private lemma integral_ceFC_mul_lossFraction_Ico_half :
    (∫ c in Ico (0 : ℝ) (1 / 2), ceFC c * lossFraction 1 (1 / 2) c) = 4 / 15 := by
  have hcongr : EqOn (fun c : ℝ ↦ ceFC c * lossFraction 1 (1 / 2) c)
      (fun c : ℝ ↦ (32 / 15 : ℝ) * (1 / 2 - c)) (Ico (0 : ℝ) (1 / 2)) := by
    intro c hc
    have hc_mem : c ∈ Icc (0 : ℝ) (3 / 4) := ⟨hc.1, by linarith [hc.2]⟩
    have hc_lt : c < (1 / 2 : ℝ) / 1 := by simpa using hc.2
    have hne : 1 - c ≠ 0 := by linarith [hc.2]
    change ceFC c * lossFraction 1 (1 / 2) c = (32 / 15 : ℝ) * (1 / 2 - c)
    rw [ceFC_def, indicator_of_mem hc_mem, lossFraction_of_lt zero_lt_one (by norm_num) hc_lt]
    field_simp [hne]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (32 / 15 : ℝ) * (t / 2 - t ^ 2 / 2))
        ((32 / 15 : ℝ) * (1 / 2 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert hpow.div_const (2 : ℝ) using 1
      ring
    have hsub : HasDerivAt (fun t : ℝ ↦ t / 2 - t ^ 2 / 2) (1 / 2 - x) x := h1.sub h2
    simpa using hsub.const_mul (32 / 15 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  norm_num

private lemma integrableOn_ceFC_mul_lossFraction_Ico_half :
    IntegrableOn (fun c : ℝ ↦ ceFC c * lossFraction 1 (1 / 2) c) (Ico (0 : ℝ) (1 / 2)) volume := by
  have hmeas : Measurable (fun c : ℝ ↦ ceFC c * (lossFraction 1 (1 / 2)) c) :=
    measurable_ceFC.mul (measurable_lossFraction 1 (1 / 2))
  refine integrable_ceFC.integrableOn.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun c ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (ceFC_nonneg c) (lossFraction_nonneg 1 (1 / 2) c))]
  calc ceFC c * lossFraction 1 (1 / 2) c
      ≤ ceFC c * 1 := mul_le_mul_of_nonneg_left (lossFraction_le_one zero_lt_one (by norm_num) c)
        (ceFC_nonneg c)
    _ = ceFC c := mul_one _

private lemma integral_two_mul_id_Icc {a b : ℝ} (hab : a ≤ b) :
    (∫ v in Icc a b, 2 * v) = b ^ 2 - a ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ v : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := fun v ↦ by
    simpa using hasDerivAt_pow 2 v
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
    ((continuous_const.mul continuous_id).intervalIntegrable a b)

private lemma integral_two_mul_id_Ico {a b : ℝ} (hab : a ≤ b) :
    (∫ v in Ico a b, 2 * v) = b ^ 2 - a ^ 2 := by
  rw [integral_Ico_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, integral_two_mul_id_Icc hab]

/-! ### Grid-Blind and Grid-Informed Expected Losses -/

private noncomputable def ceLossPair (p : ℝ × ℝ) : ℝ :=
  max 0 p.2 * lossFraction 1 (1 / 2) (max 0 (min (3 / 4) p.1))

private lemma measurable_ceLossPair : Measurable ceLossPair :=
  (measurable_const.max measurable_snd).mul
    ((measurable_lossFraction 1 (1 / 2)).comp
      (measurable_const.max (measurable_const.min measurable_fst)))

private lemma norm_ceLossPair_le_three {p : ℝ × ℝ} (hp : p ∈ ceSupport) :
    ‖ceLossPair p‖ ≤ 3 := by
  rcases hp with ⟨⟨_, _⟩, ⟨hv1, hv3⟩⟩
  have hnn : 0 ≤ ceLossPair p :=
    mul_nonneg (le_max_left _ _) (lossFraction_nonneg 1 (1 / 2) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ceLossPair p
      ≤ max 0 p.2 * 1 :=
        mul_le_mul_of_nonneg_left (lossFraction_le_one zero_lt_one (by norm_num) _)
          (le_max_left _ _)
    _ = p.2 := by rw [mul_one, max_eq_right (by linarith)]
    _ ≤ 3 := hv3

private lemma ceLossPair_on_ceSupport {p : ℝ × ℝ} (hp : p ∈ ceSupport) :
    ceLossPair p = p.2 * lossFraction 1 (1 / 2) p.1 := by
  rcases hp with ⟨⟨hc0, hc34⟩, ⟨hv1, _⟩⟩
  simp [ceLossPair, min_eq_right hc34, max_eq_right hc0,
    max_eq_right (by linarith : (0 : ℝ) ≤ p.2)]

/-- Expected maintenance-induced revenue loss under the grid-blind strategy (selecting day $0$)
equals $1 / 3$. -/
theorem ce_expected_loss_blind :
    ∫ ω, maintenanceLoss 1 (1 / 2) (ceC 0 ω) (ceK 0 ω) ∂ceProb = 1 / 3 := by
  have hmp : MeasurePreserving (Function.eval (0 : Fin 2)) ceProb ceSingleMeasure := by
    rw [ceProb_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ceSingleMeasure) 0
  have heq : (fun ω ↦ maintenanceLoss 1 (1 / 2) (ceC 0 ω) (ceK 0 ω)) =
      fun ω ↦ ceLossPair (Function.eval (0 : Fin 2) ω) := by
    ext ω
    rw [maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num),
      dailyRevenue_ceC_ceK, ceC_def, ceLossPair, Function.eval]
  rw [heq, ← integral_map (measurable_pi_apply (0 : Fin 2)).aemeasurable
      (by rw [hmp.map_eq]; exact measurable_ceLossPair.aestronglyMeasurable),
    hmp.map_eq,
    integral_ceSingleMeasure_eq
      (integrable_ceSingleMeasure_of_bound measurable_ceLossPair fun _ ↦ norm_ceLossPair_le_three)]
  have hterm1 :
      (∫ c in Ico (0 : ℝ) (1 / 2), ceFC c * ∫ v in Icc (1 : ℝ) (3 / 2), 2 * ceLossPair (c, v)) =
        1 / 3 := by
    have hcongr : EqOn
        (fun c : ℝ ↦ ceFC c * ∫ v in Icc (1 : ℝ) (3 / 2), 2 * ceLossPair (c, v))
        (fun c : ℝ ↦ (5 / 4 : ℝ) * (ceFC c * lossFraction 1 (1 / 2) c))
        (Ico (0 : ℝ) (1 / 2)) := by
      intro c hc
      have hinner : EqOn (fun v : ℝ ↦ 2 * ceLossPair (c, v))
          (fun v : ℝ ↦ lossFraction 1 (1 / 2) c * (2 * v)) (Icc (1 : ℝ) (3 / 2)) := by
        intro v hv
        have hp : (c, v) ∈ ceSupport := ⟨⟨hc.1, by linarith [hc.2]⟩, ⟨hv.1, by linarith [hv.2]⟩⟩
        change 2 * ceLossPair (c, v) = lossFraction 1 (1 / 2) c * (2 * v)
        rw [ceLossPair_on_ceSupport hp]
        ring
      change ceFC c * (∫ v in Icc (1 : ℝ) (3 / 2), 2 * ceLossPair (c, v)) =
        (5 / 4 : ℝ) * (ceFC c * lossFraction 1 (1 / 2) c)
      rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_const_mul,
        integral_two_mul_id_Icc (by norm_num)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_const_mul,
      integral_ceFC_mul_lossFraction_Ico_half]
    norm_num
  have hterm2 :
      (∫ c in Icc (1 / 2 : ℝ) (3 / 4), ceFC c * ∫ v in Icc (2 : ℝ) 3, ceLossPair (c, v)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun c hc ↦ ?_
    have hinner : EqOn (fun v : ℝ ↦ ceLossPair (c, v)) (fun _ ↦ 0) (Icc (2 : ℝ) 3) := by
      intro v hv
      have hp : (c, v) ∈ ceSupport := ⟨⟨by linarith [hc.1], hc.2⟩, ⟨by linarith [hv.1], hv.2⟩⟩
      have hge : (1 / 2 : ℝ) / 1 ≤ c := by simpa using hc.1
      change ceLossPair (c, v) = 0
      rw [ceLossPair_on_ceSupport hp, lossFraction_eq_zero_of_le hge, mul_zero]
    change ceFC c * (∫ v in Icc (2 : ℝ) 3, ceLossPair (c, v)) = 0
    rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_zero, mul_zero]
  rw [hterm1, hterm2, add_zero]

private lemma orderStatistic_zero_fin_two (v : Fin 2 → ℝ) :
    orderStatistic 0 v = min (v 0) (v 1) := by
  rw [orderStatistic_zero]
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le v (Finset.mem_univ 0)) (Finset.inf'_le v (Finset.mem_univ 1))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    rw [hi]
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma minRevenueDay_fin_two (v : Fin 2 → ℝ) :
    minRevenueDay v = if v 0 ≤ v 1 then 0 else 1 := by
  split_ifs with h
  · rw [minRevenueDay_eq_iff, orderStatistic_zero_fin_two, min_eq_left h]
    exact ⟨rfl, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩
  · push Not at h
    rw [minRevenueDay_eq_iff, orderStatistic_zero_fin_two, min_eq_right h.le]
    refine ⟨rfl, fun j hj ↦ ?_⟩
    fin_cases j
    · exact h
    · exact (lt_irrefl _ hj).elim

private noncomputable def ceInformedPair (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if max 0 q.1.2 ≤ max 0 q.2.2 then ceLossPair q.1 else ceLossPair q.2

private lemma measurable_ceInformedPair : Measurable ceInformedPair := by
  have hs : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | max (0 : ℝ) q.1.2 ≤ max 0 q.2.2} :=
    measurableSet_le (measurable_const.max (measurable_snd.comp measurable_fst))
      (measurable_const.max (measurable_snd.comp measurable_snd))
  exact Measurable.ite hs (measurable_ceLossPair.comp measurable_fst)
    (measurable_ceLossPair.comp measurable_snd)

private lemma ae_ceInformedPair_le_three :
    ∀ᵐ q ∂(ceSingleMeasure.prod ceSingleMeasure), ‖ceInformedPair q‖ ≤ 3 := by
  have hae : ∀ᵐ q ∂(ceSingleMeasure.prod ceSingleMeasure), q ∈ ceSupport ×ˢ ceSupport := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_ceSupport.prod measurableSet_ceSupport)]
    filter_upwards [ae_mem_ceSupport] with p₁ hp₁
    filter_upwards [ae_mem_ceSupport] with p₂ hp₂
    exact ⟨hp₁, hp₂⟩
  filter_upwards [hae] with q ⟨hq1, hq2⟩
  unfold ceInformedPair
  split_ifs
  · exact norm_ceLossPair_le_three hq1
  · exact norm_ceLossPair_le_three hq2

private lemma integrable_ceInformedPair_prod :
    Integrable ceInformedPair (ceSingleMeasure.prod ceSingleMeasure) :=
  Integrable.of_bound measurable_ceInformedPair.aestronglyMeasurable 3 ae_ceInformedPair_le_three

/-- Maintenance-induced revenue loss under the grid-informed strategy is integrable under
`ceProb`. -/
theorem integrable_ce_maintenanceLoss_informed :
    Integrable (fun ω ↦
      maintenanceLoss 1 (1 / 2)
        (ceC (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)
        (ceK (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)) ceProb := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ × ℝ)) ceProb
      (ceSingleMeasure.prod ceSingleMeasure) := by
    rw [ceProb_def]
    exact measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ceSingleMeasure)
  have heq : (fun ω ↦
      maintenanceLoss 1 (1 / 2)
        (ceC (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)
        (ceK (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)) =
      ceInformedPair ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ × ℝ) := by
    ext ω
    rw [Function.comp_apply, minRevenueDay_fin_two]
    simp only [dailyRevenue_ceC_ceK, MeasurableEquiv.piFinTwo_apply, ceInformedPair]
    split_ifs <;>
      rw [maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num),
        dailyRevenue_ceC_ceK, ceC_def, ceLossPair]
  rw [heq]
  exact hmp.integrable_comp_of_integrable integrable_ceInformedPair_prod

private lemma inner_informed_low {c₀ v₀ : ℝ} (hc₀ : c₀ ∈ Ico (0 : ℝ) (1 / 2))
    (hv₀ : v₀ ∈ Icc (1 : ℝ) (3 / 2)) :
    (∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) =
      (4 / 15 : ℝ) * (v₀ ^ 2 - 1) +
        lossFraction 1 (1 / 2) c₀ * ((13 / 5 : ℝ) * v₀ - (8 / 5 : ℝ) * v₀ ^ 2) := by
  have hp₀ : (c₀, v₀) ∈ ceSupport :=
    ⟨⟨hc₀.1, by linarith [hc₀.2]⟩, ⟨hv₀.1, by linarith [hv₀.2]⟩⟩
  have hmeas₁ : Measurable (fun p₁ : ℝ × ℝ ↦ ceInformedPair ((c₀, v₀), p₁)) :=
    measurable_ceInformedPair.comp (measurable_const.prodMk measurable_id)
  have hbound₁ : ∀ p₁ ∈ ceSupport, ‖ceInformedPair ((c₀, v₀), p₁)‖ ≤ 3 := by
    intro p₁ hp₁
    unfold ceInformedPair
    split_ifs
    · exact norm_ceLossPair_le_three hp₀
    · exact norm_ceLossPair_le_three hp₁
  rw [integral_ceSingleMeasure_eq (integrable_ceSingleMeasure_of_bound hmeas₁ hbound₁)]
  have hv₀_nn : 0 ≤ v₀ := by linarith [hv₀.1]
  have hterm1 :
      (∫ c₁ in Ico (0 : ℝ) (1 / 2),
        ceFC c₁ * ∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) =
      (v₀ ^ 2 - 1) * (4 / 15 : ℝ) +
        (lossFraction 1 (1 / 2) c₀ * (3 * v₀ - 2 * v₀ ^ 2)) * (4 / 5 : ℝ) := by
    have hcongr_c : EqOn
        (fun c₁ : ℝ ↦ ceFC c₁ *
          ∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
        (fun c₁ : ℝ ↦ (v₀ ^ 2 - 1) * (ceFC c₁ * lossFraction 1 (1 / 2) c₁) +
          (lossFraction 1 (1 / 2) c₀ * (3 * v₀ - 2 * v₀ ^ 2)) * ceFC c₁)
        (Ico (0 : ℝ) (1 / 2)) := by
      intro c₁ hc₁
      have hunion : Icc (1 : ℝ) (3 / 2) = Ico (1 : ℝ) v₀ ∪ Icc v₀ (3 / 2) :=
        (Ico_union_Icc_eq_Icc hv₀.1 hv₀.2).symm
      have hdisj : Disjoint (Ico (1 : ℝ) v₀) (Icc v₀ (3 / 2)) :=
        disjoint_Ico_Icc 1 v₀ (3 / 2)
      have hint_v : IntegrableOn
          (fun v₁ : ℝ ↦ 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
          (Icc (1 : ℝ) (3 / 2)) volume := by
        have hm : Measurable (fun v₁ : ℝ ↦ 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) :=
          measurable_const.mul (hmeas₁.comp (measurable_const.prodMk measurable_id))
        refine (continuous_const (y := (6 : ℝ))).integrableOn_Icc.mono'
          hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v₁ hv₁
        have hp₁ : (c₁, v₁) ∈ ceSupport :=
          ⟨⟨hc₁.1, by linarith [hc₁.2]⟩, ⟨hv₁.1, by linarith [hv₁.2]⟩⟩
        have hb := hbound₁ (c₁, v₁) hp₁
        rw [norm_mul, Real.norm_ofNat]
        linarith
      have hpart1 :
          (∫ v₁ in Ico (1 : ℝ) v₀, 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) =
            lossFraction 1 (1 / 2) c₁ * (v₀ ^ 2 - 1) := by
        have hcongr1 : EqOn (fun v₁ : ℝ ↦ 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
            (fun v₁ : ℝ ↦ lossFraction 1 (1 / 2) c₁ * (2 * v₁)) (Ico (1 : ℝ) v₀) := by
          intro v₁ hv₁
          have hv₁_nn : 0 ≤ v₁ := by linarith [hv₁.1]
          have hnot : ¬ max (0 : ℝ) v₀ ≤ max 0 v₁ := by
            rw [max_eq_right hv₀_nn, max_eq_right hv₁_nn]
            exact not_le.2 hv₁.2
          have hp₁ : (c₁, v₁) ∈ ceSupport :=
            ⟨⟨hc₁.1, by linarith [hc₁.2]⟩, ⟨hv₁.1, by linarith [hv₁.2, hv₀.2]⟩⟩
          change 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)) = lossFraction 1 (1 / 2) c₁ * (2 * v₁)
          rw [ceInformedPair, ite_eq_right hnot, ceLossPair_on_ceSupport hp₁]
          ring
        rw [setIntegral_congr_fun measurableSet_Ico hcongr1, integral_const_mul,
          integral_two_mul_id_Ico hv₀.1]
        ring
      have hpart2 :
          (∫ v₁ in Icc v₀ (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) =
            lossFraction 1 (1 / 2) c₀ * (3 * v₀ - 2 * v₀ ^ 2) := by
        have hcongr2 : EqOn (fun v₁ : ℝ ↦ 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
            (fun _ ↦ 2 * (v₀ * lossFraction 1 (1 / 2) c₀)) (Icc v₀ (3 / 2)) := by
          intro v₁ hv₁
          have hv₁_nn : 0 ≤ v₁ := le_trans hv₀_nn hv₁.1
          have hle : max (0 : ℝ) v₀ ≤ max 0 v₁ := by
            rw [max_eq_right hv₀_nn, max_eq_right hv₁_nn]
            exact hv₁.1
          change 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)) = 2 * (v₀ * lossFraction 1 (1 / 2) c₀)
          rw [ceInformedPair, ite_eq_left hle, ceLossPair_on_ceSupport hp₀]
        rw [setIntegral_congr_fun measurableSet_Icc hcongr2, setIntegral_const,
          Real.volume_real_Icc_of_le hv₀.2, smul_eq_mul]
        ring
      change ceFC c₁ * (∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) = _
      rw [hunion, setIntegral_union hdisj measurableSet_Icc
        (hint_v.mono_set (by rw [hunion]; exact subset_union_left))
        (hint_v.mono_set (by rw [hunion]; exact subset_union_right)),
        hpart1, hpart2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr_c,
      integral_add (integrableOn_ceFC_mul_lossFraction_Ico_half.const_mul _)
        (integrable_ceFC.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_ceFC_mul_lossFraction_Ico_half, integral_ceFC_Ico_half]
  have hterm2 :
      (∫ c₁ in Icc (1 / 2 : ℝ) (3 / 4),
        ceFC c₁ * ∫ v₁ in Icc (2 : ℝ) 3, ceInformedPair ((c₀, v₀), (c₁, v₁))) =
      (v₀ * lossFraction 1 (1 / 2) c₀) * (1 / 5 : ℝ) := by
    have hcongr_c : EqOn
        (fun c₁ : ℝ ↦ ceFC c₁ * ∫ v₁ in Icc (2 : ℝ) 3, ceInformedPair ((c₀, v₀), (c₁, v₁)))
        (fun c₁ : ℝ ↦ (v₀ * lossFraction 1 (1 / 2) c₀) * ceFC c₁)
        (Icc (1 / 2 : ℝ) (3 / 4)) := by
      intro c₁ _
      have hcongr_v : EqOn (fun v₁ : ℝ ↦ ceInformedPair ((c₀, v₀), (c₁, v₁)))
          (fun _ ↦ v₀ * lossFraction 1 (1 / 2) c₀) (Icc (2 : ℝ) 3) := by
        intro v₁ hv₁
        have hv₁_nn : 0 ≤ v₁ := by linarith [hv₁.1]
        have hle : max (0 : ℝ) v₀ ≤ max 0 v₁ := by
          rw [max_eq_right hv₀_nn, max_eq_right hv₁_nn]
          linarith [hv₀.2, hv₁.1]
        change ceInformedPair ((c₀, v₀), (c₁, v₁)) = v₀ * lossFraction 1 (1 / 2) c₀
        rw [ceInformedPair, ite_eq_left hle, ceLossPair_on_ceSupport hp₀]
      change ceFC c₁ * (∫ v₁ in Icc (2 : ℝ) 3, ceInformedPair ((c₀, v₀), (c₁, v₁))) =
        (v₀ * lossFraction 1 (1 / 2) c₀) * ceFC c₁
      rw [setIntegral_congr_fun measurableSet_Icc hcongr_v, setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr_c, integral_const_mul,
      integral_ceFC_Icc_half_three_quarters]
  rw [hterm1, hterm2]
  ring

private lemma inner_informed_high {c₀ v₀ : ℝ} (hc₀ : c₀ ∈ Icc (1 / 2 : ℝ) (3 / 4))
    (hv₀ : v₀ ∈ Icc (2 : ℝ) 3) :
    (∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) = 1 / 3 := by
  have hp₀ : (c₀, v₀) ∈ ceSupport := ⟨⟨by linarith [hc₀.1], hc₀.2⟩, ⟨by linarith [hv₀.1], hv₀.2⟩⟩
  have hloss₀ : ceLossPair (c₀, v₀) = 0 := by
    have hge : (1 / 2 : ℝ) / 1 ≤ c₀ := by simpa using hc₀.1
    rw [ceLossPair_on_ceSupport hp₀, lossFraction_eq_zero_of_le hge, mul_zero]
  have hmeas₁ : Measurable (fun p₁ : ℝ × ℝ ↦ ceInformedPair ((c₀, v₀), p₁)) :=
    measurable_ceInformedPair.comp (measurable_const.prodMk measurable_id)
  have hbound₁ : ∀ p₁ ∈ ceSupport, ‖ceInformedPair ((c₀, v₀), p₁)‖ ≤ 3 := by
    intro p₁ hp₁
    unfold ceInformedPair
    split_ifs
    · exact norm_ceLossPair_le_three hp₀
    · exact norm_ceLossPair_le_three hp₁
  rw [integral_ceSingleMeasure_eq (integrable_ceSingleMeasure_of_bound hmeas₁ hbound₁)]
  have hv₀_nn : 0 ≤ v₀ := by linarith [hv₀.1]
  have hterm1 :
      (∫ c₁ in Ico (0 : ℝ) (1 / 2),
        ceFC c₁ * ∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) =
      1 / 3 := by
    have hcongr_c : EqOn
        (fun c₁ : ℝ ↦ ceFC c₁ *
          ∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
        (fun c₁ : ℝ ↦ (5 / 4 : ℝ) * (ceFC c₁ * lossFraction 1 (1 / 2) c₁))
        (Ico (0 : ℝ) (1 / 2)) := by
      intro c₁ hc₁
      have hcongr_v : EqOn (fun v₁ : ℝ ↦ 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)))
          (fun v₁ : ℝ ↦ lossFraction 1 (1 / 2) c₁ * (2 * v₁)) (Icc (1 : ℝ) (3 / 2)) := by
        intro v₁ hv₁
        have hv₁_nn : 0 ≤ v₁ := by linarith [hv₁.1]
        have hnot : ¬ max (0 : ℝ) v₀ ≤ max 0 v₁ := by
          rw [max_eq_right hv₀_nn, max_eq_right hv₁_nn]
          linarith [hv₁.2, hv₀.1]
        have hp₁ : (c₁, v₁) ∈ ceSupport :=
          ⟨⟨hc₁.1, by linarith [hc₁.2]⟩, ⟨hv₁.1, by linarith [hv₁.2]⟩⟩
        change 2 * ceInformedPair ((c₀, v₀), (c₁, v₁)) = lossFraction 1 (1 / 2) c₁ * (2 * v₁)
        rw [ceInformedPair, ite_eq_right hnot, ceLossPair_on_ceSupport hp₁]
        ring
      change ceFC c₁ * (∫ v₁ in Icc (1 : ℝ) (3 / 2), 2 * ceInformedPair ((c₀, v₀), (c₁, v₁))) =
        (5 / 4 : ℝ) * (ceFC c₁ * lossFraction 1 (1 / 2) c₁)
      rw [setIntegral_congr_fun measurableSet_Icc hcongr_v, integral_const_mul,
        integral_two_mul_id_Icc (by norm_num)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr_c, integral_const_mul,
      integral_ceFC_mul_lossFraction_Ico_half]
    norm_num
  have hterm2 :
      (∫ c₁ in Icc (1 / 2 : ℝ) (3 / 4),
        ceFC c₁ * ∫ v₁ in Icc (2 : ℝ) 3, ceInformedPair ((c₀, v₀), (c₁, v₁))) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun c₁ hc₁ ↦ ?_
    have hcongr_v : EqOn (fun v₁ : ℝ ↦ ceInformedPair ((c₀, v₀), (c₁, v₁)))
        (fun _ ↦ 0) (Icc (2 : ℝ) 3) := by
      intro v₁ hv₁
      have hp₁ : (c₁, v₁) ∈ ceSupport :=
        ⟨⟨by linarith [hc₁.1], hc₁.2⟩, ⟨by linarith [hv₁.1], hv₁.2⟩⟩
      have hge₁ : (1 / 2 : ℝ) / 1 ≤ c₁ := by simpa using hc₁.1
      have hloss₁ : ceLossPair (c₁, v₁) = 0 := by
        rw [ceLossPair_on_ceSupport hp₁, lossFraction_eq_zero_of_le hge₁, mul_zero]
      change ceInformedPair ((c₀, v₀), (c₁, v₁)) = 0
      unfold ceInformedPair
      split_ifs <;> simp [hloss₀, hloss₁]
    change ceFC c₁ * (∫ v₁ in Icc (2 : ℝ) 3, ceInformedPair ((c₀, v₀), (c₁, v₁))) = 0
    rw [setIntegral_congr_fun measurableSet_Icc hcongr_v, integral_zero, mul_zero]
  rw [hterm1, hterm2, add_zero]

private lemma integral_outer_poly_low (q : ℝ) :
    (∫ v in Icc (1 : ℝ) (3 / 2),
      2 * ((4 / 15 : ℝ) * (v ^ 2 - 1) + q * ((13 / 5 : ℝ) * v - (8 / 5 : ℝ) * v ^ 2))) =
      7 / 45 + (43 / 60 : ℝ) * q := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let G : ℝ → ℝ := fun v ↦
    (8 / 15 : ℝ) * (v ^ 3 / 3 - v) + q * ((13 / 5 : ℝ) * v ^ 2 - (16 / 15 : ℝ) * v ^ 3)
  have hderiv : ∀ v : ℝ, HasDerivAt G
      (2 * ((4 / 15 : ℝ) * (v ^ 2 - 1) + q * ((13 / 5 : ℝ) * v - (8 / 5 : ℝ) * v ^ 2))) v := by
    intro v
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * v ^ 2) v := by
      simpa using hasDerivAt_pow 3 v
    have hA : HasDerivAt (fun x : ℝ ↦ (8 / 15 : ℝ) * (x ^ 3 / 3 - x))
        ((8 / 15 : ℝ) * (3 * v ^ 2 / 3 - 1)) v :=
      ((hp3.div_const (3 : ℝ)).sub (hasDerivAt_id v)).const_mul (8 / 15 : ℝ)
    have hB : HasDerivAt (fun x : ℝ ↦ q * ((13 / 5 : ℝ) * x ^ 2 - (16 / 15 : ℝ) * x ^ 3))
        (q * ((13 / 5 : ℝ) * (2 * v) - (16 / 15 : ℝ) * (3 * v ^ 2))) v :=
      ((hp2.const_mul (13 / 5 : ℝ)).sub (hp3.const_mul (16 / 15 : ℝ))).const_mul q
    convert hA.add hB using 1
    ring
  have hcont : Continuous
      (fun v : ℝ ↦
        2 * ((4 / 15 : ℝ) * (v ^ 2 - 1) + q * ((13 / 5 : ℝ) * v - (8 / 5 : ℝ) * v ^ 2))) :=
    continuous_const.mul
      ((continuous_const.mul ((continuous_pow 2).sub continuous_const)).add
        (continuous_const.mul
          ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2)))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
    (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  ring

/-- Expected maintenance-induced revenue loss under the grid-informed strategy equals
$86 / 225$. -/
theorem ce_expected_loss_informed :
    ∫ ω, maintenanceLoss 1 (1 / 2)
      (ceC (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)
      (ceK (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω) ∂ceProb =
      86 / 225 := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ × ℝ)) ceProb
      (ceSingleMeasure.prod ceSingleMeasure) := by
    rw [ceProb_def]
    exact measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ceSingleMeasure)
  have heq : (fun ω ↦
      maintenanceLoss 1 (1 / 2)
        (ceC (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)
        (ceK (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)) =
      fun ω ↦ ceInformedPair (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ × ℝ) ω) := by
    ext ω
    rw [minRevenueDay_fin_two]
    simp only [dailyRevenue_ceC_ceK, MeasurableEquiv.piFinTwo_apply, ceInformedPair]
    split_ifs <;>
      rw [maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num),
        dailyRevenue_ceC_ceK, ceC_def, ceLossPair]
  rw [heq, hmp.integral_comp' ceInformedPair,
    integral_prod _ integrable_ceInformedPair_prod,
    integral_ceSingleMeasure_eq integrable_ceInformedPair_prod.integral_prod_left]
  have hterm1 :
      (∫ c₀ in Ico (0 : ℝ) (1 / 2), ceFC c₀ *
        ∫ v₀ in Icc (1 : ℝ) (3 / 2), 2 * ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) =
      71 / 225 := by
    have hcongr_c : EqOn
        (fun c₀ : ℝ ↦ ceFC c₀ *
          ∫ v₀ in Icc (1 : ℝ) (3 / 2), 2 * ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure)
        (fun c₀ : ℝ ↦ (7 / 45 : ℝ) * ceFC c₀ +
          (43 / 60 : ℝ) * (ceFC c₀ * lossFraction 1 (1 / 2) c₀))
        (Ico (0 : ℝ) (1 / 2)) := by
      intro c₀ hc₀
      have hcongr_v : EqOn
          (fun v₀ : ℝ ↦ 2 * ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure)
          (fun v₀ : ℝ ↦ 2 * ((4 / 15 : ℝ) * (v₀ ^ 2 - 1) +
            lossFraction 1 (1 / 2) c₀ * ((13 / 5 : ℝ) * v₀ - (8 / 5 : ℝ) * v₀ ^ 2)))
          (Icc (1 : ℝ) (3 / 2)) := fun v₀ hv₀ ↦ by
        change 2 * (∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) = _
        rw [inner_informed_low hc₀ hv₀]
      change ceFC c₀ *
        (∫ v₀ in Icc (1 : ℝ) (3 / 2), 2 * ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) = _
      rw [setIntegral_congr_fun measurableSet_Icc hcongr_v, integral_outer_poly_low]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr_c,
      integral_add (integrable_ceFC.integrableOn.const_mul _)
        (integrableOn_ceFC_mul_lossFraction_Ico_half.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_ceFC_Ico_half, integral_ceFC_mul_lossFraction_Ico_half]
    norm_num
  have hterm2 :
      (∫ c₀ in Icc (1 / 2 : ℝ) (3 / 4), ceFC c₀ *
        ∫ v₀ in Icc (2 : ℝ) 3, ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) =
      1 / 15 := by
    have hcongr_c : EqOn
        (fun c₀ : ℝ ↦ ceFC c₀ *
          ∫ v₀ in Icc (2 : ℝ) 3, ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure)
        (fun c₀ : ℝ ↦ (1 / 3 : ℝ) * ceFC c₀)
        (Icc (1 / 2 : ℝ) (3 / 4)) := by
      intro c₀ hc₀
      have hcongr_v : EqOn
          (fun v₀ : ℝ ↦ ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure)
          (fun _ ↦ (1 / 3 : ℝ)) (Icc (2 : ℝ) 3) := fun v₀ hv₀ ↦ inner_informed_high hc₀ hv₀
      change ceFC c₀ *
        (∫ v₀ in Icc (2 : ℝ) 3, ∫ p₁, ceInformedPair ((c₀, v₀), p₁) ∂ceSingleMeasure) = _
      rw [setIntegral_congr_fun measurableSet_Icc hcongr_v, setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr_c, integral_const_mul,
      integral_ceFC_Icc_half_three_quarters]
    norm_num
  rw [hterm1, hterm2]
  norm_num

/-- Strict inequality $\mathbb{E}[\Delta V^{\mathrm{B}}] < \mathbb{E}[\Delta V^{\mathrm{I}}]$ in
the counterexample model. -/
theorem ce_expected_loss_blind_lt_informed :
    ∫ ω, maintenanceLoss 1 (1 / 2) (ceC 0 ω) (ceK 0 ω) ∂ceProb <
      ∫ ω, maintenanceLoss 1 (1 / 2)
        (ceC (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω)
        (ceK (minRevenueDay (fun d ↦ dailyRevenue 1 (ceC d ω) (ceK d ω))) ω) ∂ceProb := by
  rw [ce_expected_loss_blind, ce_expected_loss_informed]
  norm_num

/-- Counterexample to support-restricted likelihood-ratio monotonicity: there exist a
probability space, i.i.d. daily curtailment-price pairs $\{(C_d, K_d)\}_{d \in \mathrm{Fin}\,2}$
satisfying all standing model assumptions and `HasBivariatePDF` with genuine marginal and
conditional densities $f_C$ and $f_{V \mid C}$, such that $v \mapsto f_{V \mid C}(v \mid c_2) /
f_{V \mid C}(v \mid c_1)$ is nonincreasing on both $\{v \mid 0 < f_{V \mid C}(v \mid c_1)\}$ and
its closure for all $c_1 \le c_2$, yet the grid-informed strategy incurs strictly larger expected
maintenance-induced revenue loss than the grid-blind strategy. -/
theorem not_expected_loss_informed_le_blind_of_support_ratio :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C K : Fin 2 → Ω → ℝ) (fC : ℝ → ℝ) (fVC : ℝ → ℝ → ℝ),
      (∀ d ω, C d ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ d ω, 0 ≤ K d ω) ∧
      iIndepFun (fun d ω ↦ (C d ω, K d ω)) P ∧
      (∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P) ∧
      (∀ d, HasBivariatePDF (C d) (fun ω ↦ dailyRevenue 1 (C d ω) (K d ω)) P
        (jointDensity fC fVC)) ∧
      (∀ c, 0 ≤ fC c) ∧
      (∀ c ∉ Icc (0 : ℝ) 1, fC c = 0) ∧
      (∫ c, fC c = 1) ∧
      (∀ c v, 0 ≤ fVC v c) ∧
      (∀ c, ∫ v, fVC v c = 1) ∧
      (∀ d, Integrable (K d) P) ∧
      (∀ d, Integrable (fun ω ↦ dailyRevenue 1 (C d ω) (K d ω)) P) ∧
      (∀ d, Integrable (fun ω ↦ maintenanceLoss 1 (1 / 2) (C d ω) (K d ω)) P) ∧
      (∀ ⦃c₁ c₂ : ℝ⦄, c₁ ≤ c₂ →
        AntitoneOn (fun v ↦ fVC v c₂ / fVC v c₁) {v | 0 < fVC v c₁}) ∧
      (∀ ⦃c₁ c₂ : ℝ⦄, c₁ ≤ c₂ →
        AntitoneOn (fun v ↦ fVC v c₂ / fVC v c₁) (closure {v | 0 < fVC v c₁})) ∧
      ∫ ω, maintenanceLoss 1 (1 / 2) (C 0 ω) (K 0 ω) ∂P <
        ∫ ω, maintenanceLoss 1 (1 / 2)
          (C (minRevenueDay (fun d ↦ dailyRevenue 1 (C d ω) (K d ω))) ω)
          (K (minRevenueDay (fun d ↦ dailyRevenue 1 (C d ω) (K d ω))) ω) ∂P :=
  ⟨Fin 2 → ℝ × ℝ, inferInstance, ceProb, inferInstance, ceC, ceK, ceFC, ceFVC,
    ceC_mem_Icc, ceK_nonneg, iIndepFun_ceC_ceK, identDistrib_ceC_ceK,
    hasBivariatePDF_ceC_dailyRevenue, ceFC_nonneg, fun _ hc ↦ ceFC_eq_zero_of_notMem_Icc hc,
    integral_ceFC, ceFVC_nonneg, integral_ceFVC, integrable_ceK, integrable_ce_dailyRevenue,
    integrable_ce_maintenanceLoss, fun _ _ hc ↦ antitoneOn_div_ceFVC_support hc,
    fun _ _ hc ↦ antitoneOn_div_ceFVC_closure_support hc, ce_expected_loss_blind_lt_informed⟩

end Papers.arxiv_2610_28167
