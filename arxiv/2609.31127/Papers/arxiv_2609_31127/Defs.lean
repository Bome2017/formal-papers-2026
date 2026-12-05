module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Core Definitions and Elementary API for Conservative Tail-Index Estimation

Defines the mathematical objects, estimators, asymptotic regimes, regular-variation conditions,
rate functions, and conservativeness guarantees from Martijn Gösgens, Bart P. G. van Parys, and
Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation*
(`arXiv:2609.31127`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `tailQuantile`, `rvLaw`, `IsTailQuantileClass`, `IsIntermediateSeq`: tail quantile function,
  regularly varying law $U(e^E)$, the class $\mathcal{RV}'_\gamma$, and intermediate sequences
  $n \gg k \gg 1$.
* `recipEstimator`, `recipEstimatorEReal`, `decOrderStatFin`, `decOrderStat`, `topOrderStats`,
  `hillStatFin`, `hillStat`, `hillStat_eq_hillEstimator`, `rescaledHillEstimator`: decreasing
  order statistics, the Hill statistic and its bridge to `ProbabilityTheory.hillEstimator`, and
  the rescaled Hill estimator.
* `secondOrderKernel`, `qRho`, `IsSignedRegularlyVarying`, `SatisfiesSecondOrderCond`: second-order
  regular variation conditions.
* `IsConservativeAtRate`, `AchievesDecayRate`, `IsUniformlyConservativeAtRate`,
  `IsConservativeAtRateOnSOC`: conservative tail-index estimation criteria.
* `rateFun`, `potterRate`, `IsScaleInvariant`, `IsNormalizedRegularlyVarying`,
  `biasCorrectedHillStat`, `rescaledBiasCorrectedHillEstimator`, `nonScaleInvariantEstimator`,
  `pickandsStat`, `rescaledPickandsEstimator`: rate function, Potter rate, scale invariance,
  normalized regular variation, bias-corrected Hill, non-scale-invariant, and Pickands estimators.

## Source correspondence

Corresponds to `body.tex` (`\label{def:rescaled-hill}`,
`\label{def:soc}`, `\label{eq:soc}`, `\label{def:conservative}`, `\label{eq:conservative-single}`,
`\label{eq:rate-function}`, `\label{lem:potter-rewritten}`, `\label{def:scale-invariant}`,
`\label{def:nrv}`, `\label{eq:non-scale-invariant}`, `\label{eq:bias-corrected-hill}`) and
`appendix.tex` (`\label{eq:pickands}`, `\label{thm:pickands}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Tail Quantile, Regularly Varying Laws, and Intermediate Sequences -/

/-- Tail quantile function $U(t) := \inf\{u : F(u) \ge 1 - 1/t\}$ for $t > 1$, defined directly via
`MeasureTheory.Measure.quantile`. -/
def tailQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (1 - t⁻¹)

lemma tailQuantile_def (μ : Measure ℝ) (t : ℝ) :
    tailQuantile μ t = μ.quantile (1 - t⁻¹) := (rfl)

lemma measurable_tailQuantile (μ : Measure ℝ) : Measurable (tailQuantile μ) := by
  rw [show tailQuantile μ = fun t ↦ μ.quantile (1 - t⁻¹) from funext (tailQuantile_def μ)]
  exact (μ.measurable_quantile).comp (measurable_const.sub measurable_id.inv)

/-- Law of $U(e^E)$ for $E \sim \mathrm{Exp}(1)$, matching $X \sim \mathrm{RV}(U)$. -/
def rvLaw (U : ℝ → ℝ) : Measure ℝ :=
  (expMeasure 1).map (fun e ↦ U (Real.exp e))

lemma rvLaw_def (U : ℝ → ℝ) :
    rvLaw U = (expMeasure 1).map (fun e ↦ U (Real.exp e)) := (rfl)

lemma isProbabilityMeasure_rvLaw {U : ℝ → ℝ} (hU : Measurable U) :
    IsProbabilityMeasure (rvLaw U) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [rvLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (hU.comp Real.measurable_exp).aemeasurable).mpr
    inferInstance

/-- The class $\mathcal{RV}'_\gamma$ of positive, nondecreasing, left-continuous regularly varying
functions on $(1, \infty)$ with exponent $\gamma$. -/
def IsTailQuantileClass (U : ℝ → ℝ) (γ : ℝ) : Prop :=
  (∀ t > (1 : ℝ), 0 < U t) ∧ MonotoneOn U (Set.Ioi 1) ∧
    (∀ t > (1 : ℝ), ContinuousWithinAt U (Set.Iio t) t) ∧
    Asymptotics.IsRegularlyVarying U γ

lemma isTailQuantileClass_def (U : ℝ → ℝ) (γ : ℝ) :
    IsTailQuantileClass U γ =
      ((∀ t > (1 : ℝ), 0 < U t) ∧ MonotoneOn U (Set.Ioi 1) ∧
        (∀ t > (1 : ℝ), ContinuousWithinAt U (Set.Iio t) t) ∧
        Asymptotics.IsRegularlyVarying U γ) := (rfl)

@[simp]
lemma isTailQuantileClass_iff {U : ℝ → ℝ} {γ : ℝ} :
    IsTailQuantileClass U γ ↔
      (∀ t > (1 : ℝ), 0 < U t) ∧ MonotoneOn U (Set.Ioi 1) ∧
        (∀ t > (1 : ℝ), ContinuousWithinAt U (Set.Iio t) t) ∧
        Asymptotics.IsRegularlyVarying U γ := by
  rw [isTailQuantileClass_def]

lemma IsTailQuantileClass.pos {U : ℝ → ℝ} {γ : ℝ} (hU : IsTailQuantileClass U γ)
    {t : ℝ} (ht : 1 < t) : 0 < U t :=
  (isTailQuantileClass_iff.mp hU).1 t ht

lemma IsTailQuantileClass.monotoneOn {U : ℝ → ℝ} {γ : ℝ} (hU : IsTailQuantileClass U γ) :
    MonotoneOn U (Set.Ioi 1) :=
  (isTailQuantileClass_iff.mp hU).2.1

lemma IsTailQuantileClass.continuousWithinAt {U : ℝ → ℝ} {γ : ℝ}
    (hU : IsTailQuantileClass U γ) {t : ℝ} (ht : 1 < t) :
    ContinuousWithinAt U (Set.Iio t) t :=
  (isTailQuantileClass_iff.mp hU).2.2.1 t ht

lemma IsTailQuantileClass.isRegularlyVarying {U : ℝ → ℝ} {γ : ℝ} (hU : IsTailQuantileClass U γ) :
    Asymptotics.IsRegularlyVarying U γ :=
  (isTailQuantileClass_iff.mp hU).2.2.2

lemma measurable_of_monotoneOn_Ioi {U : ℝ → ℝ} (hmono : MonotoneOn U (Set.Ioi (1 : ℝ))) :
    Measurable (fun t : ℝ ↦ if 1 < t then U t else 0) := by
  have hmem : ∀ a : ℝ, MeasurableSet {t : ℝ | 1 < t ∧ U t ≤ a} := fun a ↦ by
    have hI : OrdConnected (Set.Ioi (1 : ℝ) ∩ {t | U t ≤ a}) :=
      ⟨fun x hx y hy z hz ↦ ⟨lt_of_lt_of_le hx.1 hz.1, (hmono (lt_of_lt_of_le hx.1 hz.1)
        hy.1 hz.2).trans hy.2⟩⟩
    simpa [Set.inter_def] using hI.measurableSet
  apply measurable_of_Iic
  intro a
  by_cases ha : 0 ≤ a
  · have heq : (fun t : ℝ ↦ if 1 < t then U t else 0) ⁻¹' Set.Iic a =
        Set.Iic 1 ∪ {t : ℝ | 1 < t ∧ U t ≤ a} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq]
      split_ifs with h
      · exact ⟨fun hu ↦ Or.inr ⟨h, hu⟩, fun ho ↦ ho.elim (fun h1 ↦ (not_le.mpr h h1).elim)
          And.right⟩
      · exact ⟨fun _ ↦ Or.inl (le_of_not_gt h), fun _ ↦ ha⟩
    rw [heq]
    exact measurableSet_Iic.union (hmem a)
  · have heq : (fun t : ℝ ↦ if 1 < t then U t else 0) ⁻¹' Set.Iic a =
        {t : ℝ | 1 < t ∧ U t ≤ a} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      split_ifs with h
      · exact ⟨fun hu ↦ ⟨h, hu⟩, And.right⟩
      · exact ⟨fun h0 ↦ (ha h0).elim, fun ht ↦ (h ht.1).elim⟩
    rw [heq]
    exact hmem a

/-- Auxiliary measurable surrogate agreeing with `U` on `(1, ∞)`. -/
def tailRestrict (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 1 < t then U t else 0

lemma tailRestrict_def (U : ℝ → ℝ) (t : ℝ) :
    tailRestrict U t = if 1 < t then U t else 0 := (rfl)

lemma measurable_tailRestrict {U : ℝ → ℝ} (hmono : MonotoneOn U (Set.Ioi (1 : ℝ))) :
    Measurable (tailRestrict U) := by
  rw [show tailRestrict U = fun t ↦ if 1 < t then U t else 0 from funext (tailRestrict_def U)]
  exact measurable_of_monotoneOn_Ioi hmono

lemma rvLaw_congr_tailRestrict (U : ℝ → ℝ) :
    rvLaw U = (expMeasure 1).map (fun e ↦ tailRestrict U (Real.exp e)) := by
  rw [rvLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_expMeasure 1] with e he
  have hexp : 1 < Real.exp e := Real.one_lt_exp_iff.mpr he
  simp [tailRestrict_def, hexp]

lemma isProbabilityMeasure_rvLaw_of_monotoneOn {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi (1 : ℝ))) :
    IsProbabilityMeasure (rvLaw U) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [rvLaw_congr_tailRestrict]
  have hm : Measurable (fun e ↦ tailRestrict U (Real.exp e)) :=
    (measurable_tailRestrict hmono).comp Real.measurable_exp
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Intermediate sequence $k = k_n$ satisfying $k_n \to \infty$ and $k_n / n \to 0$. -/
def IsIntermediateSeq (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)

lemma isIntermediateSeq_def (k : ℕ → ℕ) :
    IsIntermediateSeq k =
      (Tendsto k atTop atTop ∧ Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) := (rfl)

@[simp]
lemma isIntermediateSeq_iff {k : ℕ → ℕ} :
    IsIntermediateSeq k ↔
      Tendsto k atTop atTop ∧ Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [isIntermediateSeq_def]

lemma IsIntermediateSeq.eventually_le {k : ℕ → ℕ} (hk : IsIntermediateSeq k) (m : ℕ) :
    ∀ᶠ n in atTop, m ≤ k n :=
  (isIntermediateSeq_iff.mp hk).1.eventually (eventually_ge_atTop m)

lemma IsIntermediateSeq.eventually_lt {k : ℕ → ℕ} (hk : IsIntermediateSeq k) :
    ∀ᶠ n in atTop, k n < n := by
  have hk' := isIntermediateSeq_iff.mp hk
  have h1 : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (k n : ℝ) / (n : ℝ) < 1 :=
    (eventually_gt_atTop 0).and (hk'.2.eventually (Iio_mem_nhds zero_lt_one))
  filter_upwards [h1] with n ⟨hn0, hlt⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  exact_mod_cast (div_lt_one hnR).mp hlt

lemma IsIntermediateSeq.tendsto_div_atTop {k : ℕ → ℕ} (hk : IsIntermediateSeq k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
  have hk' := isIntermediateSeq_iff.mp hk
  have hpos : ∀ᶠ n in atTop, 0 < (k n : ℝ) / (n : ℝ) := by
    filter_upwards [hk.eventually_le 1, eventually_gt_atTop 0] with n hk1 hn0
    exact div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hn0)
  have hinv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk'.2 hpos)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  simp [Function.comp_apply, inv_div]

/-! ### 2. Reciprocal Convention, Order Statistics, and Estimators -/

/-- Convention $c/T := +\infty$ on $\{T \le 0\}$ for reciprocal estimators (`body.tex` L46). -/
def recipEstimator (c T : ℝ) : ℝ≥0∞ :=
  if T ≤ 0 then ⊤ else ENNReal.ofReal (c / T)

lemma recipEstimator_def (c T : ℝ) :
    recipEstimator c T = if T ≤ 0 then ⊤ else ENNReal.ofReal (c / T) := (rfl)

lemma measurable_recipEstimator (c : ℝ) : Measurable (recipEstimator c) := by
  rw [show recipEstimator c = fun T ↦ if T ≤ 0 then ⊤ else ENNReal.ofReal (c / T)
    from funext (recipEstimator_def c)]
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)

lemma ofReal_lt_recipEstimator_iff {c α T : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ENNReal.ofReal α < recipEstimator c T ↔ α * T < c := by
  rw [recipEstimator_def]
  split_ifs with hT
  · refine ⟨fun _ ↦ (mul_nonpos_of_nonneg_of_nonpos hα.le hT).trans_lt hc,
      fun _ ↦ ENNReal.ofReal_lt_top⟩
  · have hTpos : 0 < T := lt_of_not_ge hT
    rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hc hTpos), lt_div_iff₀ hTpos]

/-- Extended-real reciprocal convention $c / T$ with $c / T := +\infty$ on $\{T \le 0\}$ and
$c / {+\infty} := 0$. -/
def recipEstimatorEReal (c : ℝ) (T : EReal) : ℝ≥0∞ :=
  if T ≤ 0 then ⊤ else if T = ⊤ then 0 else ENNReal.ofReal (c / T.toReal)

lemma recipEstimatorEReal_def (c : ℝ) (T : EReal) :
    recipEstimatorEReal c T =
      if T ≤ 0 then ⊤ else if T = ⊤ then 0 else ENNReal.ofReal (c / T.toReal) := (rfl)

lemma ofReal_lt_recipEstimatorEReal_iff {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (T : EReal) :
    ENNReal.ofReal α < recipEstimatorEReal c T ↔ T < ((c / α : ℝ) : EReal) := by
  rw [recipEstimatorEReal_def]
  split_ifs with hT0 hTtop
  · exact ⟨fun _ ↦ hT0.trans_lt (EReal.coe_pos.mpr (div_pos hc hα)),
      fun _ ↦ ENNReal.ofReal_lt_top⟩
  · subst hTtop
    simp only [not_lt_zero, false_iff]
    exact fun h ↦ absurd h (EReal.coe_lt_top _).not_gt
  · have hpos : (0 : EReal) < T := lt_of_not_ge hT0
    have hbot : T ≠ ⊥ := ne_of_gt (bot_lt_of_lt hpos)
    have hTcoe : (T.toReal : EReal) = T := EReal.coe_toReal hTtop hbot
    have hTr_pos : 0 < T.toReal := by
      rw [← hTcoe] at hpos
      exact EReal.coe_pos.mp hpos
    rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hc hTr_pos), lt_div_iff₀ hTr_pos,
      ← lt_div_iff₀' hα, ← EReal.coe_lt_coe_iff, hTcoe]

/-- The `i`-th **largest** order statistic $x_{i,n}$ ($1 \le i \le n$) of a tuple `x : Fin n → ℝ`,
defined directly on `TauCeti.orderStatistic`. -/
def decOrderStatFin {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ n then TauCeti.orderStatistic ⟨n - i, by omega⟩ x else 0

lemma decOrderStatFin_def {n : ℕ} (x : Fin n → ℝ) (i : ℕ) :
    decOrderStatFin x i =
      if h : 1 ≤ i ∧ i ≤ n then TauCeti.orderStatistic ⟨n - i, by omega⟩ x else 0 := (rfl)

lemma decOrderStatFin_of_mem {n i : ℕ} (x : Fin n → ℝ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    decOrderStatFin x i = TauCeti.orderStatistic ⟨n - i, by omega⟩ x := by
  rw [decOrderStatFin_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hi1, hin⟩ h

lemma measurable_decOrderStatFin (n i : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ decOrderStatFin x i) := by
  simp_rw [decOrderStatFin_def]
  by_cases h : 1 ≤ i ∧ i ≤ n
  · split_ifs
    exact TauCeti.measurable_orderStatistic ⟨n - i, by omega⟩
  · split_ifs
    exact measurable_const

lemma decOrderStatFin_antitone {n i j : ℕ} (x : Fin n → ℝ) (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hjn : j ≤ n) :
    decOrderStatFin x j ≤ decOrderStatFin x i := by
  rw [decOrderStatFin_of_mem x hi1 (hij.trans hjn), decOrderStatFin_of_mem x (hi1.trans hij) hjn,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (by simp only [Fin.le_def]; omega)

lemma decOrderStatFin_comp_of_monotoneOn {n i : ℕ} {s : Set ℝ} {x : Fin n → ℝ} (f : ℝ → ℝ)
    (hf : MonotoneOn f s) (hx : ∀ r, x r ∈ s) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    decOrderStatFin (fun r ↦ f (x r)) i = f (decOrderStatFin x i) := by
  rw [decOrderStatFin_of_mem _ hi1 hin, decOrderStatFin_of_mem _ hi1 hin]
  exact TauCeti.orderStatistic_comp_of_monotoneOn f hf hx ⟨n - i, by omega⟩

lemma decOrderStatFin_smul {n i : ℕ} (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    decOrderStatFin (fun r ↦ c * x r) i = c * decOrderStatFin x i :=
  decOrderStatFin_comp_of_monotoneOn (c * ·)
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hc) (fun _ ↦ Set.mem_univ _) hi1 hin

/-- The `i`-th largest order statistic $X_{i,n}$ of a sequence of random variables `X`. -/
def decOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  decOrderStatFin (fun j : Fin n ↦ X j ω) i

lemma decOrderStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :
    decOrderStat X n i ω = decOrderStatFin (fun j : Fin n ↦ X j ω) i := (rfl)

/-- The `k`-th smallest order statistic ($1 \le k \le n$) of `x : ℕ → ℝ`. -/
def seqOrderStatistic (x : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if _ : 1 ≤ k ∧ k ≤ n then
    TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun j : Fin n ↦ x j)
  else 0

private lemma seqOrderStatistic_of_mem (x : ℕ → ℝ) {n k : ℕ} (hk : 1 ≤ k ∧ k ≤ n) :
    seqOrderStatistic x n k =
      TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun j : Fin n ↦ x j) := by
  rw [seqOrderStatistic, dite_eq_left hk]

lemma decOrderStat_eq_seqOrderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) (ω : Ω) :
    decOrderStat X n i ω = seqOrderStatistic (fun j ↦ X j ω) n (n + 1 - i) := by
  rw [decOrderStat_def, decOrderStatFin_of_mem _ hi1 hin,
    seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩]
  congr 1
  ext
  simp only
  omega

/-- Top `k` decreasing order statistics $x_{1:k,n} = (x_{1,n}, \dots, x_{k,n})$. -/
def topOrderStats {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun i ↦ decOrderStatFin x (i.1 + 1)

lemma topOrderStats_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    topOrderStats k x = fun i ↦ decOrderStatFin x (i.1 + 1) := (rfl)

lemma measurable_topOrderStats (n k : ℕ) :
    Measurable (topOrderStats (n := n) k) := by
  rw [show topOrderStats (n := n) k = fun x i ↦ decOrderStatFin x (i.1 + 1)
    from funext (topOrderStats_def k)]
  exact measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)

/-- Hill statistic $H_{k,n} := \frac{1}{k}\sum_{i=1}^k \log(x_{i,n} / x_{k,n})$ on `Fin n → ℝ`. -/
def hillStatFin {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (decOrderStatFin x i / decOrderStatFin x k)

lemma hillStatFin_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    hillStatFin k x =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (decOrderStatFin x i / decOrderStatFin x k) :=
  (rfl)

lemma measurable_hillStatFin (n k : ℕ) : Measurable (hillStatFin (n := n) k) := by
  rw [show hillStatFin (n := n) k = fun x ↦
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (decOrderStatFin x i / decOrderStatFin x k)
    from funext (hillStatFin_def k)]
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 k) fun i _ ↦ ?_)
  exact Real.measurable_log.comp
    ((measurable_decOrderStatFin n i).div (measurable_decOrderStatFin n k))

/-- Random-variable form of the Hill statistic $H_{k,n}$. -/
def hillStat {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  hillStatFin k (fun j : Fin n ↦ X j ω)

lemma hillStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    hillStat X n k ω = hillStatFin k (fun j : Fin n ↦ X j ω) := (rfl)

/-- Bridge from `hillStat` to `PaperLib`'s `ProbabilityTheory.hillEstimator`: when `1 < k ≤ n`
and observations are positive, `hillStat X n k ω = ((k - 1) / k) * hillEstimator X n (k - 1) ω`. -/
theorem hillStat_eq_hillEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ} (hk1 : 1 < k)
    (hkn : k ≤ n) (ω : Ω) (hpos : ∀ j : Fin n, 0 < X j ω) :
    hillStat X n k ω =
      (((k : ℝ) - 1) / (k : ℝ)) * ProbabilityTheory.hillEstimator X n (k - 1) ω := by
  have hk0 : 0 < k := lt_trans zero_lt_one hk1
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hkm1R : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk1.ne')
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdec_pos : ∀ i, 1 ≤ i → i ≤ n → 0 < decOrderStat X n i ω := fun i hi1 hin ↦ by
    rw [decOrderStat_def, decOrderStatFin_of_mem _ hi1 hin, TauCeti.orderStatistic_def]
    exact hpos _
  have hxk_pos : 0 < decOrderStat X n k ω := hdec_pos k hk0 hkn
  have hthr_idx : (⟨n - (k - 1) - 1, by omega⟩ : Fin n) = ⟨n - k, by omega⟩ := by
    ext; dsimp only; omega
  have hthr_eq : thresholdOrderStat X n (k - 1) ω = decOrderStat X n k ω := by
    rw [thresholdOrderStat_eq_orderStatistic X (by omega), hthr_idx, decOrderStat_def,
      decOrderStatFin_of_mem _ hk0 hkn]
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 k, Real.log (decOrderStat X n i ω / decOrderStat X n k ω) =
        ∑ j : Fin (k - 1),
          Real.log (upperOrderStats X n (k - 1) ω j / thresholdOrderStat X n (k - 1) ω) := by
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      div_self hxk_pos.ne', Real.log_one, zero_add]
    refine Finset.sum_bij (fun i hi ↦ ⟨(k - 1) - i, by
        simp only [Finset.mem_Icc] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j _ ↦ ?_)
      (fun i hi ↦ ?_)
    · simp only [Finset.mem_Icc] at hi₁ hi₂
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · refine ⟨(k - 1) - j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext; dsimp only; omega
    · simp only [Finset.mem_Icc] at hi
      have hidx : (⟨n - (k - 1) + ((k - 1) - i), by omega⟩ : Fin n) = ⟨n - i, by omega⟩ := by
        ext; dsimp only; omega
      rw [hthr_eq, upperOrderStats_eq_orderStatistic X (by omega) ω, hidx, decOrderStat_def,
        decOrderStatFin_of_mem _ hi.1 (hi.2.trans (by omega))]
  have hupper_eq :
      ∑ j : Fin (k - 1),
          Real.log (upperOrderStats X n (k - 1) ω j / thresholdOrderStat X n (k - 1) ω) =
        ∑ j : Fin (k - 1), Real.log (upperOrderStats X n (k - 1) ω j) -
          ((k - 1 : ℕ) : ℝ) * Real.log (thresholdOrderStat X n (k - 1) ω) := by
    have hlog : ∀ j : Fin (k - 1),
        Real.log (upperOrderStats X n (k - 1) ω j / thresholdOrderStat X n (k - 1) ω) =
          Real.log (upperOrderStats X n (k - 1) ω j) -
            Real.log (thresholdOrderStat X n (k - 1) ω) := fun j ↦ by
      have hu : 0 < upperOrderStats X n (k - 1) ω j := by
        rw [upperOrderStats_eq_orderStatistic X (by omega) ω, TauCeti.orderStatistic_def]
        exact hpos _
      rw [hthr_eq] at *
      exact Real.log_div hu.ne' hxk_pos.ne'
    simp_rw [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hillStat_def, hillStatFin_def]
  simp_rw [← decOrderStat_def]
  rw [hsum_eq, hupper_eq, ProbabilityTheory.hillEstimator_apply, hkm1_cast]
  field_simp [hkR, hkm1R]

/-- Rescaled Hill estimator $\hat\alpha^{(\theta)}_{k,n} = (1 - \theta)/H_{k,n}$
(`def:rescaled-hill`). -/
def rescaledHillEstimator (θ : ℝ) (k n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  recipEstimator (1 - θ) (hillStatFin k x)

lemma rescaledHillEstimator_def (θ : ℝ) (k n : ℕ) (x : Fin n → ℝ) :
    rescaledHillEstimator θ k n x = recipEstimator (1 - θ) (hillStatFin k x) := (rfl)

lemma measurable_rescaledHillEstimator (θ : ℝ) (k n : ℕ) :
    Measurable (rescaledHillEstimator θ k n) := by
  rw [show rescaledHillEstimator θ k n = fun x ↦ recipEstimator (1 - θ) (hillStatFin k x)
    from funext (rescaledHillEstimator_def θ k n)]
  exact (measurable_recipEstimator (1 - θ)).comp (measurable_hillStatFin n k)

/-! ### 3. Second-Order Regular Variation and Conservativeness -/

/-- Second-order kernel $\int_1^x u^{\rho - 1}\,du$ (`eq:soc`). -/
def secondOrderKernel (ρ x : ℝ) : ℝ :=
  if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ

lemma secondOrderKernel_def (ρ x : ℝ) :
    secondOrderKernel ρ x = if ρ = 0 then Real.log x else (x ^ ρ - 1) / ρ := (rfl)

@[simp]
lemma secondOrderKernel_zero (x : ℝ) : secondOrderKernel 0 x = Real.log x := by
  simp [secondOrderKernel_def]

lemma secondOrderKernel_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    secondOrderKernel ρ x = (x ^ ρ - 1) / ρ := by
  simp [secondOrderKernel_def, hρ]

/-- Exponentially parametrized second-order kernel $q_\rho(y) = \int_1^{e^y} u^{\rho-1}\,du$. -/
def qRho (ρ y : ℝ) : ℝ :=
  secondOrderKernel ρ (Real.exp y)

lemma qRho_def (ρ y : ℝ) : qRho ρ y = secondOrderKernel ρ (Real.exp y) := (rfl)

lemma qRho_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (y : ℝ) :
    qRho ρ y = (Real.exp (ρ * y) - 1) / ρ := by
  rw [qRho_def, secondOrderKernel_of_ne_zero hρ, ← Real.exp_mul, mul_comm]

/-- Signed regular variation $A \in \mathcal{RV}_\rho$: eventually nonzero with
$A(tx)/A(t) \to x^\rho$ for all $x > 0$ (`body.tex` L16–20, L61). -/
def IsSignedRegularlyVarying (A : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (∀ᶠ t in atTop, A t ≠ 0) ∧ ∀ x > (0 : ℝ), Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ))

lemma isSignedRegularlyVarying_def (A : ℝ → ℝ) (ρ : ℝ) :
    IsSignedRegularlyVarying A ρ =
      ((∀ᶠ t in atTop, A t ≠ 0) ∧
        ∀ x > (0 : ℝ), Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ))) := (rfl)

/-- Second-order condition $U \in 2\mathcal{RV}_{1/\alpha, A}$ (`def:soc`, `eq:soc`). -/
def SatisfiesSecondOrderCond (U : ℝ → ℝ) (α : ℝ) (A : ℝ → ℝ) (ρ : ℝ) : Prop :=
  0 < α ∧ ρ ≤ 0 ∧ (∀ t > (1 : ℝ), 0 < U t) ∧ MonotoneOn U (Set.Ioi 1) ∧
    IsSignedRegularlyVarying A ρ ∧ Tendsto A atTop (𝓝 0) ∧
    ∀ x > (0 : ℝ),
      Tendsto (fun t ↦ (U (t * x) / U t - x ^ (1 / α)) / A t) atTop
        (𝓝 (x ^ (1 / α) * secondOrderKernel ρ x))

lemma satisfiesSecondOrderCond_def (U : ℝ → ℝ) (α : ℝ) (A : ℝ → ℝ) (ρ : ℝ) :
    SatisfiesSecondOrderCond U α A ρ =
      (0 < α ∧ ρ ≤ 0 ∧ (∀ t > (1 : ℝ), 0 < U t) ∧ MonotoneOn U (Set.Ioi 1) ∧
        IsSignedRegularlyVarying A ρ ∧ Tendsto A atTop (𝓝 0) ∧
        ∀ x > (0 : ℝ),
          Tendsto (fun t ↦ (U (t * x) / U t - x ^ (1 / α)) / A t) atTop
            (𝓝 (x ^ (1 / α) * secondOrderKernel ρ x))) := (rfl)

/-- Conservative estimator with decay rate at least $\lambda_n$ over all regularly varying
distributions (`def:conservative`, `eq:conservative-single`). -/
def IsConservativeAtRate (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ) : Prop :=
  (∀ n, Measurable (αhat n)) ∧
    Tendsto lam atTop atTop ∧
    ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
      (1 : EReal) ≤
        Filter.liminf
          (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
              {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
          atTop

lemma isConservativeAtRate_def (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ) :
    IsConservativeAtRate αhat lam =
      ((∀ n, Measurable (αhat n)) ∧
        Tendsto lam atTop atTop ∧
        ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
          (1 : EReal) ≤
            Filter.liminf
              (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
                  {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
              atTop) := (rfl)

/-- An estimator achieves decay rate $\lambda_n$ if the normalized log exceedance probability tends
to $1$ for every regularly varying distribution (`def:conservative`). -/
def AchievesDecayRate (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ) : Prop :=
  (∀ n, Measurable (αhat n)) ∧
    Tendsto lam atTop atTop ∧
    ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
      Tendsto
        (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
            {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
        atTop (𝓝 (1 : EReal))

lemma achievesDecayRate_def (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ) :
    AchievesDecayRate αhat lam =
      ((∀ n, Measurable (αhat n)) ∧
        Tendsto lam atTop atTop ∧
        ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
          Tendsto
            (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
                {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
            atTop (𝓝 (1 : EReal))) := (rfl)

lemma AchievesDecayRate.isConservativeAtRate {αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    {lam : ℕ → ℝ} (h : AchievesDecayRate αhat lam) : IsConservativeAtRate αhat lam := by
  rw [achievesDecayRate_def] at h
  rw [isConservativeAtRate_def]
  exact ⟨h.1, h.2.1, fun α hα U hU ↦ (h.2.2 α hα U hU).liminf_eq.ge⟩

/-- Uniform conservativeness over $U \in \mathcal{RV}'_{1/\alpha}$ (`body.tex` L84–95). -/
def IsUniformlyConservativeAtRate (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (lam : ℕ → ℝ) : Prop :=
  (∀ n, Measurable (αhat n)) ∧
    Tendsto lam atTop atTop ∧
    ∀ α > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N, ∀ U : ℝ → ℝ,
      IsTailQuantileClass U (1 / α) →
        (Measure.pi fun _ : Fin n ↦ rvLaw U)
            {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x} ≤
          ENNReal.ofReal (Real.exp (-(1 - ε) * lam n))

lemma isUniformlyConservativeAtRate_def (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (lam : ℕ → ℝ) :
    IsUniformlyConservativeAtRate αhat lam =
      ((∀ n, Measurable (αhat n)) ∧
        Tendsto lam atTop atTop ∧
        ∀ α > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N, ∀ U : ℝ → ℝ,
          IsTailQuantileClass U (1 / α) →
            (Measure.pi fun _ : Fin n ↦ rvLaw U)
                {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x} ≤
              ENNReal.ofReal (Real.exp (-(1 - ε) * lam n))) := (rfl)

/-- Conservativeness restricted to distributions satisfying the second-order condition with rate
$A$ (`body.tex` L669). -/
def IsConservativeAtRateOnSOC (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ)
    (A : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (∀ n, Measurable (αhat n)) ∧
    Tendsto lam atTop atTop ∧
    ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
      SatisfiesSecondOrderCond U α A ρ →
      (1 : EReal) ≤
        Filter.liminf
          (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
              {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
          atTop

lemma isConservativeAtRateOnSOC_def (αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (lam : ℕ → ℝ)
    (A : ℝ → ℝ) (ρ : ℝ) :
    IsConservativeAtRateOnSOC αhat lam A ρ =
      ((∀ n, Measurable (αhat n)) ∧
        Tendsto lam atTop atTop ∧
        ∀ α > (0 : ℝ), ∀ U : ℝ → ℝ, IsTailQuantileClass U (1 / α) →
          SatisfiesSecondOrderCond U α A ρ →
          (1 : EReal) ≤
            Filter.liminf
              (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
                  {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})) / ((lam n : ℝ) : EReal))
              atTop) := (rfl)

/-! ### 4. Rate Function $f(\theta)$ and Potter Rate $\varepsilon(t)$ -/

/-- Large/moderate deviation rate function $f(\theta) := -\theta - \log(1 - \theta)$
(`eq:rate-function`). -/
def rateFun (θ : ℝ) : ℝ :=
  -θ - Real.log (1 - θ)

lemma rateFun_def (θ : ℝ) : rateFun θ = -θ - Real.log (1 - θ) := (rfl)

@[simp]
lemma rateFun_zero : rateFun 0 = 0 := by
  simp [rateFun_def]

lemma rateFun_nonneg {θ : ℝ} (hθ : θ < 1) : 0 ≤ rateFun θ := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ
  have hlog : Real.log (1 - θ) ≤ (1 - θ) - 1 := Real.log_le_sub_one_of_pos h1
  rw [rateFun_def]
  linarith

lemma rateFun_pos_of_ne_zero {θ : ℝ} (hθ : θ < 1) (hne : θ ≠ 0) : 0 < rateFun θ := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ
  have hne1 : 1 - θ ≠ 1 := fun h ↦ hne (by linarith)
  have hlog : Real.log (1 - θ) < (1 - θ) - 1 := Real.log_lt_sub_one_of_pos h1 hne1
  rw [rateFun_def]
  linarith

/-- Potter rate $\varepsilon(t)$ from `lem:potter-rewritten` (`body.tex` L179). -/
def potterRate (U : ℝ → ℝ) (α t : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
    (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
      U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)}

lemma potterRate_def (U : ℝ → ℝ) (α t : ℝ) :
    potterRate U α t =
      sInf {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
        (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
          U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)} := (rfl)

/-! ### 5. Scale-Invariant Estimators, NRV, Bias-Corrected Hill, and Pickands -/

/-- Scale-invariant estimator on $[0, \infty)^k$ (`def:scale-invariant`). -/
def IsScaleInvariant (k : ℕ) (g : (Fin k → ℝ) → ℝ≥0∞) : Prop :=
  ∀ c > (0 : ℝ), ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → g (fun i ↦ c * x i) = g x

lemma isScaleInvariant_def (k : ℕ) (g : (Fin k → ℝ) → ℝ≥0∞) :
    IsScaleInvariant k g =
      (∀ c > (0 : ℝ), ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → g (fun i ↦ c * x i) = g x) := (rfl)

/-- Normalized regular variation $U \in \mathcal{NRV}_\gamma$ (`def:nrv`). -/
def IsNormalizedRegularlyVarying (U : ℝ → ℝ) (γ : ℝ) : Prop :=
  (∀ᶠ t in atTop, DifferentiableAt ℝ U t) ∧
    Tendsto (fun t ↦ t * deriv U t / U t) atTop (𝓝 γ)

lemma isNormalizedRegularlyVarying_def (U : ℝ → ℝ) (γ : ℝ) :
    IsNormalizedRegularlyVarying U γ =
      ((∀ᶠ t in atTop, DifferentiableAt ℝ U t) ∧
        Tendsto (fun t ↦ t * deriv U t / U t) atTop (𝓝 γ)) := (rfl)

/-- Bias-corrected Hill statistic $\tilde H_{k,n} = H_{k,n} - A(n/k)/(1-\rho)$
(`eq:bias-corrected-hill`). -/
def biasCorrectedHillStat {n : ℕ} (k : ℕ) (A : ℝ → ℝ) (ρ : ℝ) (x : Fin n → ℝ) : ℝ :=
  hillStatFin k x - A ((n : ℝ) / (k : ℝ)) / (1 - ρ)

lemma biasCorrectedHillStat_def {n : ℕ} (k : ℕ) (A : ℝ → ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    biasCorrectedHillStat k A ρ x = hillStatFin k x - A ((n : ℝ) / (k : ℝ)) / (1 - ρ) := (rfl)

lemma measurable_biasCorrectedHillStat (n k : ℕ) (A : ℝ → ℝ) (ρ : ℝ) :
    Measurable (biasCorrectedHillStat (n := n) k A ρ) := by
  rw [show biasCorrectedHillStat (n := n) k A ρ =
      fun x ↦ hillStatFin k x - A ((n : ℝ) / (k : ℝ)) / (1 - ρ)
    from funext (biasCorrectedHillStat_def k A ρ)]
  exact (measurable_hillStatFin n k).sub measurable_const

/-- Rescaled bias-corrected Hill estimator $\hat\alpha^{(\theta),\mathrm{bc}}_{k,n}$
(`cor:bias-corrected-conservative`). -/
def rescaledBiasCorrectedHillEstimator (θ : ℝ) (k n : ℕ) (A : ℝ → ℝ) (ρ : ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  recipEstimator (1 - θ) (biasCorrectedHillStat k A ρ x)

lemma rescaledBiasCorrectedHillEstimator_def (θ : ℝ) (k n : ℕ) (A : ℝ → ℝ) (ρ : ℝ)
    (x : Fin n → ℝ) :
    rescaledBiasCorrectedHillEstimator θ k n A ρ x =
      recipEstimator (1 - θ) (biasCorrectedHillStat k A ρ x) := (rfl)

lemma measurable_rescaledBiasCorrectedHillEstimator (θ : ℝ) (k n : ℕ) (A : ℝ → ℝ) (ρ : ℝ) :
    Measurable (rescaledBiasCorrectedHillEstimator θ k n A ρ) := by
  rw [show rescaledBiasCorrectedHillEstimator θ k n A ρ =
      fun x ↦ recipEstimator (1 - θ) (biasCorrectedHillStat k A ρ x)
    from funext (rescaledBiasCorrectedHillEstimator_def θ k n A ρ)]
  exact (measurable_recipEstimator (1 - θ)).comp (measurable_biasCorrectedHillStat n k A ρ)

/-- Non-scale-invariant estimator $\hat\beta_{k,n} = (1-\varepsilon)\frac{\log(n/k)}{\log X_{k,n}}$
(`eq:non-scale-invariant`). -/
def nonScaleInvariantEstimator (ε : ℝ) (k n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  recipEstimator ((1 - ε) * Real.log ((n : ℝ) / (k : ℝ))) (Real.log (decOrderStatFin x k))

lemma nonScaleInvariantEstimator_def (ε : ℝ) (k n : ℕ) (x : Fin n → ℝ) :
    nonScaleInvariantEstimator ε k n x =
      recipEstimator ((1 - ε) * Real.log ((n : ℝ) / (k : ℝ)))
        (Real.log (decOrderStatFin x k)) := (rfl)

lemma measurable_nonScaleInvariantEstimator (ε : ℝ) (k n : ℕ) :
    Measurable (nonScaleInvariantEstimator ε k n) := by
  rw [show nonScaleInvariantEstimator ε k n =
      fun x ↦ recipEstimator ((1 - ε) * Real.log ((n : ℝ) / (k : ℝ)))
        (Real.log (decOrderStatFin x k))
    from funext (nonScaleInvariantEstimator_def ε k n)]
  exact (measurable_recipEstimator _).comp
    (Real.measurable_log.comp (measurable_decOrderStatFin n k))

/-- Pickands statistic $P_{k,n}$ (`eq:pickands`, `appendix.tex` L5) with extended-real handling of
ties at top order statistics. -/
def pickandsStat {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : EReal :=
  let m2 := decOrderStatFin x (k / 2)
  let r1 := decOrderStatFin x (k / 4) / m2 - 1
  let r2 := 1 - decOrderStatFin x k / m2
  if r2 ≤ 0 then ⊤
  else if r1 ≤ 0 then ⊥
  else (((Real.log r1 - Real.log r2) / Real.log 2 : ℝ) : EReal)

lemma pickandsStat_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    pickandsStat k x =
      let m2 := decOrderStatFin x (k / 2)
      let r1 := decOrderStatFin x (k / 4) / m2 - 1
      let r2 := 1 - decOrderStatFin x k / m2
      if r2 ≤ 0 then ⊤
      else if r1 ≤ 0 then ⊥
      else (((Real.log r1 - Real.log r2) / Real.log 2 : ℝ) : EReal) := (rfl)

lemma measurable_pickandsStat (n k : ℕ) : Measurable (pickandsStat (n := n) k) := by
  rw [show pickandsStat (n := n) k = fun x ↦
      let m2 := decOrderStatFin x (k / 2)
      let r1 := decOrderStatFin x (k / 4) / m2 - 1
      let r2 := 1 - decOrderStatFin x k / m2
      if r2 ≤ 0 then ⊤
      else if r1 ≤ 0 then ⊥
      else (((Real.log r1 - Real.log r2) / Real.log 2 : ℝ) : EReal)
    from funext (pickandsStat_def k)]
  let m2 : (Fin n → ℝ) → ℝ := fun x ↦ decOrderStatFin x (k / 2)
  let r1 : (Fin n → ℝ) → ℝ := fun x ↦ decOrderStatFin x (k / 4) / m2 x - 1
  let r2 : (Fin n → ℝ) → ℝ := fun x ↦ 1 - decOrderStatFin x k / m2 x
  have hm2 : Measurable m2 := measurable_decOrderStatFin n (k / 2)
  have hr1 : Measurable r1 := ((measurable_decOrderStatFin n (k / 4)).div hm2).sub measurable_const
  have hr2 : Measurable r2 := measurable_const.sub ((measurable_decOrderStatFin n k).div hm2)
  have hreal : Measurable fun x ↦
      (((Real.log (r1 x) - Real.log (r2 x)) / Real.log 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.measurable.comp
      (((Real.measurable_log.comp hr1).sub (Real.measurable_log.comp hr2)).div_const _)
  refine Measurable.ite (hr2 measurableSet_Iic) measurable_const ?_
  exact Measurable.ite (hr1 measurableSet_Iic) measurable_const hreal

/-- Rescaled Pickands estimator $\hat\alpha^{(P)}_{k,n}(\theta) = (1 - \theta)/P_{k,n}$
(`thm:pickands`). -/
def rescaledPickandsEstimator (θ : ℝ) (k n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  recipEstimatorEReal (1 - θ) (pickandsStat k x)

lemma rescaledPickandsEstimator_def (θ : ℝ) (k n : ℕ) (x : Fin n → ℝ) :
    rescaledPickandsEstimator θ k n x = recipEstimatorEReal (1 - θ) (pickandsStat k x) := (rfl)

lemma measurable_rescaledPickandsEstimator (θ : ℝ) (k n : ℕ) :
    Measurable (rescaledPickandsEstimator θ k n) := by
  rw [show rescaledPickandsEstimator θ k n =
      fun x ↦ recipEstimatorEReal (1 - θ) (pickandsStat k x)
    from funext (rescaledPickandsEstimator_def θ k n)]
  let g : EReal → ℝ≥0∞ := fun T ↦
    if T ≤ 0 then ⊤ else if T = ⊤ then 0 else ENNReal.ofReal ((1 - θ) / T.toReal)
  have hg_eq : recipEstimatorEReal (1 - θ) = g :=
    funext (recipEstimatorEReal_def (1 - θ))
  have hg : Measurable g := by
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.div measurable_ereal_toReal)
  rw [hg_eq]
  exact hg.comp (measurable_pickandsStat n k)

end Papers.arxiv_2609_31127
