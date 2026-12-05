module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Gidlund, "USAM: A Unified Safety-Age
   metric for Timeliness in Heterogeneous IoT Systems", arXiv:2603.26628 (v1),
   https://arxiv.org/abs/2603.26628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_26628.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Intermittent Gateway Readiness, Fixed-Priority WCRT, and Arrival Scaling

Formalizes the Section II system model and deterministic timing guarantees of `arXiv:2603.26628v1`:

1. **Intermittent receiver readiness and activation latency**: uniqueness and $[0, 1]$-bounds for
   Cesàro duty cycles `HasDutyCycle` (including binary $R(t) \in \{0, 1\}$ readiness signals),
   periodicity and multi-period integrals of `periodicReadiness`, convergence to $\delta$, and
   worst-case bound $V_{\max}(1 - \delta)$ with sharp attainment on `periodicActivationDelay`.
2. **Fixed-priority hierarchy and WCRT bounds**: explicit evaluations of `higherPrioritySet` and
   `wcrtBaseline` across $\mathcal{K} = \{M, SC, FC, S\}$, priority antitonicity (with a
   non-injective tie counterexample), duty-cycle antitonicity of `wcrtBound`, and exact equivalence
   `wcrtBound_le_iff_wcrtDutyThreshold_le`.
3. **Ultra-sparse arrival and utilization scaling**: $\lambda(\rho) = \rho \lambda_s = \Theta(\rho)$
   and $\varrho(\rho) = \Theta(\rho) \to 0$ as $\rho \to 0^+$.
4. **Preemptive busy-period derivation and deterministic safety feasibility**: derivation of
   $T_k(\omega) \le B_k(\delta)$ under higher-priority interference $A(\omega) \subseteq
   \mathrm{hp}(k)$, and $\mathbb{P}(T_k > \mathrm{SFRT}_k) = 0$ whenever $B_k(\delta) \le
   \mathrm{SFRT}_k$.

## Main declarations

- `Papers.arxiv_2603_26628.HasDutyCycle.unique`,
  `Papers.arxiv_2603_26628.HasDutyCycle.mem_Icc_of_zero_or_one`,
  `Papers.arxiv_2603_26628.hasDutyCycle_periodicReadiness`,
  `Papers.arxiv_2603_26628.periodicActivationDelay_le`,
  `Papers.arxiv_2603_26628.periodicActivationDelay_at_deactivation`,
  `Papers.arxiv_2603_26628.periodicReadiness_realizes_dutyCycle`.
- `Papers.arxiv_2603_26628.higherPrioritySet_S`,
  `Papers.arxiv_2603_26628.higherPrioritySet_FC`,
  `Papers.arxiv_2603_26628.higherPrioritySet_SC`,
  `Papers.arxiv_2603_26628.higherPrioritySet_M`,
  `Papers.arxiv_2603_26628.wcrtBaseline_S`,
  `Papers.arxiv_2603_26628.wcrtBaseline_FC`,
  `Papers.arxiv_2603_26628.wcrtBaseline_SC`,
  `Papers.arxiv_2603_26628.wcrtBaseline_M`,
  `Papers.arxiv_2603_26628.wcrtBound_le_iff_wcrtDutyThreshold_le`.
- `Papers.arxiv_2603_26628.aggArrivalRate_linearArrivalRate`,
  `Papers.arxiv_2603_26628.isTheta_aggArrivalRate_linearArrivalRate`,
  `Papers.arxiv_2603_26628.isTheta_utilization_of_isTheta`,
  `Papers.arxiv_2603_26628.tendsto_utilization_zero_of_isTheta`.
- `Papers.arxiv_2603_26628.responseTime_le_wcrtBound_of_preemption`,
  `Papers.arxiv_2603_26628.measure_responseTime_gt_sfrt_eq_zero`,
  `Papers.arxiv_2603_26628.measureReal_responseTime_gt_sfrt_eq_zero`.

## Source correspondence

- Section II (System Model) and Section III
  (deterministic safety feasibility $\mathbb{P}(T_k > \mathrm{SFRT}_k) = 0$) of
  `arXiv:2603.26628v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology

namespace Papers.arxiv_2603_26628

/-! ### 1. Intermittent Receiver Readiness and Activation Latency -/

section Readiness

/-- Any two Cesàro duty cycles of the same readiness signal coincide. -/
theorem HasDutyCycle.unique {R : ℝ → ℝ} {δ₁ δ₂ : ℝ} (h₁ : HasDutyCycle R δ₁)
    (h₂ : HasDutyCycle R δ₂) : δ₁ = δ₂ :=
  tendsto_nhds_unique (hasDutyCycle_iff _ _ |>.mp h₁) (hasDutyCycle_iff _ _ |>.mp h₂)

/-- A constant readiness signal `fun _ ↦ δ` has duty cycle `δ`. -/
theorem hasDutyCycle_const (δ : ℝ) : HasDutyCycle (fun _ : ℝ ↦ δ) δ := by
  rw [hasDutyCycle_iff]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp [hT.ne']

/-- A nonnegative, interval-integrable readiness signal has nonnegative duty cycle. -/
theorem HasDutyCycle.nonneg {R : ℝ → ℝ} {δ : ℝ} (hδ : HasDutyCycle R δ)
    (hR : ∀ t ≥ 0, 0 ≤ R t) (hInt : ∀ T ≥ 0, IntervalIntegrable R volume 0 T) :
    0 ≤ δ := by
  refine ge_of_tendsto (hasDutyCycle_iff _ _ |>.mp hδ) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hint0 : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..T, R t := by
    have hle := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const (hInt T hT.le)
      fun t ht ↦ hR t ht.1
    simpa using hle
  exact div_nonneg hint0 hT.le

/-- An interval-integrable readiness signal bounded above by $1$ has duty cycle at most $1$. -/
theorem HasDutyCycle.le_one {R : ℝ → ℝ} {δ : ℝ} (hδ : HasDutyCycle R δ)
    (hR : ∀ t ≥ 0, R t ≤ 1) (hInt : ∀ T ≥ 0, IntervalIntegrable R volume 0 T) :
    δ ≤ 1 := by
  refine le_of_tendsto (hasDutyCycle_iff _ _ |>.mp hδ) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hint1 : ∫ t in (0 : ℝ)..T, R t ≤ T := by
    have hle := intervalIntegral.integral_mono_on hT.le (hInt T hT.le) intervalIntegrable_const
      fun t ht ↦ hR t ht.1
    simpa using hle
  exact (div_le_one hT).mpr hint1

/-- Any interval-integrable binary readiness signal $R(t) \in \{0, 1\}$ has duty cycle
$\delta \in [0, 1]$. -/
theorem HasDutyCycle.mem_Icc_of_zero_or_one {R : ℝ → ℝ} {δ : ℝ} (hδ : HasDutyCycle R δ)
    (hR : ∀ t ≥ 0, R t = 0 ∨ R t = 1) (hInt : ∀ T ≥ 0, IntervalIntegrable R volume 0 T) :
    δ ∈ Icc 0 1 := by
  refine ⟨hδ.nonneg (fun t ht ↦ ?_) hInt, hδ.le_one (fun t ht ↦ ?_) hInt⟩
  · rcases hR t ht with h | h <;> simp [h]
  · rcases hR t ht with h | h <;> simp [h]

/-- `periodicReadiness` takes values in $\{0, 1\}$. -/
theorem periodicReadiness_zero_or_one (Vmax δ t : ℝ) :
    periodicReadiness Vmax δ t = 0 ∨ periodicReadiness Vmax δ t = 1 := by
  rw [periodicReadiness_def]
  split_ifs <;> simp

lemma periodicReadiness_nonneg (Vmax δ t : ℝ) : 0 ≤ periodicReadiness Vmax δ t := by
  rcases periodicReadiness_zero_or_one Vmax δ t with h | h <;> simp [h]

lemma periodicReadiness_le_one (Vmax δ t : ℝ) : periodicReadiness Vmax δ t ≤ 1 := by
  rcases periodicReadiness_zero_or_one Vmax δ t with h | h <;> simp [h]

/-- `periodicReadiness` is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_periodicReadiness (Vmax δ : ℝ) : Measurable (periodicReadiness Vmax δ) := by
  have heq : periodicReadiness Vmax δ =
      fun t : ℝ ↦ if Int.fract (t / Vmax) < δ then (1 : ℝ) else 0 :=
    funext (periodicReadiness_def Vmax δ)
  rw [heq]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_fract.comp (measurable_id.div_const Vmax)) measurable_const

/-- `periodicReadiness` is interval integrable on every bounded interval. -/
theorem intervalIntegrable_periodicReadiness (Vmax δ a b : ℝ) :
    IntervalIntegrable (periodicReadiness Vmax δ) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_periodicReadiness Vmax δ).aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (periodicReadiness_nonneg Vmax δ t)]
  exact periodicReadiness_le_one Vmax δ t

/-- Periodicity shift $R(t + V_{\max}) = R(t)$ for $V_{\max} > 0$. -/
theorem periodicReadiness_add_period {Vmax : ℝ} (hV : 0 < Vmax) (δ t : ℝ) :
    periodicReadiness Vmax δ (t + Vmax) = periodicReadiness Vmax δ t := by
  simp only [periodicReadiness_def]
  have hdiv : (t + Vmax) / Vmax = t / Vmax + ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one]
    field_simp [hV.ne']
  rw [hdiv, Int.fract_add_intCast]

/-- `periodicReadiness` is `Function.Periodic` with period $V_{\max} > 0$. -/
theorem periodicReadiness_periodic {Vmax : ℝ} (hV : 0 < Vmax) (δ : ℝ) :
    Function.Periodic (periodicReadiness Vmax δ) Vmax :=
  periodicReadiness_add_period hV δ

/-- Integral of `periodicReadiness` over one full period $[0, V_{\max}]$. -/
theorem intervalIntegral_periodicReadiness_period {Vmax δ : ℝ} (hV : 0 < Vmax)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∫ t in (0 : ℝ)..Vmax, periodicReadiness Vmax δ t = δ * Vmax := by
  have h1 : ∫ t in (0 : ℝ)..(δ * Vmax), periodicReadiness Vmax δ t = δ * Vmax := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (δ * Vmax) →
        periodicReadiness Vmax δ t = (1 : ℝ) := by
      have hne : ∀ᵐ t ∂volume, t ≠ δ * Vmax := ae_iff.mpr (by simp)
      filter_upwards [hne] with t htne htmem
      rw [uIoc_of_le (mul_nonneg hδ₀ hV.le)] at htmem
      have htlt : t < δ * Vmax := lt_of_le_of_ne htmem.2 htne
      have hdiv_nonneg : 0 ≤ t / Vmax := div_nonneg htmem.1.le hV.le
      have hdiv_lt_delta : t / Vmax < δ := (div_lt_iff₀ hV).mpr htlt
      have hdiv_lt_one : t / Vmax < 1 := hdiv_lt_delta.trans_le hδ₁
      rw [periodicReadiness_def, Int.fract_eq_self.mpr ⟨hdiv_nonneg, hdiv_lt_one⟩,
        ite_eq_left_iff]
      exact fun hnlt ↦ absurd hdiv_lt_delta hnlt
    rw [intervalIntegral.integral_congr_ae hae]
    simp
  have h2 : ∫ t in (δ * Vmax)..Vmax, periodicReadiness Vmax δ t = 0 := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (δ * Vmax) Vmax →
        periodicReadiness Vmax δ t = (0 : ℝ) := by
      have hne : ∀ᵐ t ∂volume, t ≠ Vmax := ae_iff.mpr (by simp)
      filter_upwards [hne] with t htne htmem
      rw [uIoc_of_le (mul_le_of_le_one_left hV.le hδ₁)] at htmem
      have htlt : t < Vmax := lt_of_le_of_ne htmem.2 htne
      have hdiv_nonneg : 0 ≤ t / Vmax :=
        div_nonneg ((mul_nonneg hδ₀ hV.le).trans htmem.1.le) hV.le
      have hdiv_lt_one : t / Vmax < 1 := (div_lt_one hV).mpr htlt
      have hdelta_lt : δ < t / Vmax := (lt_div_iff₀ hV).mpr htmem.1
      rw [periodicReadiness_def, Int.fract_eq_self.mpr ⟨hdiv_nonneg, hdiv_lt_one⟩,
        ite_eq_right_iff]
      exact fun hlt ↦ absurd hlt (not_lt.mpr hdelta_lt.le)
    rw [intervalIntegral.integral_congr_ae hae]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_periodicReadiness Vmax δ 0 (δ * Vmax))
      (intervalIntegrable_periodicReadiness Vmax δ (δ * Vmax) Vmax), h1, h2, add_zero]

/-- Integral of `periodicReadiness` over $n$ full periods $[0, n V_{\max}]$. -/
theorem intervalIntegral_periodicReadiness_nat_mul {Vmax δ : ℝ} (hV : 0 < Vmax)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    ∫ t in (0 : ℝ)..(n : ℝ) * Vmax, periodicReadiness Vmax δ t = (n : ℝ) * (δ * Vmax) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ((n + 1 : ℕ) : ℝ) * Vmax = (n : ℝ) * Vmax + Vmax := by push_cast; ring
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_periodicReadiness Vmax δ 0 ((n : ℝ) * Vmax))
      (intervalIntegrable_periodicReadiness Vmax δ ((n : ℝ) * Vmax) ((n : ℝ) * Vmax + Vmax)),
      ih, (periodicReadiness_periodic hV δ).intervalIntegral_add_eq ((n : ℝ) * Vmax) 0, zero_add,
      intervalIntegral_periodicReadiness_period hV hδ₀ hδ₁]
    push_cast; ring

/-- `periodicReadiness Vmax δ` has Cesàro duty cycle $\delta$ whenever $V_{\max} > 0$ and
$\delta \in [0, 1]$. -/
theorem hasDutyCycle_periodicReadiness {Vmax δ : ℝ} (hV : 0 < Vmax)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    HasDutyCycle (periodicReadiness Vmax δ) δ := by
  rw [hasDutyCycle_iff]
  have hdiv0 : Tendsto (fun T : ℝ ↦ (Vmax * δ) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun T : ℝ ↦ δ - (Vmax * δ) / T) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.sub hdiv0
  have hhi : Tendsto (fun T : ℝ ↦ δ + (Vmax * δ) / T) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.add hdiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    set n : ℕ := ⌊T / Vmax⌋₊
    have hn_le : (n : ℝ) * Vmax ≤ T :=
      (le_div_iff₀ hV).mp (Nat.floor_le (div_nonneg hT.le hV.le))
    have hlt_n : T - Vmax < (n : ℝ) * Vmax := by
      have h2 : T < ((n : ℝ) + 1) * Vmax := (div_lt_iff₀ hV).mp (Nat.lt_floor_add_one (T / Vmax))
      linarith
    have hint_mono : (n : ℝ) * (δ * Vmax) ≤ ∫ t in (0 : ℝ)..T, periodicReadiness Vmax δ t := by
      rw [← intervalIntegral_periodicReadiness_nat_mul hV hδ₀ hδ₁ n]
      have hdiff : 0 ≤ ∫ t in ((n : ℝ) * Vmax)..T, periodicReadiness Vmax δ t :=
        intervalIntegral.integral_nonneg hn_le fun t _ ↦ periodicReadiness_nonneg Vmax δ t
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_periodicReadiness Vmax δ 0 ((n : ℝ) * Vmax))
        (intervalIntegrable_periodicReadiness Vmax δ ((n : ℝ) * Vmax) T)]
    have hmul : δ * T - Vmax * δ ≤ (n : ℝ) * (δ * Vmax) := by
      have : δ * (T - Vmax) ≤ δ * ((n : ℝ) * Vmax) := mul_le_mul_of_nonneg_left hlt_n.le hδ₀
      linarith
    calc δ - (Vmax * δ) / T = (δ * T - Vmax * δ) / T := by
          rw [sub_div, mul_div_cancel_right₀ _ hT.ne']
      _ ≤ (n : ℝ) * (δ * Vmax) / T := div_le_div_of_nonneg_right hmul hT.le
      _ ≤ (∫ t in (0 : ℝ)..T, periodicReadiness Vmax δ t) / T :=
          div_le_div_of_nonneg_right hint_mono hT.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    set n : ℕ := ⌊T / Vmax⌋₊
    have hT_le : T ≤ ((n + 1 : ℕ) : ℝ) * Vmax := by
      have h1 : T / Vmax < ((n + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T / Vmax)
      exact ((div_lt_iff₀ hV).mp h1).le
    have hn_le_add : ((n + 1 : ℕ) : ℝ) * Vmax ≤ T + Vmax := by
      have h1 : (n : ℝ) * Vmax ≤ T := (le_div_iff₀ hV).mp (Nat.floor_le (div_nonneg hT.le hV.le))
      push_cast; linarith
    have hint_mono : ∫ t in (0 : ℝ)..T, periodicReadiness Vmax δ t ≤
        ((n + 1 : ℕ) : ℝ) * (δ * Vmax) := by
      rw [← intervalIntegral_periodicReadiness_nat_mul hV hδ₀ hδ₁ (n + 1)]
      have hdiff : 0 ≤ ∫ t in T..(((n + 1 : ℕ) : ℝ) * Vmax), periodicReadiness Vmax δ t :=
        intervalIntegral.integral_nonneg hT_le fun t _ ↦ periodicReadiness_nonneg Vmax δ t
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_periodicReadiness Vmax δ 0 T)
        (intervalIntegrable_periodicReadiness Vmax δ T (((n + 1 : ℕ) : ℝ) * Vmax))]
    have hmul : ((n + 1 : ℕ) : ℝ) * (δ * Vmax) ≤ δ * T + Vmax * δ := by
      have : δ * (((n + 1 : ℕ) : ℝ) * Vmax) ≤ δ * (T + Vmax) :=
        mul_le_mul_of_nonneg_left hn_le_add hδ₀
      linarith
    calc (∫ t in (0 : ℝ)..T, periodicReadiness Vmax δ t) / T
        ≤ ((n + 1 : ℕ) : ℝ) * (δ * Vmax) / T := div_le_div_of_nonneg_right hint_mono hT.le
      _ ≤ (δ * T + Vmax * δ) / T := div_le_div_of_nonneg_right hmul hT.le
      _ = δ + (Vmax * δ) / T := by rw [add_div, mul_div_cancel_right₀ _ hT.ne']

/-- `periodicActivationDelay` is nonnegative whenever $V_{\max} \ge 0$. -/
theorem periodicActivationDelay_nonneg {Vmax : ℝ} (hV : 0 ≤ Vmax) (δ t : ℝ) :
    0 ≤ periodicActivationDelay Vmax δ t := by
  rw [periodicActivationDelay_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hV (sub_nonneg.mpr (Int.fract_lt_one _).le)

/-- Worst-case activation latency bound $V(\delta)(t) \le V_{\max}(1 - \delta)$ whenever
$V_{\max} \ge 0$ and $\delta \le 1$. -/
theorem periodicActivationDelay_le {Vmax δ : ℝ} (hV : 0 ≤ Vmax) (hδ₁ : δ ≤ 1) (t : ℝ) :
    periodicActivationDelay Vmax δ t ≤ Vmax * (1 - δ) := by
  rw [periodicActivationDelay_def]
  split_ifs with hlt
  · exact mul_nonneg hV (sub_nonneg.mpr hδ₁)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (not_lt.mp hlt) 1) hV

/-- `periodicActivationDelay` is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_periodicActivationDelay (Vmax δ : ℝ) :
    Measurable (periodicActivationDelay Vmax δ) := by
  have heq : periodicActivationDelay Vmax δ = fun t : ℝ ↦
      if Int.fract (t / Vmax) < δ then (0 : ℝ) else Vmax * (1 - Int.fract (t / Vmax)) :=
    funext (periodicActivationDelay_def Vmax δ)
  rw [heq]
  have hf : Measurable fun t : ℝ ↦ Int.fract (t / Vmax) :=
    measurable_fract.comp (measurable_id.div_const Vmax)
  exact Measurable.ite (measurableSet_lt hf measurable_const) measurable_const
    (measurable_const.mul (measurable_const.sub hf))

/-- Sharpness at the deactivation instant $t = \delta V_{\max}$: when $V_{\max} > 0$ and
$0 \le \delta < 1$, `periodicActivationDelay Vmax δ (δ * Vmax) = Vmax * (1 - δ)`. -/
theorem periodicActivationDelay_at_deactivation {Vmax δ : ℝ} (hV : 0 < Vmax)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    periodicActivationDelay Vmax δ (δ * Vmax) = Vmax * (1 - δ) := by
  rw [periodicActivationDelay_def, mul_div_cancel_right₀ _ hV.ne',
    Int.fract_eq_self.mpr ⟨hδ₀, hδ₁⟩, ite_eq_right_iff]
  exact fun hlt ↦ absurd hlt (lt_irrefl δ)

/-- Concrete periodic gateway realization of duty cycle $\delta \in [0, 1)$ and worst-case
activation delay $V_{\max}(1 - \delta)$. -/
theorem periodicReadiness_realizes_dutyCycle {Vmax δ : ℝ} (hV : 0 < Vmax) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    (∀ t, periodicReadiness Vmax δ t = 0 ∨ periodicReadiness Vmax δ t = 1) ∧
      HasDutyCycle (periodicReadiness Vmax δ) δ ∧
      (∀ t, 0 ≤ periodicActivationDelay Vmax δ t ∧
        periodicActivationDelay Vmax δ t ≤ Vmax * (1 - δ)) ∧
      periodicActivationDelay Vmax δ (δ * Vmax) = Vmax * (1 - δ) :=
  ⟨periodicReadiness_zero_or_one Vmax δ,
   hasDutyCycle_periodicReadiness hV hδ₀ hδ₁.le,
   fun t ↦ ⟨periodicActivationDelay_nonneg hV.le δ t,
     periodicActivationDelay_le hV.le hδ₁.le t⟩,
   periodicActivationDelay_at_deactivation hV hδ₀ hδ₁⟩

end Readiness

/-! ### 2. Fixed-Priority Hierarchy and WCRT Bounds -/

section PriorityAndWCRT

@[simp]
theorem higherPrioritySet_S : higherPrioritySet trafficPriority .S = ∅ := by
  ext i; cases i <;> simp

@[simp]
theorem higherPrioritySet_FC : higherPrioritySet trafficPriority .FC = {.S} := by
  ext i; cases i <;> simp

@[simp]
theorem higherPrioritySet_SC : higherPrioritySet trafficPriority .SC = {.FC, .S} := by
  ext i; cases i <;> simp

@[simp]
theorem higherPrioritySet_M : higherPrioritySet trafficPriority .M = {.SC, .FC, .S} := by
  ext i; cases i <;> simp

@[simp]
theorem wcrtBaseline_S (C : TrafficClass → ℝ) :
    wcrtBaseline trafficPriority C .S = C .S := by
  simp [wcrtBaseline_def]

@[simp]
theorem wcrtBaseline_FC (C : TrafficClass → ℝ) :
    wcrtBaseline trafficPriority C .FC = C .S + C .FC := by
  simp [wcrtBaseline_def]

@[simp]
theorem wcrtBaseline_SC (C : TrafficClass → ℝ) :
    wcrtBaseline trafficPriority C .SC = C .FC + C .S + C .SC := by
  rw [wcrtBaseline_def, higherPrioritySet_SC, Finset.sum_insert (by decide),
    Finset.sum_singleton]

@[simp]
theorem wcrtBaseline_M (C : TrafficClass → ℝ) :
    wcrtBaseline trafficPriority C .M = C .SC + C .FC + C .S + C .M := by
  rw [wcrtBaseline_def, higherPrioritySet_M, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `wcrtBaseline` is nonnegative whenever all per-class service bounds are nonnegative. -/
theorem wcrtBaseline_nonneg {ι : Type*} [Fintype ι] (prio : ι → ℕ) {C : ι → ℝ}
    (hC : ∀ i, 0 ≤ C i) (k : ι) : 0 ≤ wcrtBaseline prio C k := by
  rw [wcrtBaseline_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hC i) (hC k)

/-- Strict priority antitonicity of `wcrtBaseline`: if $\mathrm{prio}(j) < \mathrm{prio}(k)$ and
all $C_i \ge 0$, then $B_k^{(0)} \le B_j^{(0)}$. -/
theorem wcrtBaseline_le_of_prio_lt {ι : Type*} [Fintype ι] {prio : ι → ℕ} {C : ι → ℝ}
    (hC : ∀ i, 0 ≤ C i) {j k : ι} (hjk : prio j < prio k) :
    wcrtBaseline prio C k ≤ wcrtBaseline prio C j := by
  classical
  have hsub : insert k (higherPrioritySet prio k) ⊆ higherPrioritySet prio j := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact mem_higherPrioritySet.mpr hjk
    · exact mem_higherPrioritySet.mpr (hjk.trans (mem_higherPrioritySet.mp hi'))
  have hsum_ins :
      wcrtBaseline prio C k = ∑ i ∈ insert k (higherPrioritySet prio k), C i := by
    rw [wcrtBaseline_def, Finset.sum_insert (self_notMem_higherPrioritySet prio k), add_comm]
  rw [hsum_ins, wcrtBaseline_def]
  calc ∑ i ∈ insert k (higherPrioritySet prio k), C i
      ≤ ∑ i ∈ higherPrioritySet prio j, C i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hC i
    _ ≤ (∑ i ∈ higherPrioritySet prio j, C i) + C j := le_add_of_nonneg_right (hC j)

/-- Priority antitonicity of `wcrtBaseline` under distinct class priorities (`Injective prio`). -/
theorem wcrtBaseline_le_of_prio_le {ι : Type*} [Fintype ι] {prio : ι → ℕ} {C : ι → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hprio : Function.Injective prio) {j k : ι} (hjk : prio j ≤ prio k) :
    wcrtBaseline prio C k ≤ wcrtBaseline prio C j := by
  rcases hjk.eq_or_lt with heq | hlt
  · rw [hprio heq]
  · exact wcrtBaseline_le_of_prio_lt hC hlt

/-- Priority antitonicity of `wcrtBaseline` across `TrafficClass`. -/
theorem wcrtBaseline_trafficClass_anti {C : TrafficClass → ℝ} (hC : ∀ i, 0 ≤ C i)
    {j k : TrafficClass} (hjk : trafficPriority j ≤ trafficPriority k) :
    wcrtBaseline trafficPriority C k ≤ wcrtBaseline trafficPriority C j :=
  wcrtBaseline_le_of_prio_le hC trafficPriority_injective hjk

/-- `wcrtBound` is nonnegative whenever $V_{\max} \ge 0$, $\delta \le 1$, and all $C_i \ge 0$. -/
theorem wcrtBound_nonneg {ι : Type*} [Fintype ι] {Vmax δ : ℝ} (hV : 0 ≤ Vmax) (hδ : δ ≤ 1)
    (prio : ι → ℕ) {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i) (k : ι) :
    0 ≤ wcrtBound Vmax δ prio C k := by
  rw [wcrtBound_def]
  exact add_nonneg (mul_nonneg hV (sub_nonneg.mpr hδ)) (wcrtBaseline_nonneg prio hC k)

/-- `wcrtBound` is antitone in the receiver duty cycle $\delta$ when $V_{\max} \ge 0$. -/
theorem wcrtBound_anti_dutyCycle {ι : Type*} [Fintype ι] {Vmax : ℝ} (hV : 0 ≤ Vmax)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (prio : ι → ℕ) (C : ι → ℝ) (k : ι) :
    wcrtBound Vmax δ₂ prio C k ≤ wcrtBound Vmax δ₁ prio C k := by
  rw [wcrtBound_def, wcrtBound_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hδ 1) hV) le_rfl

/-- Priority antitonicity of `wcrtBound` across `TrafficClass`. -/
theorem wcrtBound_trafficClass_anti (Vmax δ : ℝ) {C : TrafficClass → ℝ} (hC : ∀ i, 0 ≤ C i)
    {j k : TrafficClass} (hjk : trafficPriority j ≤ trafficPriority k) :
    wcrtBound Vmax δ trafficPriority C k ≤ wcrtBound Vmax δ trafficPriority C j := by
  rw [wcrtBound_def, wcrtBound_def]
  exact add_le_add le_rfl (wcrtBaseline_trafficClass_anti hC hjk)

/-- `wcrtDutyThreshold` is nonnegative. -/
theorem wcrtDutyThreshold_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (Vmax : ℝ) (prio : ι → ℕ)
    (C D : ι → ℝ) :
    0 ≤ wcrtDutyThreshold Vmax prio C D := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  rw [wcrtDutyThreshold_def]
  exact (le_max_left 0 (1 - (D k₀ - wcrtBaseline prio C k₀) / Vmax)).trans
    (Finset.le_sup' (fun k ↦ max 0 (1 - (D k - wcrtBaseline prio C k) / Vmax))
      (Finset.mem_univ k₀))

/-- Exact WCRT duty-cycle feasibility equivalence: for $V_{\max} > 0$, $\delta \ge 0$ satisfies
$B_k(\delta) \le D_k$ for all $k$ if and only if $\delta_{\mathrm{wcrt}} \le \delta$. -/
theorem wcrtBound_le_iff_wcrtDutyThreshold_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {Vmax : ℝ} (hV : 0 < Vmax) (δ : ℝ) (prio : ι → ℕ) (C D : ι → ℝ) :
    (0 ≤ δ ∧ ∀ k, wcrtBound Vmax δ prio C k ≤ D k) ↔ wcrtDutyThreshold Vmax prio C D ≤ δ := by
  rw [wcrtDutyThreshold_def, Finset.sup'_le_iff]
  have hpoint : ∀ k : ι,
      1 - (D k - wcrtBaseline prio C k) / Vmax ≤ δ ↔ wcrtBound Vmax δ prio C k ≤ D k := fun k ↦ by
    rw [wcrtBound_def, sub_le_comm, le_div_iff₀' hV, le_sub_iff_add_le]
  constructor
  · rintro ⟨hδ₀, hk⟩ k _
    exact max_le hδ₀ ((hpoint k).mpr (hk k))
  · intro hk
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    refine ⟨(max_le_iff.mp (hk k₀ (Finset.mem_univ k₀))).1, fun k ↦ ?_⟩
    exact (hpoint k).mp (max_le_iff.mp (hk k (Finset.mem_univ k))).2

end PriorityAndWCRT

/-! ### 3. Arrival Scaling, Utilization, and Deterministic Zero-Violation Guarantee -/

section ScalingAndSafety

/-- Nominal service time $S = 1 / \mu$ is strictly positive when $\mu > 0$. -/
theorem nominalServiceTime_pos {μ : ℝ} (hμ : 0 < μ) : 0 < nominalServiceTime μ := by
  rw [nominalServiceTime_def]
  exact one_div_pos.mpr hμ

/-- Effective service rate $\mu_{\mathrm{eff}} = \mu \delta$ is strictly positive when $\mu > 0$
and $\delta > 0$. -/
theorem effServiceRate_pos {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) : 0 < effServiceRate μ δ := by
  rw [effServiceRate_def]
  exact mul_pos hμ hδ

/-- When traffic-mix fractions sum to $1$, aggregate linear arrival rate equals $\rho \lambda_s$. -/
theorem aggArrivalRate_linearArrivalRate {ι : Type*} [Fintype ι] (lamS : ℝ) (mix : ι → ℝ)
    (hmix : ∑ k : ι, mix k = 1) (ρ : ℝ) :
    aggArrivalRate (linearArrivalRate lamS mix) ρ = ρ * lamS := by
  rw [aggArrivalRate_def]
  simp_rw [linearArrivalRate_def]
  rw [← Finset.mul_sum, hmix, mul_one]

/-- Ultra-sparse aggregate arrival scaling $\lambda(\rho) = \Theta(\rho)$ as $\rho \to 0^+$ when
$\lambda_s > 0$ and $\sum_k \pi_k = 1$. -/
theorem isTheta_aggArrivalRate_linearArrivalRate {ι : Type*} [Fintype ι] {lamS : ℝ}
    (hlamS : 0 < lamS) (mix : ι → ℝ) (hmix : ∑ k : ι, mix k = 1) :
    Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) (aggArrivalRate (linearArrivalRate lamS mix)) id := by
  have hmul : Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) (fun ρ : ℝ ↦ lamS * ρ) id :=
    (Asymptotics.isTheta_const_mul_left hlamS.ne').mpr (Asymptotics.isTheta_refl _ _)
  have heq : aggArrivalRate (linearArrivalRate lamS mix) = fun ρ : ℝ ↦ lamS * ρ := by
    ext ρ
    rw [aggArrivalRate_linearArrivalRate lamS mix hmix ρ, mul_comm]
  rwa [heq]

/-- Linear utilization identity $\varrho(\rho) = (\lambda_s / (\mu \delta)) \rho$ when
$\sum_k \pi_k = 1$, $\mu > 0$, and $\delta > 0$. -/
theorem utilization_linearArrivalRate {ι : Type*} [Fintype ι] (lamS : ℝ) (mix : ι → ℝ)
    (hmix : ∑ k : ι, mix k = 1) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (ρ : ℝ) :
    utilization (aggArrivalRate (linearArrivalRate lamS mix) ρ) μ δ =
      (lamS / (μ * δ)) * ρ := by
  have hpos := mul_pos hμ hδ
  rw [aggArrivalRate_linearArrivalRate lamS mix hmix ρ, utilization_def, effServiceRate_def]
  field_simp [hpos.ne']

/-- In the ultra-sparse regime $\lambda(\rho) = \Theta(\rho)$, utilization satisfies
$\varrho(\rho) = \Theta(\rho)$ as $\rho \to 0^+$ whenever $\mu > 0$ and $\delta > 0$. -/
theorem isTheta_utilization_of_isTheta {lamTot : ℝ → ℝ} {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hTheta : Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) lamTot id) :
    Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) (fun ρ ↦ utilization (lamTot ρ) μ δ) id := by
  have hne : (μ * δ)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hμ hδ).ne'
  have hmul := (Asymptotics.isTheta_const_mul_left hne).mpr hTheta
  simpa [utilization_def, effServiceRate_def, div_eq_inv_mul] using hmul

/-- In the ultra-sparse regime $\lambda(\rho) = \Theta(\rho)$, utilization vanishes:
$\varrho(\rho) \to 0$ as $\rho \to 0^+$. -/
theorem tendsto_utilization_zero_of_isTheta {lamTot : ℝ → ℝ} {μ δ : ℝ} (hμ : 0 < μ)
    (hδ : 0 < δ) (hTheta : Asymptotics.IsTheta (𝓝[>] (0 : ℝ)) lamTot id) :
    Tendsto (fun ρ ↦ utilization (lamTot ρ) μ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isTheta_utilization_of_isTheta hμ hδ hTheta).isBigO.trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- For linear arrival rates $\lambda_k(\rho) = \rho \lambda_s \pi_k$ summing to $\rho \lambda_s$
with $\mu > 0$ and $\delta > 0$, system utilization converges to $0$ as $\rho \to 0^+$. -/
theorem tendsto_utilization_linearArrivalRate_zero {ι : Type*} [Fintype ι] (lamS : ℝ)
    (mix : ι → ℝ) (hmix : ∑ k : ι, mix k = 1) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    Tendsto (fun ρ ↦ utilization (aggArrivalRate (linearArrivalRate lamS mix) ρ) μ δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [utilization_linearArrivalRate lamS mix hmix hμ hδ]
  have h0 : Tendsto (fun ρ : ℝ ↦ (lamS / (μ * δ)) * ρ) (𝓝 (0 : ℝ))
      (𝓝 ((lamS / (μ * δ)) * (0 : ℝ))) :=
    tendsto_const_nhds.mul tendsto_id
  rw [mul_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **Preemptive fixed-priority WCRT derivation**: if activation latency satisfies
$V(\omega) \le V_{\max}(1 - \delta)$, each class-$i$ service time satisfies
$0 \le S_i(\omega) \le C_i$, and class-$k$ preemption delay equals
$\sum_{i \in A(\omega)} S_i(\omega)$ for interfering higher-priority arrivals
$A(\omega) \subseteq \mathrm{hp}(k)$, then $T_k(\omega) \le B_k(\delta)$. -/
theorem responseTime_le_wcrtBound_of_preemption {ι Ω : Type*} [Fintype ι]
    {V : Ω → ℝ} {S : ι → Ω → ℝ} {A : Ω → Finset ι} {Vmax δ : ℝ} {prio : ι → ℕ} {C : ι → ℝ}
    (hV : ∀ ω, V ω ≤ Vmax * (1 - δ))
    (hS : ∀ i ω, 0 ≤ S i ω ∧ S i ω ≤ C i)
    (k : ι) (hA : ∀ ω, A ω ⊆ higherPrioritySet prio k) (ω : Ω) :
    responseTime V (fun ω' ↦ ∑ i ∈ A ω', S i ω') (S k) ω ≤ wcrtBound Vmax δ prio C k := by
  have hC : ∀ i, 0 ≤ C i := fun i ↦ (hS i ω).1.trans (hS i ω).2
  have hpre : ∑ i ∈ A ω, S i ω ≤ ∑ i ∈ higherPrioritySet prio k, C i := by
    calc ∑ i ∈ A ω, S i ω ≤ ∑ i ∈ A ω, C i :=
          Finset.sum_le_sum fun i _ ↦ (hS i ω).2
      _ ≤ ∑ i ∈ higherPrioritySet prio k, C i :=
          Finset.sum_le_sum_of_subset_of_nonneg (hA ω) fun i _ _ ↦ hC i
  rw [responseTime_def, wcrtBound_def, wcrtBaseline_def]
  linarith [hV ω, (hS k ω).2]

/-- Deterministic safety feasibility guarantees zero extended-real violation measure: if
$T_k(\omega) \le B_k(\delta)$ everywhere and $B_k(\delta) \le \mathrm{SFRT}_k$, then
$\mathbb{P}(T_k > \mathrm{SFRT}_k) = 0$. -/
theorem measure_responseTime_gt_sfrt_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ℙ : Measure Ω) {V W S : ι → Ω → ℝ} {Vmax δ : ℝ} {prio : ι → ℕ} {C sfrt : ι → ℝ} (k : ι)
    (hBound : ∀ ω, responseTime (V k) (W k) (S k) ω ≤ wcrtBound Vmax δ prio C k)
    (hSafe : wcrtBound Vmax δ prio C k ≤ sfrt k) :
    ℙ {ω | sfrt k < responseTime (V k) (W k) (S k) ω} = 0 := by
  have hempty : {ω | sfrt k < responseTime (V k) (W k) (S k) ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hBound ω).trans hSafe
  simp [hempty]

/-- Real-valued measure form of `measure_responseTime_gt_sfrt_eq_zero`:
`ℙ.real {ω | sfrt k < T_k(ω)} = 0` whenever $T_k \le B_k(\delta) \le \mathrm{SFRT}_k$. -/
theorem measureReal_responseTime_gt_sfrt_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ℙ : Measure Ω) {V W S : ι → Ω → ℝ} {Vmax δ : ℝ} {prio : ι → ℕ}
    {C sfrt : ι → ℝ} (k : ι)
    (hBound : ∀ ω, responseTime (V k) (W k) (S k) ω ≤ wcrtBound Vmax δ prio C k)
    (hSafe : wcrtBound Vmax δ prio C k ≤ sfrt k) :
    ℙ.real {ω | sfrt k < responseTime (V k) (W k) (S k) ω} = 0 := by
  rw [Measure.real, measure_responseTime_gt_sfrt_eq_zero ℙ k hBound hSafe, ENNReal.toReal_zero]

/-- Under deterministic WCRT feasibility $T_k \le B_k(\delta) \le D_k$, the class-$k$ Safe
Packet Delivery Probability equals $\Gamma_k$. -/
theorem spdp_eq_gamma_of_wcrtBound_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ℙ : Measure Ω) {V W S : ι → Ω → ℝ} {Vmax δ : ℝ} {prio : ι → ℕ}
    {C D Γ : ι → ℝ} (k : ι)
    (hBound : ∀ ω, responseTime (V k) (W k) (S k) ω ≤ wcrtBound Vmax δ prio C k)
    (hSafe : wcrtBound Vmax δ prio C k ≤ D k) :
    spdp ℙ (responseTime (V k) (W k) (S k)) (D k) (Γ k) = Γ k := by
  rw [spdp_def, measureReal_responseTime_gt_sfrt_eq_zero ℙ k hBound hSafe, sub_zero, one_mul]

end ScalingAndSafety

end Papers.arxiv_2603_26628

end
